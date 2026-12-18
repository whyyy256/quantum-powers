module

public import QuantumPowers.Bands

@[expose] public section

/-! Coefficient form of the two Hilbert series in Proposition C. -/
namespace QuantumPowers
open Module Submodule
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
variable {q : K} {r : ℕ} {y : A} {C : Submodule K A} {xs : List A}

theorem mem_gens (h : y ∈ xs) : y ∈ gens K xs := by
  induction xs with
  | nil => simp at h
  | cons z xs ih =>
    rw [gens]
    rcases List.mem_cons.mp h with rfl|h
    · exact mem_sup_left (mem_span_singleton_self _)
    · exact mem_sup_right (ih h)

theorem central (hq : IsPrimitiveRoot q r) (hx : family q xs) (hy : y ∈ xs) :
    weight y (1:K) (gens K (xs.map (·^r))) := by
  apply gen_rel
  intro z hz
  obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hz
  rw [one_smul]
  have aux : ∀ l : List A, family q l → x ∈ l → y ∈ l →
      x = y ∨ x*y=q • (y*x) ∨ y*x=q • (x*y) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hp hxl hyl
      obtain ⟨h,hl⟩ := List.pairwise_cons.mp hp
      rcases List.mem_cons.mp hxl with rfl|hx1 <;> rcases List.mem_cons.mp hyl with rfl|hy1
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (h _ hy1))
      · exact Or.inr (Or.inl (h _ hx1))
      · exact ih hl hx1 hy1
  rcases aux xs hx hx' hy with rfl|e|e
  · rw [← pow_succ,← pow_succ']
  · rw [across e,hq.pow_eq_one,one_smul]
  · rw [through e,hq.pow_eq_one,one_smul]

/-- Coefficient of z^m in (1 + ... + z^(r-1))^k times c(z^r). -/
def convolution (r : ℕ) (c : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, m => if m%r = 0 then c (m/r) else 0
  | k+1, m => ∑ i ∈ Finset.range (min m (r-1)+1), convolution r c k (m-i)

theorem band_nil (hr : 0 < r) (a m : ℕ) :
    band C ⊥ r a m = if m%r=0 then C^(a+m/r) else ⊥ := by
  apply le_antisymm
  · apply band_le.mpr
    rintro i j rfl
    cases j with
    | zero => simp [Nat.mul_div_cancel_left _ hr]
    | succ j => simp [pow_succ]
  · split
    next h =>
      have he : r*(m/r)+0=m := by simpa [h] using Nat.div_add_mod m r
      simpa using (band_le (C := C) (W := ⊥) (m := m) (a := a)).mp le_rfl _ _ he
    next => exact bot_le

variable [FiniteDimensional K A]

theorem many_rank (hq : IsPrimitiveRoot q r) (hr : 0 < r)
    (hx : family q xs) (units : ∀ x ∈ xs, IsUnit x)
    (hc : ∀ x ∈ xs, weight x (1:K) C) (hs : ∀ x ∈ xs, x^r ∈ C) (a m : ℕ) :
    finrank K (band C (gens K xs) r a m) =
    convolution r (fun t => finrank K ↥(C^(a+t))) xs.length m := by
  induction xs generalizing m with
  | nil =>
    rw [gens,band_nil hr,List.length_nil,convolution]
    by_cases h : m%r=0
    · rw [ite_eq_left h,ite_eq_left h]
    · rw [ite_eq_right h,ite_eq_right h,finrank_bot]
  | cons y xs ih =>
    obtain ⟨e,ht⟩ := List.pairwise_cons.mp hx
    rw [List.length_cons,convolution,gens,band_rank (units y (by simp)) hq hr
      (gen_rel e) (hc y (by simp)) (hs y (by simp))]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact ih ht (fun z hz => units z (by simp [hz])) (fun z hz => hc z (by simp [hz]))
      (fun z hz => hs z (by simp [hz])) _

theorem low_conv (c : ℕ → ℕ) (k b : ℕ) (hb : b < r) :
    convolution r c (k+1) b = (b+k).choose k * c 0 := by
  induction k generalizing b with
  | zero =>
    rw [convolution, min_eq_left (by omega : b ≤ r-1), Nat.choose_zero_right, one_mul]
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_range.mpr (by omega))]
    · simp [convolution]
    · intro i hi hne
      have := Finset.mem_range.mp hi
      rw [convolution,Nat.mod_eq_of_lt (by omega : b-i < r),ite_eq_right_iff]
      omega
  | succ k ih =>
    rw [convolution,min_eq_left (by omega : b ≤ r-1)]
    have h := Finset.sum_range_reflect (fun j => convolution r c (k+1) j) (b+1)
    rw [Nat.add_sub_cancel] at h
    rw [h]
    have e := Nat.sum_range_add_choose b k
    rw [show b+k.succ=b+k+1 by omega,← e, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ih i (by have := Finset.mem_range.mp hi; omega)

noncomputable def centerDims (K : Type*) [Field K] [Algebra K A] (xs : List A) (r t : ℕ) :=
  finrank K ↥(gens K (xs.map (·^r)) ^ t)

theorem propositionC [CharZero K] (hq : IsPrimitiveRoot q r) (hr : 0 < r)
    (hx : family q xs) (units : ∀ x ∈ xs, IsUnit x) {k : ℕ} (hk : xs.length = k+1)
    (m : ℕ) :
    let V := gens K xs
    let c := centerDims K xs r
    finrank K ↥(V^m) = convolution r c (k+1) m ∧
    finrank K (pure V m) = (m%r+k).choose k * c (m/r) := by
  let C := gens K (xs.map (·^r))
  have aux := many_rank hq hr hx units (fun y hy => central hq hx hy)
    (fun y hy => mem_gens (List.mem_map.mpr ⟨y,hy,rfl⟩))
  constructor
  · have h := aux 0 m
    rw [band_words (centers_le xs r),hk] at h
    have cf : (fun t => finrank K ↥(C^(0+t))) = centerDims K xs r := by
      funext t
      rw [Nat.zero_add]
      rfl
    rw [← cf]
    exact h
  · have h := aux (m/r) (m%r)
    rw [band_small (Nat.mod_lt m hr),hk,low_conv _ _ _ (Nat.mod_lt m hr),add_zero] at h
    have hp := pure_many hq hr hx (m/r) (m%r) (Nat.mod_lt m hr)
    rw [Nat.div_add_mod] at hp
    rw [hp]
    exact h

end QuantumPowers
