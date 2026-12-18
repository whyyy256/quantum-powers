module

public import QuantumPowers.Hilbert

@[expose] public section

/-! The first return to or below the initial value determines the order. -/
namespace QuantumPowers
open Module Submodule
variable {K A : Type*} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
variable {q : K} {r : ℕ} {xs : List A}

theorem gens_bound (xs : List A) : finrank K (gens K xs) ≤ xs.length := by
  induction xs with
  | nil => rw [gens,finrank_bot,List.length_nil]
  | cons x xs ih =>
    rw [gens,List.length_cons]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ x) (gens K xs)
    by_cases hx : x = 0
    · rw [hx,span_singleton_eq_bot.mpr rfl,bot_sup_eq]
      exact ih.trans (Nat.le_succ _)
    · rw [finrank_span_singleton hx] at h
      omega

theorem more_than_first {k m : ℕ} (hk : 0 < k) (hm : 2 ≤ m) :
    k+1 < (m+k).choose k := by
  apply lt_of_lt_of_le _ (Nat.choose_le_choose k (show (k+1)+1 ≤ m+k by omega))
  cases k with
  | zero => omega
  | succ j =>
    rw [Nat.choose_succ_succ,Nat.choose_succ_self_right]
    exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))

variable [CharZero K] [Nontrivial A]

theorem recover_many (hq : IsPrimitiveRoot q r) (hr : 2 ≤ r)
    (hx : family q xs) (units : ∀ x ∈ xs, IsUnit x) (hk : 2 ≤ xs.length) :
    let p := fun m => finrank K (pure (gens K xs) m)
    p 1 = xs.length ∧ IsLeast {m : ℕ | 2 ≤ m ∧ p m ≤ p 1} r ∧
    (∀ t, p (r*t) = centerDims K xs r t) ∧
    (∀ m, finrank K ↥(gens K xs ^ m) = convolution r (fun t => p (r*t)) xs.length m) := by
  let p := fun m => finrank K (pure (gens K xs) m)
  have pos : 0 < r := by omega
  obtain ⟨k,he⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : xs.length ≠ 0)
  have formula := propositionC hq pos hx units he
  have base : centerDims K xs r 0 = 1 := by
    rw [centerDims,pow_zero,one_eq_span]
    exact finrank_span_singleton one_ne_zero
  have lowP (m : ℕ) (hm : m < r) : p m = (m+k).choose k := by
    rw [show p m = _ from (formula m).2,Nat.mod_eq_of_lt hm,Nat.div_eq_of_lt hm,base,mul_one]
  have first : p 1 = xs.length := by
    rw [lowP 1 (by omega),Nat.add_comm,Nat.choose_succ_self_right,he]
  have center (t : ℕ) : p (r*t) = centerDims K xs r t := by
    rw [show p (r*t) = _ from (formula _).2,Nat.mul_div_cancel_left t pos,
      Nat.mul_mod_right,zero_add,Nat.choose_self,one_mul]
  refine ⟨first, ⟨⟨hr,?_⟩,?_⟩,center,?_⟩
  · have e : p r = centerDims K xs r 1 := by simpa using center 1
    change p r ≤ p 1
    rw [first,e,centerDims,pow_one]
    simpa only [List.length_map] using gens_bound (K := K) (xs.map (·^r))
  · rintro m ⟨hm,h⟩
    change p m ≤ p 1 at h
    by_contra! hlt
    rw [lowP m hlt,first,he] at h
    exact (more_than_first (by omega : 0 < k) hm).not_ge h
  · intro m
    change _ = convolution r (fun t => p (r*t)) xs.length m
    rw [funext center,he]
    exact (formula m).1

/-- Equal pure ranks force equal ordered ranks, even in different algebras. -/
theorem reconstruction {B : Type*} [Ring B] [Nontrivial B] [Algebra K B]
    [FiniteDimensional K B] {ys : List B} {q' : K} {s : ℕ}
    (hq : IsPrimitiveRoot q r) (hr : 2 ≤ r) (hx : family q xs)
    (ux : ∀ x ∈ xs, IsUnit x) (kx : 2 ≤ xs.length)
    (hq' : IsPrimitiveRoot q' s) (hs : 2 ≤ s) (hy : family q' ys)
    (uy : ∀ y ∈ ys, IsUnit y) (ky : 2 ≤ ys.length)
    (same : ∀ m, finrank K (pure (gens K xs) m) = finrank K (pure (gens K ys) m)) :
    r = s ∧ xs.length = ys.length ∧
      ∀ m, finrank K ↥(gens K xs ^ m) = finrank K ↥(gens K ys ^ m) := by
  obtain ⟨ex,rx,_,ax⟩ := recover_many hq hr hx ux kx
  obtain ⟨ey,ry,_,ay⟩ := recover_many hq' hs hy uy ky
  have len := ex.symm.trans ((same 1).trans ey)
  simp_rw [same] at rx
  have rs := rx.unique ry
  refine ⟨rs,len,fun m => ?_⟩
  rw [ax,ay,len,rs]
  simp_rw [same]

end QuantumPowers
