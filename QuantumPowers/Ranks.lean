module

public import QuantumPowers.Reduction
public import QuantumPowers.Sequences

@[expose] public section

/-! Filtered rank and the single-invertible-generator theorem. -/
namespace QuantumPowers
open Polynomial Submodule Module
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
variable {q : K} {r : ℕ} {y t : A}

/-- Count numbers below n whose residue modulo r is smaller than s. -/
def slots (r s n : ℕ) := n / r * s + min s (n % r)

theorem slots_succ (hr : 0 < r) {s : ℕ} (hs : s ≤ r) (n : ℕ) :
    slots r s (n+1) = slots r s n + if n % r < s then 1 else 0 := by
  have e := Nat.div_add_mod (n+1) r
  have f := Nat.div_add_mod n r
  have h := Nat.mod_lt n hr
  have k := Nat.mod_lt (n+1) hr
  unfold slots
  rw [Nat.succ_div] at e ⊢
  split_ifs at e ⊢ <;> simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul,
      Nat.mul_zero, Nat.zero_mul] at e ⊢ <;> omega

theorem count_slots (hr : 0 < r) {s : ℕ} (hs : s ≤ r) (n : ℕ) :
    ((Finset.range n).filter fun i => i % r < s).card = slots r s n := by
  induction n with
  | zero => simp [slots]
  | succ n ih =>
    rw [slots_succ hr hs, Finset.range_add_one, Finset.filter_insert]
    split <;> simp_all

theorem rank_filter (ht : IsIntegral K t) (hy : IsUnit y) (hq : IsPrimitiveRoot q r)
    (hr : 0 < r) (e : t*y = q • (y*t)) (m : ℕ) (p : ℕ → Prop) [DecidablePred p]
    (closed : ∀ k i, p k → i ≤ k → i % r = k % r → p i) :
    finrank K (span K {z | ∃ i, p i ∧ y^m*t^i = z}) =
      ((Finset.range (deg K t)).filter p).card := by
  let S := (Finset.range (deg K t)).filter p
  let f : S → Fin (deg K t) := fun i =>
    ⟨i.val, Finset.mem_range.mp (Finset.mem_filter.mp i.property).1⟩
  let v : S → A := fun i => y^m*t^i.val
  have inj : Function.Injective f := fun i j hij => Subtype.ext (congrArg Fin.val hij)
  have li : LinearIndependent K v :=
    ((linearIndependent_pow (K := K) t).comp f inj).map' (LinearMap.mulLeft K (y^m))
      (LinearMap.ker_eq_bot.mpr fun _ _ h => (hy.pow m).mul_right_inj.mp h)
  suffices span K {z | ∃ i, p i ∧ y^m*t^i = z} = span K (Set.range v) by
    rw [this, finrank_span_eq_card li, Fintype.card_coe]
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨k, hk, rfl⟩
    by_cases h : k < deg K t
    · exact subset_span ⟨⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h,hk⟩⟩, rfl⟩
    obtain ⟨c,hc,hz⟩ := by_residue ht hy hq hr e k
    rw [← hc, Finset.mul_sum]
    apply sum_mem
    intro i _
    by_cases hi : c i = 0
    · simp [hi]
    rw [mul_smul_comm]
    have he : i.val ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,
      closed k i.val hk (by omega) (hz i hi)⟩
    exact smul_mem _ _ (subset_span ⟨⟨i.val, he⟩, rfl⟩)
  · apply span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨i.val, (Finset.mem_filter.mp i.property).2, rfl⟩

theorem word_rank (ht : IsIntegral K t) (hy : IsUnit y) (hq : IsPrimitiveRoot q r)
    (hr : 0 < r) (e : t*y = q • (y*t)) (m : ℕ) :
    finrank K ↥(plane K (y*t) y ^ m) = min (m+1) (deg K t) := by
  have hq0 := hq.ne_zero hr.ne'
  have ex : y*t*y = q • (y*(y*t)) := by rw [mul_assoc, e, mul_smul_comm]
  rw [word_span hq0 ex]
  have eq : {z | ∃ i ≤ m, term q (y*t) y m i = z} =
      {z | ∃ i ≤ m, y^m*t^i = z} := by
    ext z
    exact exists_congr fun i => and_congr_right fun hi => by rw [normalized hq0 e m i hi]
  rw [eq, rank_filter ht hy hq hr e m (fun i => i ≤ m) (by intros; omega)]
  have seteq : ((Finset.range (deg K t)).filter fun i => i ≤ m) =
      Finset.range (min (m+1) (deg K t)) := by ext i; simp; omega
  rw [seteq, Finset.card_range]

theorem pure_rank [CharZero K] (ht : IsIntegral K t) (hy : IsUnit y)
    (hq : IsPrimitiveRoot q r) (hr : 0 < r) (e : t*y = q • (y*t)) (m : ℕ) :
    finrank K (pure (plane K (y*t) y) m) =
      slots r (m % r + 1) (min (m+1) (deg K t)) := by
  have hq0 := hq.ne_zero hr.ne'
  have ex : y*t*y = q • (y*(y*t)) := by rw [mul_assoc, e, mul_smul_comm]
  rw [pure_span hq0 ex]
  have eq : {z | ∃ i, (factors q m).coeff i ≠ 0 ∧ term q (y*t) y m i = z} =
      {z | ∃ i, (i ≤ m ∧ i % r < m % r + 1) ∧ y^m*t^i = z} := by
    ext z
    apply exists_congr
    intro i
    constructor
    · rintro ⟨hi,rfl⟩
      have le := le_of_not_gt fun h => hi (beyond h)
      exact ⟨⟨le, Nat.lt_succ_of_le ((support_iff hq hr m i).mp hi).2⟩,
        (normalized hq0 e m i le).symm⟩
    · rintro ⟨⟨le,hi⟩,rfl⟩
      exact ⟨(support_iff hq hr m i).mpr ⟨Nat.div_le_div_right le,
        Nat.le_of_lt_succ hi⟩, normalized hq0 e m i le⟩
  rw [eq, rank_filter ht hy hq hr e m (fun i => i ≤ m ∧ i % r < m % r + 1)
    (by intros; omega), ← count_slots hr (Nat.mod_lt m hr)]
  congr 1
  ext i
  simp
  omega

theorem slots_closed (hr : 0 < r) (m d : ℕ) :
    slots r (m % r + 1) (min (m+1) d) =
    min ((m % r + 1) * (m / r + 1)) (slots r (m % r + 1) d) := by
  have mono : Monotone (slots r (m % r + 1)) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [slots_succ hr (s := m%r+1) (Nat.mod_lt m hr)]
    exact Nat.le_add_right _ _
  rw [mono.map_min, slots_succ hr (s := m%r+1) (Nat.mod_lt m hr)]
  simp only [slots, min_eq_right (Nat.le_succ _), Nat.lt_succ_self, ↓reduceIte]
  congr 1
  ring

theorem slots_unit (hr : 0 < r) (m h : ℕ) :
    slots r (m % r + 1) (min (m+1) (r*h)) = powers r h m := by
  rw [slots_closed hr]
  simp [slots, powers, Nat.mul_div_cancel_left _ hr, mul_comm h]

/-- One generator may be singular. Integrality of the ratio suffices. -/
theorem one_unit [CharZero K] {x : A} (Y : Aˣ)
    (hq : IsPrimitiveRoot q r) (hr : 0 < r) (e : x*Y.val = q • (Y.val*x))
    (ht : IsIntegral K (↑Y⁻¹*x)) (m : ℕ) :
    let V := plane K x Y.val
    let d := deg K (↑Y⁻¹*x)
    finrank K ↥(V^m) = min (m+1) d ∧
    finrank K (pure V m) = min ((m%r+1)*(m/r+1)) (slots r (m%r+1) d) := by
  have et : (↑Y⁻¹*x)*Y.val = q • (Y.val*(↑Y⁻¹*x)) := by
    rw [mul_assoc, e, mul_smul_comm, ← mul_assoc, ← mul_assoc, Units.inv_mul,
      Units.mul_inv, one_mul]
  have w := word_rank ht Y.isUnit hq hr et m
  have p := pure_rank ht Y.isUnit hq hr et m
  rw [← mul_assoc, Units.mul_inv, one_mul] at w p
  rw [slots_closed hr] at p
  exact ⟨w,p⟩

/-- Theorem 4 over any characteristic-zero field and any unital associative
algebra, assuming only that the ratio is integral. -/
theorem theorem4 [CharZero K] [Nontrivial A] (X Y : Aˣ)
    (hq : IsPrimitiveRoot q r) (hr : 2 ≤ r) (e : X.val*Y.val = q • (Y.val*X.val))
    (ht : IsIntegral K (↑Y⁻¹*X.val)) (m : ℕ) :
    let V := plane K X.val Y.val
    let h := deg K ((↑Y⁻¹*X.val)^r)
    finrank K ↥(V^m) = min (m+1) (r*h) ∧
    finrank K (pure V m) = (m%r+1)*min (m/r+1) h := by
  have pos : 0 < r := by omega
  have et : (↑Y⁻¹*X.val)*Y.val = q • (Y.val*(↑Y⁻¹*X.val)) := by
    rw [mul_assoc, e, mul_smul_comm, ← mul_assoc, ← mul_assoc, Units.inv_mul,
      Units.mul_inv, one_mul]
  have hd := degree_unit ht (ht.pow r) Y.isUnit (Y⁻¹.isUnit.mul X.isUnit) hq pos et
  have h := one_unit Y hq pos e ht m
  dsimp only at h ⊢
  rw [hd, ← slots_closed pos, slots_unit pos] at h
  exact h

end QuantumPowers
