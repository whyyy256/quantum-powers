module

public import QuantumPowers.Spaces

@[expose] public section

/-! Reduction by the minimal polynomial preserves the residue class of the exponent. -/
namespace QuantumPowers
open Polynomial Submodule Module
noncomputable section
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
variable {q : K} {r : ℕ} {y t : A}

abbrev deg (K : Type*) [Field K] [Algebra K A] (t : A) := (minpoly K t).natDegree

theorem normalized (hq : q ≠ 0) (e : t*y = q • (y*t)) (m i : ℕ) (hi : i ≤ m) :
    term q (y*t) y m i = y^m * t^i := by
  induction i generalizing m with
  | zero => simp [term]
  | succ i ih =>
    cases m with
    | zero => omega
    | succ m =>
      have e' : (y*t)*y = q • (y*(y*t)) := by
        rw [mul_assoc, e, mul_smul_comm]
      apply (smul_right_injective A (pow_ne_zero m hq))
      dsimp only
      rw [← leftX hq e' m i (by omega), ih m (by omega), mul_assoc, ← mul_assoc t,
        through e, smul_mul_assoc, mul_smul_comm, mul_assoc (y^m), ← pow_succ',
        ← mul_assoc, ← pow_succ']

theorem across (e : t*y = q • (y*t)) (k : ℕ) : t^k * y = q^k • (y*t^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, e, smul_mul_assoc,
      smul_smul, mul_assoc, pow_succ]

theorem before {k : ℕ} (hk : k < deg K t) :
    t^k ∉ span K {z | ∃ i < k, t^i = z} := by
  intro h
  apply (linearIndependent_pow (K := K) t).notMem_span ⟨k,hk⟩
  refine span_mono ?_ h
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨⟨i, hi.trans hk⟩, fun e => hi.ne (congrArg Fin.val e), rfl⟩

theorem after (ht : IsIntegral K t) (k : ℕ) :
    ∃ c : Fin (deg K t) → K, ∑ i, c i • t^i.val = t^k := by
  exact (mem_span_range_iff_exists_fun K).mp (ht.mem_span_pow ⟨X^k, by simp⟩)

theorem by_residue (ht : IsIntegral K t) (hy : IsUnit y)
    (hq : IsPrimitiveRoot q r) (hr : 0 < r) (e : t*y = q • (y*t)) (k : ℕ) :
    ∃ c : Fin (deg K t) → K, (∑ i, c i • t^i.val = t^k) ∧
      ∀ i, c i ≠ 0 → i.val % r = k % r := by
  obtain ⟨c,hc⟩ := after ht k
  refine ⟨c,hc,?_⟩
  have eq : ∑ i, (c i * (q^i.val - q^k)) • t^i.val = 0 := by
    apply hy.mul_right_inj.mp
    rw [mul_zero]
    have z := congrArg (fun a : A => a*y) hc
    simp only [Finset.sum_mul, smul_mul_assoc, across e, smul_smul] at z
    rw [← hc, Finset.mul_sum, Finset.smul_sum] at z
    simp only [Finset.mul_sum, mul_smul_comm, mul_sub, sub_smul,
      Finset.sum_sub_distrib, sub_eq_zero]
    rw [z]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, smul_smul, mul_comm]
  intro i hi
  have z := Fintype.linearIndependent_iff.mp (linearIndependent_pow (K := K) t)
    (fun j => c j * (q^j.val - q^k)) eq i
  apply hq.pow_inj (Nat.mod_lt _ hr) (Nat.mod_lt _ hr)
  rw [hq.eq_orderOf, pow_mod_orderOf, pow_mod_orderOf]
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left hi)

theorem degree_bounds (ht : IsIntegral K t) (ht' : IsIntegral K (t^r)) (hy : IsUnit y)
    (hq : IsPrimitiveRoot q r) (hr : 0 < r) (e : t*y = q • (y*t)) :
    deg K t ≤ r * deg K (t^r) ∧ ∀ j < deg K (t^r), r*j < deg K t := by
  constructor
  · by_contra! h
    apply before h
    obtain ⟨c,hc⟩ := after ht' (deg K (t^r))
    rw [pow_mul, ← hc]
    refine sum_mem fun i _ => smul_mem _ _ (subset_span ⟨r*i.val,
      Nat.mul_lt_mul_of_pos_left i.isLt hr, pow_mul ..⟩)
  · intro j hj
    by_contra! h
    apply before hj
    obtain ⟨c,hc,hz⟩ := by_residue ht hy hq hr e (r*j)
    rw [← pow_mul, ← hc]
    apply sum_mem
    intro i _
    by_cases hi : c i = 0
    · simp [hi]
    have hmod := hz i hi
    rw [Nat.mul_mod_right] at hmod
    have he := Nat.div_add_mod i.val r
    rw [hmod, add_zero] at he
    have hj' : i.val / r < j := by
      by_contra! bad
      have := Nat.mul_le_mul_left r bad
      rw [he] at this
      exact (not_lt.mpr (h.trans this)) i.isLt
    exact smul_mem _ _ (subset_span ⟨i.val / r, hj', by rw [← pow_mul, he]⟩)

theorem degree_unit [Nontrivial A] (ht : IsIntegral K t) (ht' : IsIntegral K (t^r))
    (hy : IsUnit y) (hu : IsUnit t)
    (hq : IsPrimitiveRoot q r) (hr : 0 < r) (e : t*y = q • (y*t)) :
    deg K t = r * deg K (t^r) := by
  obtain ⟨le,lt⟩ := degree_bounds ht ht' hy hq hr e
  have hd : 0 < deg K t := minpoly.natDegree_pos ht
  have md : deg K t % r = 0 := by
    by_contra hm
    obtain ⟨c,hc,hz⟩ := by_residue ht hy hq hr e (deg K t)
    let d := deg K t - 1
    let U := span K {z | ∃ i < d, t^i = z}
    apply before (show d < deg K t by dsimp [d]; omega)
    let v := fun i : Fin (deg K t) => c i • t^(i.val-1)
    have hp : ∀ i, c i ≠ 0 → 0 < i.val := by
      intro i hi
      by_contra! h
      apply hm
      rw [← hz i hi, show i.val = 0 by omega, Nat.zero_mod]
    have eq : ∑ i, v i = t^d := by
      apply hu.mul_right_inj.mp
      rw [Finset.mul_sum, ← pow_succ', show d+1=deg K t by dsimp [d]; omega, ← hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : c i = 0
      · simp [v,hi]
      · simp only [v, mul_smul_comm, ← pow_succ', Nat.sub_add_cancel (hp i hi)]
    rw [← eq]
    apply U.sum_mem
    intro i _
    by_cases hi : c i = 0
    · simp [v, hi]
    · have := hp i hi
      exact U.smul_mem _ (subset_span ⟨i.val-1, by dsimp [d]; omega, rfl⟩)
  have div := Nat.div_add_mod (deg K t) r
  rw [md, add_zero] at div
  apply le_antisymm le
  by_contra! bad
  have : deg K t / r < deg K (t^r) := by
    by_contra! h
    have := Nat.mul_le_mul_left r h
    omega
  have := lt _ this
  omega

end
end QuantumPowers
