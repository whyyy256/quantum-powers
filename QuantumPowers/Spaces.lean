module

public import QuantumPowers.Coefficients

@[expose] public section

/-! Words and pure powers, including singular generators. -/
namespace QuantumPowers
open Polynomial Submodule
noncomputable section
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
variable {q : K} {x y : A}

def pure (V : Submodule K A) (m : ℕ) : Submodule K A :=
  span K ((fun z : A => z^m) '' (V : Set A))

def plane (K : Type*) [Field K] [Algebra K A] (x y : A) : Submodule K A :=
  span K {x,y}

theorem through (e : x*y = q • (y*x)) (m : ℕ) :
    x*y^m = q^m • (y^m*x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, e, mul_smul_comm,
      smul_smul, ← mul_assoc, pow_succ]

def term (q : K) (x y : A) (m i : ℕ) :=
  ((factors q i).coeff i)⁻¹ • (y^(m-i)*x^i)

theorem leftY (m i : ℕ) (hi : i ≤ m) :
    y * term q x y m i = term q x y (m+1) i := by
  rw [term, term, mul_smul_comm, ← mul_assoc, ← pow_succ',
    show m+1-i=m-i+1 by omega]

theorem leftX (hq : q ≠ 0) (e : x*y = q • (y*x)) (m i : ℕ) (hi : i ≤ m) :
    x * term q x y m i = q^m • term q x y (m+1) (i+1) := by
  rw [term, term, mul_smul_comm, ← mul_assoc, through e, smul_mul_assoc, mul_assoc,
    ← pow_succ', Nat.add_sub_add_right, smul_smul, smul_smul, step,
    beyond (by omega : i < i+1), zero_add, mul_inv_rev]
  congr 1
  nth_rw 2 [← Nat.sub_add_cancel hi]
  rw [pow_add]
  have h := top hq i
  field_simp

theorem word_span (hq : q ≠ 0) (e : x*y = q • (y*x)) (m : ℕ) :
    plane K x y ^ m = span K {z | ∃ i ≤ m, term q x y m i = z} := by
  induction m with
  | zero =>
    rw [pow_zero, one_eq_span]
    congr 1
    ext z
    simp [term, eq_comm]
  | succ m ih =>
    rw [pow_succ', ih, plane, span_mul_span]
    apply le_antisymm
    · apply span_le.mpr
      intro z hz
      obtain ⟨a, ha, b, ⟨i, hi, rfl⟩, rfl⟩ := Set.mem_mul.mp hz
      rcases Set.mem_insert_iff.mp ha with rfl|ha
      · rw [leftX hq e m i hi]
        exact smul_mem _ _ (subset_span ⟨i+1, by omega, rfl⟩)
      · obtain rfl := Set.mem_singleton_iff.mp ha
        rw [leftY m i hi]
        exact subset_span ⟨i, by omega, rfl⟩
    · apply span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      cases i with
      | zero =>
        rw [← leftY m 0 (by omega)]
        exact subset_span (Set.mem_mul.mpr ⟨y, by simp, _, ⟨0, by omega, rfl⟩, rfl⟩)
      | succ i =>
        apply (smul_mem_iff _ (pow_ne_zero m hq)).mp
        rw [← leftX hq e m i (by omega)]
        exact subset_span (Set.mem_mul.mpr ⟨x, by simp, _, ⟨i, by omega, rfl⟩, rfl⟩)

theorem interpolate [CharZero K] {n : ℕ} (v : Fin n → A) (U : Submodule K A)
    (h : ∀ s : K, (∑ i : Fin n, s^i.val • v i) ∈ U) (i : Fin n) : v i ∈ U := by
  let t : Fin n → K := fun j => (j.val : K)
  let M := Matrix.vandermonde t
  have hinj : Function.Injective t := Nat.cast_injective.comp Fin.val_injective
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)
  have hmem : (∑ j, M⁻¹ i j • ∑ k, M j k • v k) ∈ U :=
    U.sum_mem fun j _ => U.smul_mem _ (h (t j))
  simp_rw [Finset.smul_sum, smul_smul] at hmem
  rw [Finset.sum_comm] at hmem
  simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul M hu,
    Matrix.one_apply] at hmem
  simpa using hmem

theorem expand_line (hq : q ≠ 0) (e : x*y = q • (y*x)) (m : ℕ) (s : K) :
    (s • x + y)^m =
      ∑ i ∈ Finset.range (m+1), s^i • ((factors q m).coeff i • term q x y m i) := by
  induction m with
  | zero => simp [term]
  | succ m ih =>
    rw [pow_succ', ih, add_mul, Finset.mul_sum, Finset.mul_sum, add_comm]
    let f := fun i => s^i • ((factors q m).coeff i • term q x y m i)
    have ypart : (∑ i ∈ Finset.range (m+1), y * f i) =
        ∑ i ∈ Finset.range (m+2), s^i • ((factors q m).coeff i • term q x y (m+1) i) := by
      rw [Finset.sum_range_succ _ (m+1), beyond (by omega : m < m+1), zero_smul,
        smul_zero, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [f, mul_smul_comm, leftY m i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
    let g := fun i : ℕ => if i = 0 then (0:A) else
      s^i • (((factors q m).coeff (i-1) * q^m) • term q x y (m+1) i)
    have xpart : (∑ i ∈ Finset.range (m+1), (s • x) * f i) =
        ∑ i ∈ Finset.range (m+2), g i := by
      rw [Finset.sum_range_succ' g (m+1), show g 0 = 0 by simp [g], add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [f, g, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        smul_mul_assoc, mul_smul_comm, leftX hq e m i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
        smul_smul, pow_succ]
      congr 1
      ring
    rw [ypart, xpart, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases i with
    | zero => simp [g]
    | succ i => simp [g, step, add_smul, smul_add]

theorem pure_span [CharZero K] (hq : q ≠ 0) (e : x*y = q • (y*x)) (m : ℕ) :
    pure (plane K x y) m =
      span K {z | ∃ i, (factors q m).coeff i ≠ 0 ∧ term q x y m i = z} := by
  let U := span K {z | ∃ i, (factors q m).coeff i ≠ 0 ∧ term q x y m i = z}
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨z, hz, rfl⟩
    change z^m ∈ U
    obtain ⟨a,b,rfl⟩ := mem_span_pair.mp hz
    by_cases hb : b = 0
    · rw [hb, zero_smul, add_zero, smul_pow]
      apply U.smul_mem
      have h : term q x y m m ∈ U := subset_span ⟨m, top hq m, rfl⟩
      simpa [term, smul_smul, top hq m] using U.smul_mem ((factors q m).coeff m) h
    · rw [show a • x + b • y = b • ((a/b) • x + y) by
            rw [smul_add, smul_smul, mul_div_cancel₀ _ hb], smul_pow, expand_line hq e]
      apply U.smul_mem
      apply U.sum_mem
      intro i _
      apply U.smul_mem
      by_cases h : (factors q m).coeff i = 0
      · simp [h]
      · exact U.smul_mem _ (subset_span ⟨i, h, rfl⟩)
  · apply span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    have le : i ≤ m := le_of_not_gt (fun h => hi (beyond h))
    let v : ℕ → A := fun j => (factors q m).coeff j • term q x y m j
    apply (smul_mem_iff _ hi).mp
    apply interpolate (fun j : Fin (m+1) => v j.val) _ _ ⟨i, by omega⟩
    intro s
    rw [Fin.sum_univ_eq_sum_range (fun j => s^j • v j)]
    change (∑ j ∈ Finset.range (m+1), s^j • ((factors q m).coeff j • term q x y m j)) ∈ _
    rw [← expand_line hq e]
    exact subset_span ⟨_, mem_span_pair.mpr ⟨s, 1, by simp⟩, rfl⟩

end
end QuantumPowers
