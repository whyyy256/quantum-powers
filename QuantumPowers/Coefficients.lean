module

public import QuantumPowers.Base

@[expose] public section

/-! Exact support of the quantum binomial at a primitive root. -/
namespace QuantumPowers
open Polynomial
variable {K : Type*} [Field K] {q : K} {r : ℕ}

noncomputable def factors (q : K) : ℕ → K[X]
  | 0 => 1
  | m+1 => factors q m * (1 + C (q^m) * X)

@[simp] theorem constantCoeff' (m : ℕ) : (factors q m).coeff 0 = 1 := by
  induction m with
  | zero => simp [factors]
  | succ m ih => simp [factors, mul_add, ← mul_assoc, ih]

theorem step (m j : ℕ) : (factors q (m+1)).coeff (j+1) =
    (factors q m).coeff (j+1) + (factors q m).coeff j * q^m := by
  rw [factors, mul_add, mul_one, ← mul_assoc, coeff_add, coeff_mul_X, coeff_mul_C]

theorem beyond {m j : ℕ} (h : m < j) : (factors q m).coeff j = 0 := by
  induction m generalizing j with
  | zero => simp [factors, coeff_one, Nat.ne_of_gt h]
  | succ m ih =>
    cases j with
    | zero => omega
    | succ j => rw [step, ih (by omega), ih (by omega), zero_mul, add_zero]

theorem degree_le (m : ℕ) : (factors q m).natDegree ≤ m := by
  exact natDegree_le_iff_coeff_eq_zero.mpr fun _ hj => beyond hj

theorem adjacent (m j : ℕ) :
    (1-q^(j+1)) * (factors q m).coeff (j+1) =
      (q^j-q^m) * (factors q m).coeff j := by
  induction m generalizing j with
  | zero =>
    rw [beyond (by omega : 0 < j+1)]
    cases j with
    | zero => simp
    | succ j => rw [beyond (by omega : 0 < j+1)]; ring
  | succ m ih =>
    have h := ih j
    cases j with
    | zero =>
      rw [step, constantCoeff', constantCoeff', pow_succ q m]
      rw [constantCoeff'] at h
      linear_combination h
    | succ j =>
      rw [step, step m j]
      have g := ih j
      simp only [pow_succ] at h g ⊢
      linear_combination h + q^m * q * g

theorem low (hq : IsPrimitiveRoot q r) {m j : ℕ} (hm : m < r) (hj : j ≤ m) :
    (factors q m).coeff j ≠ 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    intro e
    have h := adjacent (q := q) m j
    rw [e, mul_zero] at h
    exact (mul_ne_zero (sub_ne_zero.mpr (fun eq => by
      have := hq.pow_inj (by omega : j < r) hm eq
      omega)) (ih (by omega))) h.symm

theorem top (hq : q ≠ 0) (m : ℕ) : (factors q m).coeff m ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [step, beyond (by omega : m < m+1), zero_add]
    exact mul_ne_zero ih (pow_ne_zero _ hq)

theorem full (hq : IsPrimitiveRoot q r) (hr : 0 < r) :
    factors q r = 1 + C ((factors q r).coeff r) * X^r := by
  have vanish : ∀ j, 0 < j → j < r → (factors q r).coeff j = 0 := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro _ hj
      have h := adjacent (q := q) r j
      rw [hq.pow_eq_one] at h
      have e : 1 - q^(j+1) ≠ 0 := sub_ne_zero.mpr fun eq => by
        have := hq.pow_inj hr hj (by simpa using eq)
        omega
      apply (mul_eq_zero.mp _).resolve_left e
      rw [h]
      by_cases hz : j = 0
      · simp [hz]
      · rw [ih (by omega) (by omega), mul_zero]
  ext j
  rw [coeff_add, coeff_one, coeff_C_mul_X_pow]
  split_ifs with h1 h2 h3
  · omega
  · simp_all
  · simp_all
  · exact (if hj : j < r then vanish j (by omega) hj else beyond (by omega)).trans
      (by simp)

theorem shift (hq : IsPrimitiveRoot q r) (m : ℕ) :
    factors q (r+m) = factors q r * factors q m := by
  induction m with
  | zero => simp [factors]
  | succ m ih =>
    rw [← Nat.add_assoc, factors, ih, pow_add, hq.pow_eq_one, one_mul, mul_assoc,
      factors]

theorem block (hq : IsPrimitiveRoot q r) (hr : 0 < r) {b j : ℕ}
    (hb : b < r) (hj : j < r) (a i : ℕ) :
    (factors q (r*a+b)).coeff (r*i+j) =
      (a.choose i : K) * ((factors q r).coeff r)^i * (factors q b).coeff j := by
  induction a generalizing i with
  | zero =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [mul_zero, zero_add, Nat.choose_zero_succ, Nat.cast_zero, zero_mul]
      exact beyond (by rw [Nat.mul_succ]; omega)
  | succ a ih =>
    rw [Nat.mul_succ, Nat.add_comm (r*a), Nat.add_assoc, shift hq,
      mul_comm (factors q r)]
    nth_rw 1 [full hq hr]
    rw [mul_add, mul_one, ← mul_assoc, coeff_add,
      coeff_mul_X_pow', coeff_mul_C, ih]
    cases i with
    | zero => simp [Nat.not_le.mpr hj]
    | succ i =>
      rw [Nat.mul_succ, ite_eq_left (by omega : r ≤ r*i+r+j), show r*i+r+j-r=r*i+j by omega,
        ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

theorem support_iff [CharZero K] (hq : IsPrimitiveRoot q r) (hr : 0 < r)
    (m k : ℕ) : (factors q m).coeff k ≠ 0 ↔ k / r ≤ m / r ∧ k % r ≤ m % r := by
  have h := block hq hr (Nat.mod_lt m hr) (Nat.mod_lt k hr) (m/r) (k/r)
  rw [Nat.div_add_mod, Nat.div_add_mod] at h
  rw [h]
  constructor
  · intro hn
    constructor
    · by_contra! e
      simp [Nat.choose_eq_zero_of_lt e] at hn
    · by_contra! e
      simp [beyond (q := q) e] at hn
  · rintro ⟨ha, hb⟩
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos ha).ne')
      (pow_ne_zero _ (top (hq.ne_zero hr.ne') r))) (low hq (Nat.mod_lt m hr) hb)

end QuantumPowers
