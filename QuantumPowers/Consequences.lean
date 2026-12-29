module
public import QuantumPowers.Simple
public import QuantumPowers.Profiles
@[expose] public section
namespace QuantumPowers
open Module Matrix Submodule
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

theorem pencil_iff (H : Matrix (Fin 2) (Fin 2) K) {p q : K} (ne : p ≠ q)
    (s : p+q = H 1 0-H 0 1) (m : p*q = H.det) {n : ℕ} (hn : 0 < n) :
    (∀ z : K, z^n=1 → (H + z • Hᵀ).det ≠ 0) ↔ p^n ≠ q^n := by
  have fact (z : K) : (H + z • Hᵀ).det = (p-z*q)*(q-z*p) := by
    simp [det_fin_two] at m ⊢
    linear_combination -(1+z)^2*m + z*(p+q+(H 1 0-H 0 1))*s
  constructor
  · intro h eq
    have nq : q ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne'] at eq
      exact ne (eq_zero_of_pow_eq_zero eq)
    apply h (p/q) (by rw [div_pow,eq,div_self (pow_ne_zero n nq)])
    rw [fact,div_mul_cancel₀ _ nq,sub_self,zero_mul]
  · intro ne z hz
    rw [fact]
    apply mul_ne_zero
    · exact sub_ne_zero.mpr fun e => ne (by rw [e,mul_pow,hz,one_mul])
    · exact sub_ne_zero.mpr fun e => ne (by rw [e,mul_pow,hz,one_mul])

theorem pauli_bracket {q : K} {X Y : A} (hq : q ≠ 0) (e : X*Y=q • (Y*X)) (i j k l : ℕ) :
    X^i*Y^j*(X^k*Y^l)-X^k*Y^l*(X^i*Y^j) =
      ((q⁻¹)^(j*k)-(q⁻¹)^(l*i)) • (X^(i+k)*Y^(j+l)) := by
  rw [normal_mul (flip_rel hq e),normal_mul (flip_rel hq e),add_comm k i,add_comm l j,sub_smul]

theorem trace_words {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℂ} {r : ℕ}
    {X Y : Matrix ι ι ℂ} (hq : IsPrimitiveRoot q r) (hr : 2 ≤ r)
    (e : X*Y=q • (Y*X)) (ux : IsUnit X) (uy : IsUnit Y) (a b : ℕ)
    (h : ¬ r ∣ a ∨ ¬ r ∣ b) : (X^a*Y^b).trace = 0 := by
  rw [Matrix.trace_mul_comm]
  have hb : Y^b*X^a ∈ commSpace (Algebra.adjoin ℂ ({X,Y} : Set _)).toSubmodule := by
    rw [(generated_lie hq hr e ux uy).1]
    exact subset_span ⟨a,b,h,rfl⟩
  generalize Y^b*X^a = z at hb ⊢
  induction hb using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u,_,v,_,rfl⟩ := hz
    rw [Matrix.trace_sub,Matrix.trace_mul_comm,sub_self]
  | zero => simp
  | add _ _ _ _ i j => simp [i,j]
  | smul _ _ _ i => simp [i]

theorem standard_converse {q : K} {D S U W : A} (e : D*S=q • (S*D))
    (a : Commute U S) (b : Commute W D) (c : Commute U W) (ne : q ≠ 1)
    (ud : IsUnit D) (ss : IsUnit S) (uu : IsUnit U) (uw : IsUnit W) :
    D*U*(S*W) = q • (S*W*(D*U)) ∧ IsUnit (D*U*(S*W)-S*W*(D*U)) := by
  have eq : D*U*(S*W) = q • (S*W*(D*U)) := by
    rw [mul_assoc,← mul_assoc U,a.eq,mul_assoc S,← mul_assoc D S,e,smul_mul_assoc,
      mul_assoc S,c.eq,mul_assoc S,← mul_assoc W,b.eq,mul_assoc D]
  refine ⟨eq,?_⟩
  rw [eq,show q • (S*W*(D*U))-S*W*(D*U)=(q-1) • (S*W*(D*U)) by module,Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne)).map _).mul ((ss.mul uw).mul (ud.mul uu))

end QuantumPowers
