module
public import QuantumPowers.Matrices
@[expose] public section
namespace QuantumPowers
open Matrix
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
local notation "M" => Matrix (Fin 2) (Fin 2) K

def quad (B : M) (x y : A) :=
  B 0 0 • (x*x) + B 0 1 • (x*y) + B 1 0 • (y*x) + B 1 1 • (y*y)

theorem congr_quad (P B : M) (x y : A) :
    quad (Pᵀ * B * P) x y =
      quad B (P 0 0 • x + P 0 1 • y) (P 1 0 • x + P 1 1 • y) := by
  simp only [quad,Matrix.mul_apply,Fin.sum_univ_two,transpose_apply,add_mul,mul_add,
    smul_mul_assoc,mul_smul_comm]
  module

theorem relation_line {q : K} {r : ℕ} {x y : A} (hq : IsPrimitiveRoot q r) (hr : 2 < r)
    (e : x*y = q • (y*x)) (hn : ¬ IsNilpotent (y*x)) (B : M) :
    quad B x y = 0 ↔ B 0 0 = 0 ∧ B 1 1 = 0 ∧ B 1 0 = -q * B 0 1 := by
  constructor
  · intro h
    have li := independent_words e hn 2 (fun i j hij =>
      Fin.ext (hq.pow_inj (by omega : i.val < r) (by omega : j.val < r) hij))
    let f : Fin 3 → K := ![B 1 1,B 0 1*q + B 1 0,B 0 0]
    have sum : ∑ i : Fin 3, f i • (y^(2-i.val)*x^i.val) = 0 := by
      rw [Fin.sum_univ_three]
      change B 1 1 • (y^2*x^0) + (B 0 1*q+B 1 0) • (y^1*x^1) + B 0 0 • (y^0*x^2) = 0
      simp only [pow_zero,pow_one,pow_two,mul_one,one_mul]
      rw [quad,e] at h
      exact Eq.trans (by module) h
    have z := Fintype.linearIndependent_iff.mp li f sum
    have hz : B 0 1*q+B 1 0 = 0 := z 1
    exact ⟨z 2,z 0,by linear_combination hz⟩
  · rintro ⟨h,g,l⟩
    rw [quad,h,g,l,e]
    module

theorem relation_spectrum {q : K} {r : ℕ} {x y : A} (hq : IsPrimitiveRoot q r) (hr : 2 < r)
    (e : x*y = q • (y*x)) (hn : ¬ IsNilpotent (y*x))
    (P B : M) (hp : IsUnit P) (hb : B ≠ 0)
    (rel : quad B (P 0 0 • x + P 0 1 • y) (P 1 0 • x + P 1 1 • y) = 0) :
    IsUnit B ∧ spectrum K (-(B⁻¹ * Bᵀ)) = {q,q⁻¹} := by
  let D := Pᵀ * B * P
  rw [← congr_quad] at rel
  obtain ⟨h,g,l⟩ := (relation_line hq hr e hn D).mp rel
  have pt : IsUnit Pᵀ := by rwa [isUnit_iff_isUnit_det,det_transpose,← isUnit_iff_isUnit_det]
  have nz : D 0 1 ≠ 0 := by
    intro z
    have zero : D = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h,g,l,z]
    exact hb (pt.mul_right_inj.mp (hp.mul_left_inj.mp (by simpa using zero : Pᵀ*B*P = Pᵀ*0*P)))
  have nq := hq.ne_zero (by omega)
  have du : IsUnit D := by
    rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero,det_fin_two,h,g,l]
    simp [nz,nq]
  have bu := (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp du).1).2
  refine ⟨bu,?_⟩
  ext z
  have test : IsUnit (algebraMap K M z - -(B⁻¹ * Bᵀ)) ↔ IsUnit (z • D + Dᵀ) := by
    have t (U : M) : IsUnit U ↔ IsUnit (B*U) := by rw [IsUnit.mul_iff,and_iff_right bu]
    rw [t (algebraMap K M z - _),sub_neg_eq_add,mul_add,Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,
      ← mul_assoc,Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp bu),one_mul]
    have eq : z • D + Dᵀ = Pᵀ * (z • B + Bᵀ) * P := by
      simp [D,transpose_mul,mul_add,add_mul,mul_assoc]
    rw [eq,IsUnit.mul_iff,IsUnit.mul_iff,and_iff_right pt,and_iff_left hp]
  rw [spectrum.mem_iff,test,isUnit_iff_isUnit_det,isUnit_iff_ne_zero,not_not]
  have fact : (z • D + Dᵀ).det = (D 0 1)^2 * (z-q) * (z*q-1) := by
    simp [det_fin_two,h,g,l]
    ring
  rw [fact]
  have ze : z*q = 1 ↔ z = q⁻¹ := ⟨eq_inv_of_mul_eq_one_left, fun h => by rw [h,inv_mul_cancel₀ nq]⟩
  simp [nz,sub_eq_zero,ze]

end QuantumPowers
