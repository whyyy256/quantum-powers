module
public import QuantumPowers.Matrices
@[expose] public section
namespace QuantumPowers
open Polynomial
variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {r : ℕ}

/-- Lift an r-th root modulo one further linear factor, including repeated roots. -/
theorem lift_root (hr : 0 < r) (a : K) (ha : a ≠ 0) (g f : K[X])
    (h : g ∣ f^r-X) : ∃ u : K[X], (X-C a)*g ∣ u^r-X := by
  obtain ⟨w,hw⟩ := h
  let u (b : K) := f + C b*g
  let s (b : K) := ∑ i ∈ Finset.range r, (u b)^i * f^(r-1-i)
  have eq (b : K) : (u b)^r-X = (w + s b*C b)*g := by
    have l : s b*(C b*g) = (u b)^r - f^r := by
      simpa [s,u] using geom_sum₂_mul (u b) f r
    rw [add_mul, mul_assoc,l,mul_comm w,← hw]
    ring
  suffices ∃ b, eval a (w+s b*C b) = 0 by
    obtain ⟨b,hb⟩ := this
    exact ⟨u b,by rw [eq]; exact mul_dvd_mul (dvd_iff_isRoot.mpr hb) dvd_rfl⟩
  by_cases z : eval a g = 0
  · have val : (eval a f)^r = a := by
      have t := congrArg (eval a) hw
      simpa [z,sub_eq_zero] using t
    have nz : eval a f ≠ 0 := fun t => ha (by rw [← val,t,zero_pow hr.ne'])
    let d := (r:K)*(eval a f)^(r-1)
    have nd : d ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hr.ne') (pow_ne_zero _ nz)
    have der (b : K) : eval a (s b) = d := by
      unfold s
      rw [eval_finsetSum]
      have t (i : ℕ) (hi : i ∈ Finset.range r) :
          eval a (u b^i*f^(r-1-i)) = (eval a f)^(r-1) := by
        simp [u,z,← pow_add,show i+(r-1-i)=r-1 by have := Finset.mem_range.mp hi; omega]
      rw [Finset.sum_congr rfl t,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    refine ⟨-(eval a w)/d,?_⟩
    rw [eval_add,eval_mul,eval_C,der,mul_div_cancel₀ _ nd,add_neg_cancel]
  · obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq a hr
    let b := (v-eval a f)/eval a g
    have t : eval a (u b) = v := by simp [u,b,div_mul_cancel₀ _ z]
    have h := congrArg (eval a) (eq b)
    rw [eval_sub,eval_pow,t,hv,eval_X,sub_self,eval_mul] at h
    exact ⟨b,(mul_eq_zero.mp h.symm).resolve_right z⟩

theorem poly_root (hr : 0 < r) (p : K[X]) (hp : eval 0 p ≠ 0) :
    ∃ u : K[X], p ∣ u^r-X := by
  by_cases d : p.natDegree = 0
  · obtain ⟨a,rfl⟩ := natDegree_eq_zero.mp d
    exact ⟨0,((isUnit_iff_ne_zero.mpr (by simpa using hp : a ≠ 0)).map C).dvd⟩
  have nz : p ≠ 0 := fun t => hp (by simp [t])
  obtain ⟨a,h⟩ := IsAlgClosed.exists_root p (fun t => d (natDegree_eq_of_degree_eq_some t))
  have na : a ≠ 0 := by rintro rfl; exact hp h
  obtain ⟨g,rfl⟩ := dvd_iff_isRoot.mpr h
  have ng : g ≠ 0 := right_ne_zero_of_mul nz
  have lt : g.natDegree < ((X-C a)*g).natDegree := by
    rw [natDegree_mul (X_sub_C_ne_zero _) ng,natDegree_X_sub_C]; omega
  rw [eval_mul] at hp
  obtain ⟨f,hf⟩ := poly_root hr g (right_ne_zero_of_mul hp)
  exact lift_root hr a na g f hf
termination_by p.natDegree

theorem polynomial_root {A : Type*} [Ring A]
    (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] [Algebra K A] [FiniteDimensional K A]
    {x : A} (ux : IsUnit x) (hr : 0 < r) :
    ∃ u ∈ Algebra.adjoin K ({x} : Set A), u^r = x := by
  have hi := IsIntegral.of_finite K x
  have nz : eval 0 (minpoly K x) ≠ 0 := by
    intro bad
    obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr (show (minpoly K x).IsRoot 0 from bad)
    simp only [map_zero,sub_zero] at hg
    have ng : g ≠ 0 := right_ne_zero_of_mul (hg ▸ minpoly.ne_zero hi : X*g ≠ 0)
    have ev := minpoly.aeval K x
    rw [hg,map_mul,aeval_X] at ev
    have v := minpoly.dvd K x (ux.mul_right_inj.mp (by simpa using ev : x*aeval x g = x*0))
    have le := natDegree_le_of_dvd v ng
    rw [hg,natDegree_mul X_ne_zero ng,natDegree_X] at le
    omega
  obtain ⟨u,w,h⟩ := poly_root hr _ nz
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨aeval x u,⟨u,rfl⟩,?_⟩
  simpa [minpoly.aeval,sub_eq_zero] using congrArg (aeval x) h
end QuantumPowers
