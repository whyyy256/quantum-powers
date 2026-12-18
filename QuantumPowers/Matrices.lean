module

public import QuantumPowers.Ranks
public import QuantumPowers.Recognition
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-! Statements in the language of the article. -/
namespace QuantumPowers
open Module Submodule
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℂ} {r : ℕ}
local notation "M" => Matrix ι ι ℂ

theorem matrix_theorem4 [Nonempty ι] (X Y : Mˣ) (hq : IsPrimitiveRoot q r)
    (hr : 2 ≤ r) (e : X.val*Y.val = q • (Y.val*X.val)) (m : ℕ) :
    let V := plane ℂ X.val Y.val
    let h := deg ℂ (((Y⁻¹).val*X.val)^r)
    finrank ℂ ↥(V^m) = min (m+1) (r*h) ∧
    finrank ℂ (pure V m) = (m%r+1)*min (m/r+1) h :=
  theorem4 X Y hq hr e (IsIntegral.of_finite ℂ _) m

theorem order_divides (X Y : Mˣ) (hq : IsPrimitiveRoot q r)
    (e : X.val*Y.val = q • (Y.val*X.val)) : r ∣ Fintype.card ι := by
  have h := congrArg Matrix.det e
  rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, mul_comm X.val.det] at h
  apply hq.dvd_of_pow_eq_one
  have unit := (Matrix.isUnit_iff_isUnit_det _).mp (Y.isUnit.mul X.isUnit)
  rw [Matrix.det_mul] at unit
  exact unit.mul_left_inj.mp (h.symm.trans (one_mul _).symm)

theorem trace_vanish {X Y : M} (hy : IsUnit Y) (hq : q ≠ 1)
    (e : X*Y = q • (Y*X)) : X.trace = 0 := by
  obtain ⟨u,rfl⟩ := hy
  have h := congrArg (fun z : M => (z*(u⁻¹).val).trace) e
  rw [mul_assoc, Units.mul_inv, mul_one, smul_mul_assoc, Matrix.trace_smul,
    Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul, smul_eq_mul] at h
  exact (mul_eq_zero.mp (show (q-1)*X.trace = 0 by
    rw [sub_mul, one_mul, ← h, sub_self])).resolve_left (sub_ne_zero.mpr hq)

theorem original [Nonempty ι] {X Y : M} {a b : ℂ} (hab : a ≠ 0 ∨ b ≠ 0)
    (e : a • (X*Y) = b • (Y*X)) :
    (X*Y-Y*X).det = 0 ∨ (X.trace = 0 ∧ Y.trace = 0) := by
  by_cases h : (X*Y-Y*X).det = 0
  · exact Or.inl h
  right
  have key {U V : M} {c d : ℂ} (hc : c ≠ 0)
      (f : c • (U*V) = d • (V*U)) (hu : (U*V-V*U).det ≠ 0) :
      U.trace = 0 ∧ V.trace = 0 := by
    have rel : U*V = (d/c) • (V*U) := by
      apply smul_right_injective M hc
      exact f.trans (by dsimp only; rw [smul_smul, mul_div_cancel₀ _ hc])
    have g : U*V-V*U = (d/c-1) • (V*U) := by rw [rel]; module
    rw [g, Matrix.det_smul, Matrix.det_mul] at hu
    have ne := right_ne_zero_of_mul hu
    have hv := (Matrix.isUnit_iff_isUnit_det V).mpr (isUnit_iff_ne_zero.mpr
      (left_ne_zero_of_mul ne))
    have hU := (Matrix.isUnit_iff_isUnit_det U).mpr (isUnit_iff_ne_zero.mpr
      (right_ne_zero_of_mul ne))
    have hq : d/c ≠ 1 := by
      intro he
      apply hu
      simp [he, zero_pow (Fintype.card_pos (α := ι)).ne']
    have hd : d/c ≠ 0 := by
      intro he
      rw [he, zero_smul] at rel
      exact (hU.mul hv).ne_zero rel
    exact ⟨trace_vanish hv hq rel, trace_vanish hU (inv_ne_one.mpr hq)
      (by rw [rel, inv_smul_smul₀ hd])⟩
  rcases hab with ha|hb
  · exact key ha e h
  · have rev : (Y*X-X*Y).det ≠ 0 := by
      rw [← neg_sub, Matrix.det_neg]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h
    exact And.symm (key (U := Y) (V := X) hb e.symm rev)

section Planes
variable {A : Type*} [Ring A] [Algebra ℂ A]

noncomputable def brackets (V : Submodule ℂ A) :=
  span ℂ {z | ∃ x ∈ V, ∃ y ∈ V, x*y-y*x=z}

theorem bracket_line {a b : A} :
    brackets (plane ℂ a b) ≤ ℂ ∙ (a*b-b*a) := by
  apply span_le.mpr
  rintro _ ⟨x,hx,y,hy,rfl⟩
  obtain ⟨u,v,rfl⟩ := mem_span_pair.mp hx
  obtain ⟨w,z,rfl⟩ := mem_span_pair.mp hy
  exact mem_span_singleton.mpr ⟨_, (bracket_expansion u v w z a b).symm⟩

theorem nonnil_basis {V : Submodule ℂ A} (hn : ∃ z ∈ brackets V, ¬ IsNilpotent z)
    {a b : A} (he : V = plane ℂ a b) : ¬ IsNilpotent (a*b-b*a) := by
  subst V
  obtain ⟨z,hz,h⟩ := hn
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp (bracket_line hz)
  exact fun h' => h (h'.smul c)

variable [FiniteDimensional ℂ A]

theorem propositionA (V : Submodule ℂ A) (dim : finrank ℂ V = 2)
    (hn : ∃ z ∈ brackets V, ¬ IsNilpotent z) :
    pure V 2 = V^2 ↔ ∃ x y : A, ∃ q : ℂ, V = plane ℂ x y ∧
      2 < orderOf q ∧ x*y = q • (y*x) := by
  let b := finBasisOfFinrankEq ℂ V dim
  have hv : V = plane ℂ (b 0).val (b 1).val := by
    have h := congrArg (Submodule.map V.subtype) b.span_eq
    rw [Submodule.map_span, V.map_subtype_top] at h
    refine h.symm.trans ?_
    unfold plane
    congr 1
    ext z
    simp [Fin.exists_fin_two,eq_comm]
  have n := nonnil_basis hn hv
  rw [hv]
  exact criterion (fun c => IsAlgClosed.exists_pow_nat_eq c (by decide)) n

theorem recover_order {V : Submodule ℂ A} (hn : ∃ z ∈ brackets V, ¬ IsNilpotent z)
    {x y : A} (he : V = plane ℂ x y) (hq : IsPrimitiveRoot q r) (hr : 2 ≤ r)
    (e : x*y = q • (y*x)) :
    IsLeast {m : ℕ | finrank ℂ (pure V m) < m+1} r ∧
    IsLeast {m : ℕ | pure V m ≠ V^m} r := by
  have nn := nonnil_basis hn he
  have ny : ¬ IsNilpotent (y*x) := by
    intro h
    apply nn
    rw [e, show q • (y*x)-y*x = (q-1) • (y*x) by module]
    exact h.smul _
  obtain ⟨lo,up,gap⟩ := detect hq hr e ny
  rw [← he] at lo up gap
  constructor
  · refine ⟨show finrank ℂ (pure V r) < r+1 by omega, ?_⟩
    intro m hm
    exact le_of_not_gt fun h => (ne_of_lt hm) (lo m h).2
  · refine ⟨fun eq => (ne_of_lt gap) (congrArg (fun U : Submodule ℂ A => finrank ℂ U) eq), ?_⟩
    intro m hm
    exact le_of_not_gt fun h => hm (lo m h).1

end Planes

theorem height_bound [Nonempty ι] (X Y : Mˣ) (hq : IsPrimitiveRoot q r)
    (hr : 2 ≤ r) (e : X.val*Y.val = q • (Y.val*X.val)) :
    let h := deg ℂ (((Y⁻¹).val*X.val)^r)
    1 ≤ h ∧ r*h ≤ Fintype.card ι := by
  let T := (Y⁻¹).val * X.val
  have et : T*Y.val = q • (Y.val*T) := by
    unfold T
    rw [mul_assoc, e, mul_smul_comm, ← mul_assoc, ← mul_assoc, Units.inv_mul,
      Units.mul_inv, one_mul]
  have d := degree_unit (IsIntegral.of_finite ℂ T) (IsIntegral.of_finite ℂ (T^r))
    Y.isUnit (Y⁻¹.isUnit.mul X.isUnit) hq (by omega) et
  have h := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℂ T T.aeval_self_charpoly)
    T.charpoly_monic.ne_zero
  rw [T.charpoly_natDegree_eq_dim] at h
  exact ⟨minpoly.natDegree_pos (IsIntegral.of_finite ℂ (T^r)),d.symm.le.trans h⟩

theorem matrix_corollary [Nonempty ι] (V : Submodule ℂ M) (dim : finrank ℂ V = 2)
    (unit : ∃ z ∈ brackets V, IsUnit z) :
    pure V 2 = V^2 ↔ ∃ X Y : Mˣ, ∃ q : ℂ, V = plane ℂ X.val Y.val ∧
      2 < orderOf q ∧ X.val*Y.val = q • (Y.val*X.val) := by
  obtain ⟨z,hz,hu⟩ := unit
  rw [propositionA V dim ⟨z,hz,hu.not_isNilpotent⟩]
  constructor
  · rintro ⟨x,y,p,hv,hp,he⟩
    rw [hv] at hz
    obtain ⟨a,ha⟩ := mem_span_singleton.mp (bracket_line hz)
    rw [← ha,he,show p • (y*x)-y*x = (p-1) • (y*x) by module,
      smul_smul,Matrix.isUnit_iff_isUnit_det,Matrix.det_smul,Matrix.det_mul] at hu
    obtain ⟨hy,hx⟩ := IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hu).2
    obtain ⟨X,rfl⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hx
    obtain ⟨Y,rfl⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hy
    exact ⟨X,Y,p,hv,hp,he⟩
  · rintro ⟨X,Y,p,hv,hp,he⟩
    exact ⟨X.val,Y.val,p,hv,hp,he⟩

end QuantumPowers
