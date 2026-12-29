module
public import QuantumPowers.Clock
public import QuantumPowers.Grading
@[expose] public section
namespace QuantumPowers
open Module Submodule
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
variable {q : K} {r : ℕ} {x y : A}

theorem commute_poly {u : A} (h : Commute x y)
    (hu : u ∈ Algebra.adjoin K ({x} : Set A)) : Commute u y := by
  have le : Algebra.adjoin K ({x} : Set A) ≤ Subalgebra.centralizer K {y} :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ((Subalgebra.mem_centralizer_iff K).mpr (by simp [h.symm.eq])))
  exact ((Subalgebra.mem_centralizer_iff K).mp (le hu) y (by simp)).symm

theorem normalize_pair [FiniteDimensional K A] [IsAlgClosed K] [CharZero K]
    (hq : IsPrimitiveRoot q r) (hr : 0 < r) (e : x*y=q • (y*x)) (ux : IsUnit x) (uy : IsUnit y) :
    ∃ (D S : A) (U W : Aˣ), D^r=1 ∧ S^r=1 ∧ D*S=q • (S*D) ∧
      U.val ∈ Algebra.adjoin K ({x^r} : Set A) ∧ W.val ∈ Algebra.adjoin K ({y^r} : Set A) ∧
      Commute U.val W.val ∧ Commute U.val D ∧ Commute U.val S ∧
      Commute W.val D ∧ Commute W.val S ∧ x=D*U.val ∧ y=S*W.val := by
  obtain ⟨u,hu,au⟩ := polynomial_root K (ux.pow r) hr
  obtain ⟨w,hw,aw⟩ := polynomial_root K (uy.pow r) hr
  obtain ⟨U,rfl⟩ := (isUnit_pow_iff hr.ne').mp (au.symm ▸ ux.pow r : IsUnit (u^r))
  obtain ⟨W,rfl⟩ := (isUnit_pow_iff hr.ne').mp (aw.symm ▸ uy.pow r : IsUnit (w^r))
  have a := across e r
  have b := through e r
  rw [hq.pow_eq_one,one_smul] at a b
  have c := commute_poly ((Commute.refl x).pow_left r) hu
  have d := commute_poly ((Commute.refl y).pow_left r) hw
  have f := commute_poly (show Commute (x^r) y from a) hu
  have g := commute_poly (show Commute (y^r) x from b.symm) hw
  have z := (commute_poly (f.symm.pow_left r) hw).symm
  refine ⟨x*(U⁻¹).val,y*(W⁻¹).val,U,W,?_,?_,?_,hu,hw,z,
    c.mul_right (Commute.refl _).units_inv_right,f.mul_right z.units_inv_right,
    g.mul_right z.symm.units_inv_right,d.mul_right (Commute.refl _).units_inv_right,
    by simp [mul_assoc],by simp [mul_assoc]⟩
  · rw [c.symm.units_inv_right.mul_pow,← au,← Units.val_pow_eq_pow_val,
      ← Units.inv_pow_eq_pow_inv,Units.mul_inv]
  · rw [d.symm.units_inv_right.mul_pow,← aw,← Units.val_pow_eq_pow_val,
      ← Units.inv_pow_eq_pow_inv,Units.mul_inv]
  · rw [mul_assoc,← mul_assoc (U⁻¹).val,f.units_inv_left.eq,mul_assoc y,← mul_assoc x y,
      e,smul_mul_assoc,mul_assoc y,z.units_inv_left.units_inv_right.eq,mul_assoc y,
      ← mul_assoc (W⁻¹).val,g.units_inv_left.eq,mul_assoc x]

variable {V : Type*} [AddCommGroup V] [Module K V]
theorem preserve_fixed {D T : Module.End K V} (h : Commute T D) :
    ∀ v ∈ D.eigenspace 1, T v ∈ D.eigenspace 1 := by
  intro v hv
  rw [Module.End.mem_eigenspace_iff,← mul_apply_eq_comp,h.symm.eq,mul_apply_eq_comp,
    Module.End.mem_eigenspace_iff.mp hv,map_smul]

theorem standard_form [FiniteDimensional K V] [IsAlgClosed K] [CharZero K] [NeZero r]
    {X Y : Module.End K V} (hq : IsPrimitiveRoot q r) (e : X*Y=q • (Y*X))
    (ux : IsUnit X) (uy : IsUnit Y) :
    ∃ (E : Submodule K V) (U W : Module.End K E)
      (J : (Fin r → E) ≃ₗ[K] V), finrank K V = r*finrank K E ∧
      IsUnit U ∧ IsUnit W ∧ Commute U W ∧
      (∀ v, X (J v) = J (fun i => q^i.val • U (v i))) ∧
      (∀ v, Y (J v) = J (fun i => W (v (i-1)))) := by
  have hr := NeZero.pos r
  obtain ⟨D,S,U,W,hd,hs,rel,_,_,z,a,b,c,d,hx,hy⟩ := normalize_pair hq hr e ux uy
  let E := D.eigenspace 1
  let J := LinearEquiv.ofBijective _ (clock_basis hq hr hd hs rel)
  let A : Module.End K E := U.val.restrict (preserve_fixed a)
  let B : Module.End K E := W.val.restrict (preserve_fixed c)
  have sum (v : Fin r → E) : J v = ∑ i, (S^i.val) (v i).val := rfl
  refine ⟨E,A,B,J,?_,restrict_unit _ U.isUnit,restrict_unit _ W.isUnit,
    show A*B=B*A from LinearMap.ext fun v => Subtype.ext (DFunLike.congr_fun z.eq v.val),?_,?_⟩
  · rw [← J.finrank_eq,Module.finrank_pi_fintype]
    simp [E]
  · intro v
    rw [sum,sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have t := Module.End.mem_eigenspace_iff.mp (A (v i)).property
    rw [one_smul] at t
    rw [hx,← mul_apply_eq_comp,mul_assoc,(b.pow_right _).eq,← mul_assoc,through rel,
      smul_mul_assoc,LinearMap.smul_apply,mul_apply_eq_comp,mul_apply_eq_comp]
    change q^i.val • (S^i.val) (D (A (v i)).val) = _
    rw [t,Submodule.coe_smul_of_tower,map_smul]
  · intro v
    rw [sum,sum,map_sum,← Equiv.sum_comp (Equiv.addRight (1 : Fin r))
      (fun i => (S^i.val) (B (v (i-1))).val)]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = (S^(i+1 : Fin r).val) (B (v (i+1-1))).val
    have step : S^(i+1 : Fin r).val = S^(i.val+1) := by
      cases r with
      | zero => exact Fin.elim0 i
      | succ n =>
        rw [Fin.val_add_one]
        split
        · subst i; rw [pow_zero,Fin.val_last,hs]
        · rfl
    rw [add_sub_cancel_right,step,pow_succ',hy,← mul_apply_eq_comp,mul_assoc,(d.pow_right _).eq,
      ← mul_assoc,mul_apply_eq_comp]
    rfl
end QuantumPowers
