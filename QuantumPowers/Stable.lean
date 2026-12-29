module
public import QuantumPowers.Flags
@[expose] public section
namespace QuantumPowers
open Module Submodule
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
variable {X Y C : Module.End K E} {q : K}

theorem stable_spaces (e : X*C = q • (C*X)) (h : q ≠ 0) (n : ℕ) :
    (∀ v ∈ LinearMap.ker (C^n), X v ∈ LinearMap.ker (C^n)) ∧
    (∀ v ∈ LinearMap.range (C^n), X v ∈ LinearMap.range (C^n)) := by
  have g (v : E) : X ((C^n) v) = q^n • (C^n) (X v) :=
    DFunLike.congr_fun (through e n) v
  constructor
  · intro v hv
    have a := g v
    rw [LinearMap.mem_ker] at hv
    rw [hv,map_zero] at a
    exact (smul_eq_zero.mp a.symm).resolve_left (pow_ne_zero _ h)
  · rintro _ ⟨v,rfl⟩
    exact ⟨q^n • X v,by rw [map_smul,g]⟩

variable [FiniteDimensional K E]
theorem stable_split (C : Module.End K E) :
    let n := finrank K E
    let P := LinearMap.range (C^n)
    let Q := LinearMap.ker (C^n)
    IsCompl P Q ∧ ∀ v ∈ P, C v = 0 → v = 0 := by
  let n := finrank K E
  let P := LinearMap.range (C^n)
  let Q := LinearMap.ker (C^n)
  have aux (v : E) (hv : v ∈ P) (i : ℕ) (hi : (C^i) v = 0) : v = 0 := by
    obtain ⟨u,rfl⟩ := hv
    exact C.ker_pow_le_ker_pow_finrank (i+n)
      (show u ∈ LinearMap.ker (C^(i+n)) by rw [LinearMap.mem_ker,pow_add,mul_apply_eq_comp,hi])
  have dis : Disjoint P Q := Submodule.disjoint_def.mpr fun v h t => aux v h n t
  refine ⟨⟨dis,?_⟩,fun v h t => aux v h 1 (by simpa)⟩
  apply codisjoint_iff.mpr
  apply eq_top_of_finrank_eq
  have dim := finrank_sup_add_finrank_inf_eq P Q
  rw [dis.eq_bot,finrank_bot,add_zero] at dim
  exact dim.trans (C^n).finrank_range_add_finrank_ker

theorem commutator_split [IsAlgClosed K] (h0 : q ≠ 0) (h1 : q ≠ 1) (e : X*Y = q • (Y*X)) :
    let C := X*Y-Y*X
    let n := finrank K E
    let P := LinearMap.range (C^n)
    let Q := LinearMap.ker (C^n)
    IsCompl P Q ∧
    ∃ (xp : ∀ v ∈ P, X v ∈ P) (yp : ∀ v ∈ P, Y v ∈ P)
      (xk : ∀ v ∈ Q, X v ∈ Q) (yk : ∀ v ∈ Q, Y v ∈ Q),
      IsUnit (X.restrict xp) ∧ IsUnit (Y.restrict yp) ∧
      q ^ finrank K P = 1 ∧ Flag (X.restrict xk) (Y.restrict yk) ⊤ := by
  let C := X*Y-Y*X
  let n := finrank K E
  let P := LinearMap.range (C^n)
  let Q := LinearMap.ker (C^n)
  have xc : X*C = q • (C*X) := by
    unfold C
    rw [e,mul_sub,mul_smul_comm,← mul_assoc,e,smul_mul_assoc,sub_mul,smul_mul_assoc,smul_sub]
  have cy : C*Y = q • (Y*C) := by
    unfold C
    rw [e,sub_mul,smul_mul_assoc,mul_assoc,e,mul_smul_comm,mul_sub,mul_smul_comm,smul_sub]
  obtain ⟨xk,xp⟩ := stable_spaces xc h0 n
  obtain ⟨yk,yp⟩ := stable_spaces (flip_rel h0 cy) (inv_ne_zero h0) n
  obtain ⟨co,inj⟩ := stable_split C
  let A : Module.End K P := X.restrict xp
  let B : Module.End K P := Y.restrict yp
  have eq : A*B = q • (B*A) := LinearMap.ext fun v => Subtype.ext (DFunLike.congr_fun e v.val)
  have unit : IsUnit (B*A) := by
    have i : Function.Injective ⇑(B*A) := by
      rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
      intro v hv
      have z : (Y*X) v.val = 0 := congrArg Subtype.val hv
      apply Subtype.ext
      apply inj _ v.property
      simp [C,e,show Y (X v.val) = 0 from z]
    exact (Module.End.isUnit_iff _).mpr ⟨i,LinearMap.surjective_of_injective i⟩
  obtain ⟨b,a⟩ := IsUnit.mul_iff.mp unit
  refine ⟨co,xp,yp,xk,yk,a,b,?_,?_⟩
  · have d := congrArg LinearMap.det eq
    rw [LinearMap.det_smul,map_mul,map_mul,mul_comm (LinearMap.det A)] at d
    have u := (LinearMap.isUnit_iff_isUnit_det _).mp unit
    rw [map_mul] at u
    exact u.mul_left_inj.mp (d.symm.trans (one_mul _).symm)
  · have rel : (X.restrict xk : Module.End K Q)*Y.restrict yk =
        q • (Y.restrict yk*X.restrict xk) :=
      LinearMap.ext fun v => Subtype.ext (DFunLike.congr_fun e v.val)
    apply (triangular_iff h0 h1 rel).mpr
    have s : ∀ v ∈ Q, C v ∈ Q := fun v h => Q.sub_mem (xk _ (yk v h)) (yk _ (xk v h))
    have eqc : (X.restrict xk : Module.End K Q)*Y.restrict yk - Y.restrict yk*X.restrict xk =
        C.restrict s := LinearMap.ext fun _ => Subtype.ext rfl
    rw [eqc]
    exact ⟨n,LinearMap.ext fun v => Subtype.ext ((restrict_iter s n v).trans v.property)⟩

end QuantumPowers
