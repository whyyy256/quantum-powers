module

public import QuantumPowers.Singular

@[expose] public section

/-! Simultaneous Fitting decomposition and transport of both ranks. -/
namespace QuantumPowers
open Module Submodule
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
variable {q : K} {X Y : Module.End K E} {P Q : Submodule K E}

noncomputable def joinBlocks (h : IsCompl P Q) :
    (Module.End K P × Module.End K Q) →ₐ[K] Module.End K E :=
  ((P.prodEquivOfIsCompl Q h).conjAlgEquiv K).toAlgHom.comp
      (LinearMap.prodMapAlgHom K P Q)

theorem join_inj (h : IsCompl P Q) : Function.Injective (joinBlocks h) := by
  intro u v eq
  have e : LinearMap.prodMap u.1 u.2 = LinearMap.prodMap v.1 v.2 :=
    ((P.prodEquivOfIsCompl Q h).conjAlgEquiv K).injective eq
  apply Prod.ext
  · exact LinearMap.ext fun a => congrArg (fun f => (f (a,0)).1) e
  · exact LinearMap.ext fun b => congrArg (fun f => (f (0,b)).2) e

theorem join_restrict (h : IsCompl P Q) (hp : ∀ x ∈ P, X x ∈ P) (hq : ∀ x ∈ Q, X x ∈ Q) :
    joinBlocks h (X.restrict hp, X.restrict hq) = X := by
  let L := P.prodEquivOfIsCompl Q h
  apply LinearMap.ext
  intro a
  obtain ⟨⟨b,c⟩,rfl⟩ := L.surjective a
  change L ((LinearMap.prodMap (X.restrict hp) (X.restrict hq)) (L.symm (L (b,c)))) =
    X (L (b,c))
  rw [L.symm_apply_apply]
  exact (map_add X b.val c.val).symm

theorem restrict_iter (hp : ∀ x ∈ P, X x ∈ P) (n : ℕ) (x : P) :
    (((X.restrict hp : Module.End K P)^n) x).val = (X^n) x.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,LinearMap.restrict_apply,
      Submodule.coe_mk,ih]

theorem restrict_nil (hp : ∀ x ∈ P, X x ∈ P) (hn : IsNilpotent X) :
    IsNilpotent (X.restrict hp : Module.End K P) := by
  obtain ⟨n,hn⟩ := hn
  exact ⟨n,LinearMap.ext fun x => Subtype.ext ((restrict_iter hp n x).trans
    (by rw [hn]; rfl))⟩

variable [FiniteDimensional K E]

theorem restrict_unit (hp : ∀ x ∈ P, X x ∈ P) (hu : IsUnit X) :
    IsUnit (X.restrict hp : Module.End K P) := by
  apply (Module.End.isUnit_iff _).mpr
  have inj : Function.Injective (X.restrict hp) := fun _ _ h =>
    Subtype.ext (((Module.End.isUnit_iff _).mp hu).injective (congrArg Subtype.val h))
  exact ⟨inj,LinearMap.surjective_of_injective inj⟩

theorem fitting (h0 : q ≠ 0) (e : X*Y=q • (Y*X)) :
    ∃ (P Q : Submodule K E) (h : IsCompl P Q)
      (a b : Module.End K P) (c d : Module.End K Q),
      joinBlocks h (a,c) = X ∧ joinBlocks h (b,d) = Y ∧
      a*b=q • (b*a) ∧ c*d=q • (d*c) ∧ IsUnit b ∧ IsNilpotent d ∧
      (IsUnit X → IsUnit a ∧ IsUnit c) ∧
      (IsNilpotent X → IsNilpotent a ∧ IsNilpotent c) := by
  obtain ⟨n,hc,hn⟩ := (Y.eventually_isCompl_ker_pow_range_pow.and
    (Filter.eventually_ge_atTop 1)).exists
  let P := LinearMap.range (Y^n)
  let Q := LinearMap.ker (Y^n)
  have preserve (Z : Module.End K E) (s : K) (hs : s ≠ 0) (he : Z*Y=s • (Y*Z)) :
      (∀ x ∈ P, Z x ∈ P) ∧ (∀ x ∈ Q, Z x ∈ Q) := by
    have rel (x : E) : Z ((Y^n) x) = s^n • (Y^n) (Z x) :=
      DFunLike.congr_fun (through he n) x
    constructor
    · rintro _ ⟨x,rfl⟩
      exact ⟨s^n • Z x,by rw [map_smul,rel]⟩
    · intro x hx
      change (Y^n) x = 0 at hx
      change (Y^n) (Z x) = 0
      have h := rel x
      rw [hx,map_zero] at h
      exact (smul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hs)
  obtain ⟨xp,xq⟩ := preserve X q h0 e
  obtain ⟨yp,yq⟩ := preserve Y 1 one_ne_zero (by rw [one_smul])
  have rel {S : Submodule K E} (fx : ∀ x ∈ S, X x ∈ S) (fy : ∀ x ∈ S, Y x ∈ S) :
      (X.restrict fx : Module.End K S) * Y.restrict fy = q • (Y.restrict fy * X.restrict fx) :=
    LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun e x.val)
  refine ⟨P,Q,hc.symm,_,_,_,_,join_restrict _ xp xq,join_restrict _ yp yq,
    rel xp yp,rel xq yq,?_,?_,fun h => ⟨restrict_unit xp h,restrict_unit xq h⟩,
    fun h => ⟨restrict_nil xp h,restrict_nil xq h⟩⟩
  · apply (Module.End.isUnit_iff _).mpr
    have inj : Function.Injective (Y.restrict yp) := by
      rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
      intro x hx
      have hz : Y x.val = 0 := congrArg Subtype.val hx
      apply Subtype.ext
      apply Submodule.disjoint_def.mp hc.disjoint _ _ x.property
      rw [LinearMap.mem_ker,← Nat.sub_add_cancel hn,pow_succ,mul_apply_eq_comp,hz,map_zero]
    exact ⟨inj,LinearMap.surjective_of_injective inj⟩
  · exact ⟨n,LinearMap.ext fun x => Subtype.ext ((restrict_iter yq n x).trans x.property)⟩

section Maps
variable {A B C : Type*} [Ring A] [Ring B] [Ring C]
    [Algebra K A] [Algebra K B] [Algebra K C]

def regroup : ((A × B) × C) →ₐ[K] A × (B × C) where
  toFun p := (p.1.1,p.1.2,p.2)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem regroup_inj : Function.Injective (regroup (K := K) (A := A) (B := B) (C := C)) :=
  fun _ _ h => congrArg (fun p : A × B × C => ((p.1,p.2.1),p.2.2)) h

theorem transport (f : A →ₐ[K] B) (inj : Function.Injective f) (x y : A) (m : ℕ) :
    finrank K ↥(plane K (f x) (f y) ^ m) = finrank K ↥(plane K x y ^ m) ∧
    finrank K (pure (plane K (f x) (f y)) m) = finrank K (pure (plane K x y) m) := by
  have eq : plane K (f x) (f y) = (plane K x y).map f.toLinearMap := by
    rw [plane,plane,Submodule.map_span,Set.image_pair]
    rfl
  have h (V : Submodule K A) :
      pure (V.map f.toLinearMap) m = (pure V m).map f.toLinearMap := by
    rw [pure,pure,Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨_,⟨w,hw,rfl⟩,map_pow f w m⟩
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨_,⟨w,hw,rfl⟩,(map_pow f w m).symm⟩
  rw [eq,← Submodule.map_pow,h,map_rank f.toLinearMap inj,map_rank f.toLinearMap inj]
  exact ⟨rfl,rfl⟩

theorem ratio_relation {s : K} {x : A} (y : Aˣ) (e : x*y.val = s • (y.val*x)) :
    ((y⁻¹).val*x)*y.val=s • (y.val*((y⁻¹).val*x)) := by
  rw [mul_assoc,e,mul_smul_comm,← mul_assoc,← mul_assoc,Units.inv_mul,Units.mul_inv,one_mul]

theorem ratio_nil {s : K} {x : A} (y : Aˣ) (h0 : s ≠ 0) (e : x*y.val = s • (y.val*x))
    (hn : IsNilpotent x) : IsNilpotent ((y⁻¹).val*x) := by
  obtain ⟨n,h⟩ := hn
  have eq := normalized h0 (ratio_relation y e) n n le_rfl
  rw [← mul_assoc,Units.mul_inv,one_mul,term,h,mul_zero,smul_zero] at eq
  exact ⟨n,(y.isUnit.pow n).mul_right_inj.mp (eq.symm.trans (mul_zero _).symm)⟩

theorem flip_rel {s : K} {x y : A} (hs : s ≠ 0) (e : x*y = s • (y*x)) :
    y*x = s⁻¹ • (x*y) := by rw [e,inv_smul_smul₀ hs]

end Maps

theorem joined_formula [CharZero K] {r : ℕ} (hq : IsPrimitiveRoot q r) (hr : 2 ≤ r)
    {P Q : Submodule K E} {L M : Submodule K P} {N O : Submodule K Q}
    {a b : Module.End K L} {c d : Module.End K M} {e f : Module.End K N} {g h : Module.End K O}
    (ha : IsUnit a) (hb : IsUnit b) (hc : IsNilpotent c) (hd : IsUnit d)
    (he : IsUnit e) (hf : IsNilpotent f) (hg : IsNilpotent g) (hh : IsNilpotent h)
    (ab : a*b=q • (b*a)) (cd : c*d=q • (d*c)) (ef : e*f=q • (f*e)) (gh : g*h=q • (h*g)) :
    ∃ H u v : ℕ, ∀ m ≥ finrank K O,
    let V := plane K (((a,c),e),g) (((b,d),f),h)
    let s := m%r+1
    finrank K ↥(V^m) = min (m+1) (r*H+u+v) ∧
    finrank K (pure V m) = min (s*(m/r+1)) (s*H+slots r s u+slots r s v) := by
  obtain ⟨B,rfl⟩ := hb
  obtain ⟨D,rfl⟩ := hd
  obtain ⟨F,rfl⟩ := he
  have h0 := hq.ne_zero (by omega)
  have ba := ratio_relation (A := Module.End K L) (K := K) (x := a) B ab
  have dc := ratio_relation (A := Module.End K M) (K := K) (x := c) D cd
  have fe := flip_rel (A := Module.End K N) (x := F.val) (y := f) h0 ef
  have ef' := ratio_relation (A := Module.End K N) (K := K) (x := f) F fe
  refine ⟨deg K (((B⁻¹).val*a)^r),deg K ((D⁻¹).val*c),deg K ((F⁻¹).val*f),?_⟩
  intro m hm
  have aux := propositionB (A := Module.End K L) (B := Module.End K M) (D := Module.End K N)
    (y := B.val) (b := D.val) (x := F.val) (t := (B⁻¹).val*a) (n := (D⁻¹).val*c)
    (z := (F⁻¹).val*f) hq hr B.isUnit (B⁻¹.isUnit.mul ha) ba
    D.isUnit (ratio_nil (A := Module.End K M) (x := c) D h0 cd hc) dc
    F.isUnit (ratio_nil (A := Module.End K N) (x := f) F (inv_ne_zero h0) fe hf)
    ef' hg hh gh m hm
  dsimp only at aux ⊢
  rw [← mul_assoc B.val, ← mul_assoc D.val, ← mul_assoc F.val,Units.mul_inv,
      Units.mul_inv,Units.mul_inv,one_mul,one_mul,one_mul] at aux
  exact aux

/-- No block decomposition is required as input. The common threshold is
bounded by the dimension of the representation, even when both maps are singular. -/
theorem singular_ranks [CharZero K] {r : ℕ} (hq : IsPrimitiveRoot q r) (hr : 2 ≤ r)
    (e : X*Y=q • (Y*X)) :
    ∃ H u v w : ℕ, w ≤ finrank K E ∧ ∀ m ≥ w,
    let V := plane K X Y
    let s := m%r+1
    finrank K ↥(V^m) = min (m+1) (r*H+u+v) ∧
    finrank K (pure V m) = min (s*(m/r+1)) (s*H+slots r s u+slots r s v) := by
  have h0 := hq.ne_zero (by omega)
  obtain ⟨P,Q,pq,a,b,c,d,eqX,eqY,ab,cd,hb,hd,_,_⟩ := fitting h0 e
  obtain ⟨L,M,lm,y₁,x₁,y₂,x₂,ey,ex,e₁,e₂,i₁,n₂,up,_⟩ :=
    fitting (inv_ne_zero h0) (flip_rel (A := Module.End K P) (x := a) (y := b) h0 ab)
  obtain ⟨N,O,no,y₃,x₃,y₄,x₄,fy,fx,e₃,e₄,i₃,n₄,_,np⟩ :=
    fitting (inv_ne_zero h0) (flip_rel (A := Module.End K Q) (x := c) (y := d) h0 cd)
  obtain ⟨H,u,v,formula⟩ := joined_formula hq hr i₁ (up hb).1 n₂ (up hb).2
    i₃ (np hd).1 n₄ (np hd).2 (by rw [e₁,smul_inv_smul₀ h0])
    (by rw [e₂,smul_inv_smul₀ h0])
    (by rw [e₃,smul_inv_smul₀ h0])
    (by rw [e₄,smul_inv_smul₀ h0])
  refine ⟨H,u,v,finrank K O,(Submodule.finrank_le O).trans (Submodule.finrank_le Q),?_⟩
  intro m hm
  let F := (joinBlocks pq).comp (((joinBlocks lm).prodMap (joinBlocks no)).comp
    (regroup (K := K) (A := Module.End K L × Module.End K M)
      (B := Module.End K N) (C := Module.End K O)))
  have inj : Function.Injective F :=
    (join_inj pq).comp ((Prod.map_injective.mpr ⟨join_inj lm,join_inj no⟩).comp (regroup_inj (K := K)))
  let x := (((x₁,x₂),x₃),x₄)
  let y := (((y₁,y₂),y₃),y₄)
  have hx : F x = X := by
    change joinBlocks pq (joinBlocks lm (x₁,x₂),joinBlocks no (x₃,x₄)) = X
    rw [ex,fx,eqX]
  have hy : F y = Y := by
    change joinBlocks pq (joinBlocks lm (y₁,y₂),joinBlocks no (y₃,y₄)) = Y
    rw [ey,fy,eqY]
  obtain ⟨w,p⟩ := transport F inj x y m
  rw [hx,hy] at w p
  exact ⟨w.trans (formula m hm).1,p.trans (formula m hm).2⟩

theorem singular_matrices [CharZero K] {r : ℕ} (hq : IsPrimitiveRoot q r) (hr : 2 ≤ r)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {x y : Matrix ι ι K} (e : x*y=q • (y*x)) :
    ∃ H u v w : ℕ, w ≤ Fintype.card ι ∧ ∀ m ≥ w,
    let V := plane K x y
    let s := m%r+1
    finrank K ↥(V^m) = min (m+1) (r*H+u+v) ∧
    finrank K (pure V m) = min (s*(m/r+1)) (s*H+slots r s u+slots r s v) := by
  let F : Matrix ι ι K ≃ₐ[K] Module.End K (ι → K) := Matrix.toLinAlgEquiv'
  have h : F x * F y = q • (F y * F x) := by rw [← map_mul,e,map_smul,map_mul]
  obtain ⟨H,u,v,w,b,formula⟩ := singular_ranks hq hr h
  rw [Module.finrank_pi] at b
  refine ⟨H,u,v,w,b,fun m hm => ?_⟩
  obtain ⟨rw₁,rw₂⟩ := transport F.toAlgHom F.injective x y m
  exact ⟨rw₁.symm.trans (formula m hm).1,rw₂.symm.trans (formula m hm).2⟩

end QuantumPowers
