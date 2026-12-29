module
public import QuantumPowers.Standard
@[expose] public section
namespace QuantumPowers
open Module Submodule
noncomputable section
variable {K E V R : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup V] [Module K V] [Ring R] [Algebra K R] {r : ℕ}

def blockRep (r : ℕ) (f : R →ₐ[K] Module.End K E) :
    Matrix (Fin r) (Fin r) R →ₐ[K] Module.End K (Fin r → E) where
  toFun M :=
    { toFun := fun v i => ∑ j, f (M i j) (v j)
      map_add' := by intros; funext; simp [Finset.sum_add_distrib]
      map_smul' := by intros; funext; simp [Finset.smul_sum] }
  map_zero' := by apply LinearMap.ext; intro v; funext; simp
  map_one' := by
    apply LinearMap.ext; intro v; funext i
    simp [Matrix.one_apply,apply_ite,ite_apply]
  map_add' := by intros; apply LinearMap.ext; intro v; funext; simp [Finset.sum_add_distrib]
  map_mul' M N := by
    apply LinearMap.ext; intro v; funext i
    change ∑ j, f ((M*N) i j) (v j) = ∑ k, f (M i k) (∑ j, f (N k j) (v j))
    simp only [Matrix.mul_apply,map_sum,LinearMap.sum_apply,map_mul,mul_apply_eq_comp]
    rw [Finset.sum_comm]
  commutes' c := by
    apply LinearMap.ext; intro v; funext i
    simp [Algebra.algebraMap_eq_smul_one,Matrix.one_apply,apply_ite,ite_apply]

theorem block_inj (f : R →ₐ[K] Module.End K E) (hf : Function.Injective f) :
    Function.Injective (blockRep r f) := by
  intro M N eq
  ext i j
  apply hf
  apply LinearMap.ext
  intro v
  have h := DFunLike.congr_fun eq (Pi.single j v)
  simpa [blockRep,Pi.single_apply,apply_ite] using congrFun h i

variable {D S : Module.End K V}
def fixedRep (D : Module.End K V) (R : Subalgebra K (Module.End K V))
    (h : ∀ u ∈ R, Commute u D) : R →ₐ[K] Module.End K (D.eigenspace 1) where
  toFun u := u.val.restrict (preserve_fixed (h _ u.property))
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem fixed_inj (R : Subalgebra K (Module.End K V))
    (h : ∀ u ∈ R, Commute u D) (g : ∀ u ∈ R, Commute u S)
    (j : Function.Surjective (assemble D S r)) : Function.Injective (fixedRep D R h) := by
  intro a b eq
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := j v
  change a.val (∑ i, (S^i.val) (w i).val) = b.val (∑ i, (S^i.val) (w i).val)
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_apply_eq_comp,← mul_apply_eq_comp b.val,(g _ a.property).pow_right i.val |>.eq,
      (g _ b.property).pow_right i.val |>.eq,mul_apply_eq_comp,mul_apply_eq_comp]
  exact congrArg (S^i.val) (congrArg Subtype.val (DFunLike.congr_fun eq (w i)))

theorem place_blocks [NeZero r] {q : K} (hs : S^r = 1)
    (e : D*S=q • (S*D)) (j : Function.Bijective (assemble D S r))
    (R : Subalgebra K (Module.End K V))
    (h : ∀ u ∈ R, Commute u D) (g : ∀ u ∈ R, Commute u S) :
    ∃ F : Matrix (Fin r) (Fin r) R →ₐ[K] Module.End K V,
      Function.Injective F ∧ D ∈ F.range ∧ S ∈ F.range ∧ R ≤ F.range := by
  let E := D.eigenspace 1
  let J := LinearEquiv.ofBijective _ j
  let f := fixedRep D R h
  let F := (LinearEquiv.conjAlgEquiv K J).toAlgHom.comp (blockRep r f)
  have test (M : Matrix (Fin r) (Fin r) R) (T : Module.End K V)
      (eq : ∀ v : Fin r → E, ∑ i, (S^i.val) (∑ j, f (M i j) (v j)).val =
        ∑ i, T ((S^i.val) (v i).val)) : F M = T := by
    apply LinearMap.ext
    intro w
    obtain ⟨v,rfl⟩ := J.surjective w
    change J (blockRep r f M (J.symm (J v))) = T (J v)
    rw [J.symm_apply_apply]
    have a := eq v
    rw [← map_sum] at a
    exact a
  refine ⟨F,(LinearEquiv.conjAlgEquiv K J).injective.comp (block_inj f (fixed_inj R h g j.2)),?_,?_,?_⟩
  · refine ⟨Matrix.diagonal (fun i => algebraMap K R (q^i.val)),test _ _ ?_⟩
    intro v
    refine Finset.sum_congr rfl fun i _ => ?_
    have a := Module.End.mem_eigenspace_iff.mp (v i).property
    rw [one_smul] at a
    rw [← mul_apply_eq_comp D,through e,LinearMap.smul_apply,mul_apply_eq_comp,a]
    rw [Finset.sum_eq_single i]
    · simp [Algebra.algebraMap_eq_smul_one]
    · intro b _ ne; simp [Ne.symm ne]
    · simp
  · refine ⟨Matrix.of (fun i j => if i-1=j then 1 else 0),test _ _ ?_⟩
    intro v
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin r))
      (fun i => (S^i.val) (∑ j, f ((Matrix.of (fun i j : Fin r => if i-1=j then (1:R) else 0)) i j) (v j)).val)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have step : S^(i+1 : Fin r).val = S^(i.val+1) := by
      cases r with
      | zero => exact Fin.elim0 i
      | succ n =>
        rw [Fin.val_add_one]
        split
        · subst i; rw [pow_zero,Fin.val_last,hs]
        · rfl
    simp only [Equiv.coe_addRight,Matrix.of_apply,add_sub_cancel_right,step]
    rw [Finset.sum_eq_single i]
    · simp [pow_succ']
    · intro b _ ne; simp [Ne.symm ne]
    · simp
  · intro u hu
    refine ⟨Matrix.diagonal (fun _ => (⟨u,hu⟩ : R)),test _ _ ?_⟩
    intro v
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [Matrix.diagonal_apply_eq,← mul_apply_eq_comp u,((g _ hu).pow_right i.val).eq]
      rfl
    · intro b _ ne; simp [Ne.symm ne]
    · simp

variable [FiniteDimensional K V] [IsAlgClosed K] [CharZero K] [NeZero r]
  {X Y : Module.End K V} {q : K}

theorem matrix_model (hq : IsPrimitiveRoot q r) (e : X*Y=q • (Y*X))
    (ux : IsUnit X) (uy : IsUnit Y) :
    let B := Algebra.adjoin K ({X,Y} : Set (Module.End K V))
    let Z := Algebra.adjoin K ({X^r,Y^r} : Set (Module.End K V))
    ∃ F : Matrix (Fin r) (Fin r) Z →ₐ[K] Module.End K V,
      Function.Injective F ∧ F.range = B ∧
      ∀ M, F M ∈ commSpace B.toSubmodule ↔ M.trace = 0 := by
  let B := Algebra.adjoin K ({X,Y} : Set (Module.End K V))
  let Z := Algebra.adjoin K ({X^r,Y^r} : Set (Module.End K V))
  have hr := NeZero.pos r
  obtain ⟨D,S,U,W,hd,hs,rel,mu,mw,_,_,_,_,_,hx,hy⟩ := normalize_pair hq hr e ux uy
  obtain ⟨cen,dim,lie⟩ := torus_ranks hq hr e ux uy
  have iu : U.val ∈ Z := Algebra.adjoin_mono (by simp : ({X^r} : Set (Module.End K V)) ⊆ {X^r,Y^r}) mu
  have iw : W.val ∈ Z := Algebra.adjoin_mono (by simp : ({Y^r} : Set (Module.End K V)) ⊆ {X^r,Y^r}) mw
  have central (u : Module.End K V) (hu : u ∈ Z) (v : Module.End K V) (hv : v ∈ B) :
      Commute u v := by
    have t : u ∈ B ⊓ Subalgebra.centralizer K {X,Y} := cen ▸ hu
    have sub : B ≤ Subalgebra.centralizer K {u} := by
      apply Algebra.adjoin_le
      intro a ha
      exact (Subalgebra.mem_centralizer_iff K).mpr (by
        intro b hb
        rw [Set.mem_singleton_iff.mp hb]
        exact ((Subalgebra.mem_centralizer_iff K).mp t.2 a ha).symm)
    exact (Subalgebra.mem_centralizer_iff K).mp (sub hv) u (by simp)
  have zb : Z ≤ B := cen.le.trans inf_le_left
  have cd (u) (hu : u ∈ Z) : Commute u D := by
    have h := (central u hu X (Algebra.subset_adjoin (by simp))).mul_right
      (central u hu U.val (zb iu)).units_inv_right
    rwa [hx,mul_assoc,Units.mul_inv,mul_one] at h
  have cs (u) (hu : u ∈ Z) : Commute u S := by
    have h := (central u hu Y (Algebra.subset_adjoin (by simp))).mul_right
      (central u hu W.val (zb iw)).units_inv_right
    rwa [hy,mul_assoc,Units.mul_inv,mul_one] at h
  obtain ⟨F,inj,d,s,z⟩ := place_blocks hs rel (clock_basis hq hr hd hs rel) Z cd cs
  have sub : B ≤ F.range := by
    apply Algebra.adjoin_le
    intro a ha
    rcases (show a=X ∨ a=Y by simpa using ha) with rfl|rfl
    · rw [hx]; exact F.range.mul_mem d (z iu)
    · rw [hy]; exact F.range.mul_mem s (z iw)
  have rank : finrank K (Matrix (Fin r) (Fin r) Z) = r^2 * finrank K Z := by
    simp [finrank_matrix,pow_two]
  have sz : finrank K F.range = finrank K B :=
    (AlgEquiv.ofInjective F inj).toLinearEquiv.finrank_eq.symm.trans (rank.trans dim.symm)
  have eq : F.range = B := by
    have t := eq_of_le_of_finrank_eq (show B.toSubmodule ≤ F.range.toSubmodule from sub) sz.symm
    exact Subalgebra.ext fun a => show a ∈ F.range.toSubmodule ↔ a ∈ B.toSubmodule by rw [t]
  refine ⟨F,inj,eq,?_⟩
  let tr := Matrix.traceLinearMap (Fin r) K Z
  let T := tr.ker
  have dec : finrank K T = (r^2-1)*finrank K Z := by
    have h := tr.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (show Function.Surjective tr from Matrix.trace_surjective),
      finrank_top,rank] at h
    unfold T
    rw [Nat.sub_mul,one_mul]
    omega
  have zero (M N : Matrix (Fin r) (Fin r) Z) : (M*N-N*M).trace = 0 := by
    rw [Matrix.trace_sub,sub_eq_zero]
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Subtype.ext (central _ (M j i).property _ (zb (N i j).property)).eq
  have le : commSpace B.toSubmodule ≤ T.map F.toLinearMap := by
    apply span_le.mpr
    rintro _ ⟨a,ha,b,hb,rfl⟩
    obtain ⟨M,rfl⟩ := sub ha
    obtain ⟨N,rfl⟩ := sub hb
    exact ⟨M*N-N*M,zero _ _,by simp⟩
  have same := eq_of_le_of_finrank_eq le
    (lie.trans (dec.symm.trans (map_rank F.toLinearMap inj).symm))
  intro M
  change F M ∈ commSpace B.toSubmodule ↔ _
  rw [same]
  exact ⟨fun ⟨N,hN,h⟩ => (show N = M from inj h) ▸ (show N.trace = 0 from hN),
    fun h => ⟨M,h,rfl⟩⟩

end
end QuantumPowers
