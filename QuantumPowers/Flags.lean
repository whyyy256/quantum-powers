module
public import QuantumPowers.Fitting
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
@[expose] public section
namespace QuantumPowers
open Module Submodule
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
variable {X Y : Module.End K E} {q : K}

/-- A common invariant flag built by adjoining one eigenline on each quotient. -/
inductive Flag (X Y : Module.End K E) : Submodule K E → Prop
  | start : Flag X Y ⊥
  | step {U : Submodule K E} (h : Flag X Y U) (v : E) (hv : v ∉ U) (a b : K)
      (hx : X v - a • v ∈ U) (hy : Y v - b • v ∈ U) : Flag X Y (U ⊔ K ∙ v)

theorem step_stable {U : Submodule K E} {v : E} {a : K}
    (s : U ≤ U.comap X) (h : X v - a • v ∈ U) :
    U ⊔ K ∙ v ≤ (U ⊔ K ∙ v).comap X := by
  refine sup_le (fun u hu => mem_sup_left (show X u ∈ U from s hu))
    ((span_singleton_le_iff_mem ..).mpr ?_)
  exact show X v ∈ U ⊔ K ∙ v from mem_sup.mpr
    ⟨_,h,_,mem_span_singleton.mpr ⟨a,rfl⟩,sub_add_cancel _ _⟩

theorem Flag.stable {U : Submodule K E} (f : Flag X Y U) :
    U ≤ U.comap X ∧ U ≤ U.comap Y := by
  induction f with
  | start => exact ⟨bot_le,bot_le⟩
  | step _ _ _ _ _ x y ih => exact ⟨step_stable ih.1 x,step_stable ih.2 y⟩

theorem Flag.nil {U : Submodule K E} (f : Flag X Y U) :
    ∃ n : ℕ, ∀ v ∈ U, ((X*Y-Y*X)^n) v = 0 := by
  induction f with
  | start => exact ⟨0,by simp⟩
  | @step U f v hv a b hx hy ih =>
    obtain ⟨n,h⟩ := ih
    obtain ⟨sx,sy⟩ := f.stable
    have u : X (Y v) - (b*a) • v ∈ U := by
      have t : X (Y v - b • v) ∈ U := sx hy
      simpa [map_sub,map_smul,smul_sub,smul_smul] using U.add_mem t (U.smul_mem b hx)
    have w : Y (X v) - (a*b) • v ∈ U := by
      have t : Y (X v - a • v) ∈ U := sy hx
      simpa [map_sub,map_smul,smul_sub,smul_smul] using U.add_mem t (U.smul_mem a hy)
    rw [mul_comm] at w
    have c : (X*Y-Y*X) v ∈ U := by simpa using U.sub_mem u w
    refine ⟨n+1,?_⟩
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp hz
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp hy
    rw [pow_succ,mul_apply_eq_comp,map_add,map_smul]
    exact h _ (U.add_mem (U.sub_mem (sx (sy hx)) (sy (sx hx))) (U.smul_mem t c))

variable [FiniteDimensional K E] [IsAlgClosed K]

theorem common_zero [Nontrivial E] (e : X*Y = q • (Y*X)) (s : ¬ Function.Injective X) :
    ∃ v : E, v ≠ 0 ∧ X v = 0 ∧ ∃ b : K, Y v = b • v := by
  have st (v : E) (hv : v ∈ LinearMap.ker X) : Y v ∈ LinearMap.ker X := by
    change X (Y v) = 0
    change X v = 0 at hv
    change (X*Y) v = 0
    rw [e,LinearMap.smul_apply,mul_apply_eq_comp,hv,map_zero,smul_zero]
  let : Nontrivial (LinearMap.ker X) := Submodule.nontrivial_iff_ne_bot.mpr
    (mt LinearMap.ker_eq_bot.mp s)
  obtain ⟨b,hb⟩ := Module.End.exists_eigenvalue (K := K) (Y.restrict st)
  obtain ⟨v,hv⟩ := hb.exists_hasEigenvector
  exact ⟨v.val,fun h => hv.2 (Subtype.ext h),v.property,b,congrArg Subtype.val hv.apply_eq_smul⟩

theorem common_vector [Nontrivial E] (h0 : q ≠ 0) (h1 : q ≠ 1) (e : X*Y = q • (Y*X))
    (nil : IsNilpotent (X*Y-Y*X)) : ∃ v : E, v ≠ 0 ∧ ∃ a b : K, X v = a • v ∧ Y v = b • v := by
  by_cases i : Function.Injective X
  · have j : ¬ Function.Injective Y := by
      intro j
      apply nil.not_isUnit
      rw [e,show q • (Y*X)-Y*X = (q-1) • (Y*X) by module,Module.End.isUnit_iff]
      have u := (Module.End.isUnit_iff Y).mpr ⟨j,LinearMap.surjective_of_injective j⟩
      have w := (Module.End.isUnit_iff X).mpr ⟨i,LinearMap.surjective_of_injective i⟩
      rw [← Module.End.isUnit_iff,Algebra.smul_def]
      exact ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h1)).map _).mul (u.mul w)
    obtain ⟨v,hv,hy,a,hx⟩ := common_zero (flip_rel h0 e) j
    exact ⟨v,hv,a,0,hx,by rwa [zero_smul]⟩
  · obtain ⟨v,hv,hx,b,hy⟩ := common_zero e i
    exact ⟨v,hv,0,b,by rwa [zero_smul],hy⟩

theorem triangular_iff (h0 : q ≠ 0) (h1 : q ≠ 1) (e : X*Y = q • (Y*X)) :
    Flag X Y ⊤ ↔ IsNilpotent (X*Y-Y*X) := by
  constructor
  · intro f
    obtain ⟨n,h⟩ := f.nil
    exact ⟨n,LinearMap.ext fun v => h v trivial⟩
  intro nil
  suffices aux : ∀ i ≤ finrank K E, ∃ U, Flag X Y U ∧ i ≤ finrank K U by
    obtain ⟨U,f,h⟩ := aux _ le_rfl
    rwa [← eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le U) h)]
  intro i hi
  induction i with
  | zero => exact ⟨⊥,.start,Nat.zero_le _⟩
  | succ i ih =>
    obtain ⟨U,f,le⟩ := ih (by omega)
    by_cases top : U = ⊤
    · exact ⟨U,f,by rw [top,finrank_top]; exact hi⟩
    obtain ⟨x,hx⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr top)
    let : Nontrivial (E ⧸ U) := ⟨⟨U.mkQ x,0,fun h => hx.2 ((Quotient.mk_eq_zero U).mp h)⟩⟩
    let A : Module.End K (E ⧸ U) := U.mapQ U X f.stable.1
    let B : Module.End K (E ⧸ U) := U.mapQ U Y f.stable.2
    have rel : A*B = q • (B*A) := by
      apply LinearMap.ext
      intro z
      obtain ⟨v,rfl⟩ := U.mkQ_surjective z
      change U.mkQ ((X*Y) v) = q • U.mkQ ((Y*X) v)
      rw [e,LinearMap.smul_apply,map_smul]
    have n : IsNilpotent (A*B-B*A) := by
      have iter (n : ℕ) (v : E) :
          ((A*B-B*A)^n) (U.mkQ v) = U.mkQ (((X*Y-Y*X)^n) v) := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ',pow_succ' (X*Y-Y*X),mul_apply_eq_comp,ih,mul_apply_eq_comp,
            LinearMap.sub_apply,LinearMap.sub_apply,map_sub]
          rfl
      obtain ⟨n,hn⟩ := nil
      refine ⟨n,LinearMap.ext fun z => ?_⟩
      obtain ⟨v,rfl⟩ := U.mkQ_surjective z
      rw [iter,hn,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
    obtain ⟨z,hz,a,b,ha,hb⟩ := common_vector h0 h1 rel n
    obtain ⟨v,rfl⟩ := U.mkQ_surjective z
    have nv : v ∉ U := fun h => hz ((Quotient.mk_eq_zero U).mpr h)
    have lt : U < U ⊔ K ∙ v := lt_of_le_of_ne le_sup_left fun eq =>
      nv (eq.symm ▸ (show v ∈ U ⊔ K ∙ v from mem_sup_right (mem_span_singleton_self _)))
    refine ⟨_,.step f v nv a b ?_ ?_,lt_of_le_of_lt le (finrank_lt_finrank_of_lt lt)⟩
    · apply (Quotient.mk_eq_zero U).mp
      change U.mkQ (X v - a • v) = 0
      rw [map_sub,map_smul,sub_eq_zero]
      exact ha
    · apply (Quotient.mk_eq_zero U).mp
      change U.mkQ (Y v - b • v) = 0
      rw [map_sub,map_smul,sub_eq_zero]
      exact hb

end QuantumPowers
