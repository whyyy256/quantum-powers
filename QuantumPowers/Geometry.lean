module
public import QuantumPowers.Stable
public import QuantumPowers.Heights
@[expose] public section
namespace QuantumPowers
open Module Submodule

theorem square_zero_geometry {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (X Y : Module.End K E) (nil : X^2 = 0) :
    IsUnit (X*Y-Y*X) ↔ X.ker = X.range ∧ IsCompl X.range (X.range.map Y) := by
  let W := X.range
  let C := X*Y-Y*X
  have le : W ≤ X.ker := LinearMap.range_le_ker_iff.mpr (by rw [pow_two] at nil; exact nil)
  have eq (x : E) : C x = X (Y x) - Y (X x) := rfl
  constructor
  · intro unit
    have top : W ⊔ W.map Y = ⊤ := by
      apply top_unique
      intro v _
      obtain ⟨w,rfl⟩ := ((Module.End.isUnit_iff C).mp unit).2 v
      rw [eq]
      exact sub_mem (mem_sup_left ⟨Y w,rfl⟩) (mem_sup_right ⟨X w,⟨w,rfl⟩,rfl⟩)
    have d := finrank_sup_add_finrank_inf_eq W (W.map Y)
    rw [top,finrank_top] at d
    have a := finrank_map_le Y W
    have b := finrank_mono le
    have t : finrank K W + finrank K X.ker = finrank K E := X.finrank_range_add_finrank_ker
    exact ⟨(eq_of_le_of_finrank_eq le (by omega)).symm,
      disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by change finrank K ↥(W ⊓ W.map Y) = 0; omega)),
      codisjoint_iff.mpr top⟩
  · rintro ⟨_,co⟩
    have sub : W ≤ C.range := by
      rintro _ ⟨v,rfl⟩
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp (show v ∈ W ⊔ W.map Y by rw [co.sup_eq_top]; trivial)
      obtain ⟨w,hw,rfl⟩ := hb
      exact ⟨w,by rw [eq,map_add,show X a = 0 from le ha,show X w = 0 from le hw,
        map_zero,sub_zero,zero_add]⟩
    have sur : C.range = ⊤ := by
      apply top_unique
      rw [← co.sup_eq_top]
      apply sup_le sub
      rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
      have h : C v ∈ C.range := ⟨_,rfl⟩
      rw [eq] at h
      exact (sub_mem_iff_right _ (sub (show X (Y v) ∈ W from ⟨_,rfl⟩))).mp h
    have i : Function.Injective C := by
      rw [← LinearMap.ker_eq_bot,← Submodule.finrank_eq_zero]
      have d := C.finrank_range_add_finrank_ker
      rw [sur,finrank_top] at d
      omega
    exact (Module.End.isUnit_iff C).mpr ⟨i,LinearMap.range_eq_top.mp sur⟩

theorem stable_ranks {n r : ℕ} {q : ℂ} (hq : IsPrimitiveRoot q r) (hr : 2 ≤ r)
    (hn : 0 < n) (d : ℕ) :
    (∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (X Y : Module.End ℂ V), finrank ℂ V = n ∧ X*Y=q • (Y*X) ∧
      finrank ℂ (LinearMap.range ((X*Y-Y*X)^n)) = d) ↔ d ≤ n ∧ r ∣ d := by
  constructor
  · rintro ⟨V,ag,m,f,X,Y,rfl,e,rfl⟩
    obtain ⟨_,_,_,_,_,_,_,pow,_⟩ := commutator_split (hq.ne_zero (by omega)) (hq.ne_one hr) e
    exact ⟨Submodule.finrank_le _,hq.dvd_of_pow_eq_one _ pow⟩
  rintro ⟨le,dv⟩
  by_cases z : d=0
  · subst d
    exact ⟨Fin n → ℂ,inferInstance,inferInstance,inferInstance,0,0,by simp,by simp,
      by simp [zero_pow hn.ne']⟩
  obtain ⟨X,Y,e,_⟩ := height_exists (n := d) (h := 1) hq (by omega) dv (by decide)
    (by rw [mul_one]; exact Nat.le_of_dvd (by omega) dv)
  let E := Fin d → ℂ
  let W := Fin (n-d) → ℂ
  let f : Matrix (Fin d) (Fin d) ℂ ≃ₐ[ℂ] Module.End ℂ E := Matrix.toLinAlgEquiv'
  let g := LinearMap.prodMapAlgHom ℂ E W
  let A := f X.val
  let B := f Y.val
  have rel : A*B=q • (B*A) := by unfold A B; rw [← map_mul,e,map_smul,map_mul]
  have u : IsUnit (A*B-B*A) := by
    rw [rel,show q • (B*A)-B*A=(q-1) • (B*A) by module,Algebra.smul_def]
    exact ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hq.ne_one hr))).map _).mul
      ((Y.isUnit.map f).mul (X.isUnit.map f))
  refine ⟨E × W,inferInstance,inferInstance,inferInstance,g (A,0),g (B,0),?_,?_,?_⟩
  · simp [E,W,finrank_prod,Nat.add_sub_of_le le]
  · rw [← map_mul,← map_mul,← map_smul]
    exact congrArg g (Prod.ext rel (by simp))
  · rw [← map_mul,← map_mul,← map_sub,← map_pow]
    change finrank ℂ (LinearMap.range (LinearMap.prodMap ((A*B-B*A)^n)
      ((0*0-0*0 : Module.End ℂ W)^n))) = d
    have sur := ((Module.End.isUnit_iff _).mp (u.pow n)).2
    rw [mul_zero,sub_zero,zero_pow hn.ne',LinearMap.range_prodMap,
      LinearMap.range_eq_top.mpr sur,LinearMap.range_zero]
    have he : (⊤ : Submodule ℂ E).prod (⊥ : Submodule ℂ W) =
        LinearMap.range (LinearMap.inl ℂ E W) := by
      ext ⟨x,y⟩
      simp [LinearMap.range_inl]
    rw [he,LinearMap.finrank_range_of_inj LinearMap.inl_injective]
    simp [E]

end QuantumPowers
