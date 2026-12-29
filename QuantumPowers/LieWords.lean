module
public import QuantumPowers.Fitting
public import QuantumPowers.Matrices
@[expose] public section
namespace QuantumPowers
open Module Submodule
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
variable {q : K} {x y : A} {r : ℕ}

def ClosedBrackets (L : Submodule K A) := ∀ u ∈ L, ∀ v ∈ L, u*v-v*u ∈ L

theorem normal_mul (e : x*y = q • (y*x)) (a b c d : ℕ) :
    y^b*x^a*(y^d*x^c) = q^(a*d) • (y^(b+d)*x^(a+c)) := by
  rw [pow_mul,pow_add,pow_add,mul_assoc,← mul_assoc (x^a),through (across e a),
    smul_mul_assoc,mul_smul_comm,mul_assoc,mul_assoc]

theorem ordered_span (e : x*y = q • (y*x)) :
    (Algebra.adjoin K ({x,y} : Set A)).toSubmodule =
      span K {z : A | ∃ a b : ℕ, z = y^b*x^a} := by
  let S : Set A := {z : A | ∃ a b : ℕ, z = y^b*x^a}
  have mon (a b : ℕ) : y^b*x^a ∈ span K S := subset_span ⟨a,b,rfl⟩
  apply le_antisymm
  · intro z hz
    change z ∈ Algebra.adjoin K ({x,y} : Set A) at hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases Set.mem_insert_iff.mp hz with rfl|hz
      · simpa using mon 1 0
      · rw [Set.mem_singleton_iff.mp hz]
        simpa using mon 0 1
    | algebraMap t => simpa [Algebra.algebraMap_eq_smul_one] using (span K S).smul_mem t (mon 0 0)
    | add _ _ _ _ i j => exact add_mem i j
    | mul u v hu hv i j =>
      clear hu hv
      induction i, j using Submodule.span_induction₂ with
      | mem_mem u v i j =>
        obtain ⟨a,b,rfl⟩ := i
        obtain ⟨c,d,rfl⟩ := j
        rw [normal_mul e]
        exact smul_mem _ _ (mon _ _)
      | zero_left | zero_right => simp
      | add_left _ _ _ _ _ _ h g => rw [add_mul]; exact add_mem h g
      | add_right _ _ _ _ _ _ h g => rw [mul_add]; exact add_mem h g
      | smul_left _ _ _ _ _ h => rw [smul_mul_assoc]; exact smul_mem _ _ h
      | smul_right _ _ _ _ _ h => rw [mul_smul_comm]; exact smul_mem _ _ h
  · apply span_le.mpr
    rintro _ ⟨a,b,rfl⟩
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)

noncomputable def noncentralSpan (K : Type*) [Field K] [Algebra K A] (x y : A) (r : ℕ) :=
  span K {z : A | ∃ a b : ℕ, (¬r ∣ a ∨ ¬r ∣ b) ∧ z = y^b*x^a}

noncomputable def commSpace (B : Submodule K A) :=
  span K {z | ∃ x ∈ B, ∃ y ∈ B, x*y-y*x=z}

theorem bracket_support (hq : IsPrimitiveRoot q r) (e : x*y = q • (y*x)) :
    commSpace (Algebra.adjoin K ({x,y} : Set A)).toSubmodule ≤ noncentralSpan K x y r := by
  rw [ordered_span e]
  apply span_le.mpr
  rintro _ ⟨u,hu,v,hv,rfl⟩
  induction hu, hv using Submodule.span_induction₂ with
  | mem_mem u v i j =>
    obtain ⟨a,b,rfl⟩ := i
    obtain ⟨c,d,rfl⟩ := j
    rw [normal_mul e,normal_mul e,add_comm c a,add_comm d b,← sub_smul]
    by_cases h : ¬r ∣ (a+c) ∨ ¬r ∣ (b+d)
    · exact smul_mem _ _ (subset_span ⟨_,_,h,rfl⟩)
    push Not at h
    have h₁ := (hq.pow_eq_one_iff_dvd _).mpr (dvd_mul_of_dvd_right h.2 a)
    have h₂ := (hq.pow_eq_one_iff_dvd _).mpr (dvd_mul_of_dvd_left h.1 b)
    rw [mul_add,pow_add] at h₁
    rw [add_mul,pow_add] at h₂
    have eq := mul_left_cancel₀ (left_ne_zero_of_mul (h₁.trans_ne one_ne_zero)) (h₁.trans h₂.symm)
    simp [eq]
  | zero_left | zero_right => simp
  | add_left _ _ _ _ _ _ h g => rw [add_mul,mul_add,add_sub_add_comm]; exact add_mem h g
  | add_right _ _ _ _ _ _ h g => rw [add_mul,mul_add,add_sub_add_comm]; exact add_mem h g
  | smul_left _ _ _ _ _ h => rw [smul_mul_assoc,mul_smul_comm,← smul_sub]; exact smul_mem _ _ h
  | smul_right _ _ _ _ _ h => rw [mul_smul_comm,smul_mul_assoc,← smul_sub]; exact smul_mem _ _ h

variable [FiniteDimensional K A]
theorem axis_back (L : Submodule K A) (f : A →ₗ[K] A) (hf : Function.Injective f)
    (z : A) (h : ∀ i : ℕ, (f^(i+1) : Module.End K A) z ∈ L) : z ∈ L := by
  let g (i : ℕ) := (f^i : Module.End K A) z
  let U := span K (Set.range g)
  have le : U.map f ≤ U ⊓ L := by
    rw [map_le_iff_le_comap]
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    have e : f (g i) = g (i+1) := by simp [g,pow_succ']
    change f (g i) ∈ U ⊓ L
    rw [e]
    exact ⟨subset_span ⟨_,rfl⟩,h i⟩
  have eq := eq_of_le_of_finrank_eq (le.trans inf_le_left) (map_rank f hf)
  have l := le.trans inf_le_right
  rw [eq] at l
  exact l (subset_span ⟨0,by simp [g]⟩)

theorem lie_minimal (hq : IsPrimitiveRoot q r) (hr : 2 ≤ r) (e : x*y = q • (y*x))
    (ux : IsUnit x) (uy : IsUnit y) (L : Submodule K A) (cl : ClosedBrackets L)
    (hx : x ∈ L) (hy : y ∈ L) : noncentralSpan K x y r ≤ L := by
  have right (a b : ℕ) (ha : ¬ r ∣ a) (h : y^b*x^a ∈ L) : y^(b+1)*x^a ∈ L := by
    have v := cl _ h _ hy
    rw [mul_assoc,across e,mul_smul_comm,← mul_assoc,← pow_succ,← mul_assoc,
      ← pow_succ',← one_smul K (y^(b+1)*x^a),smul_smul,mul_one,← sub_smul] at v
    exact (smul_mem_iff _ (sub_ne_zero.mpr (mt (hq.pow_eq_one_iff_dvd _).mp ha))).mp v
  have up (a b : ℕ) (hb : ¬ r ∣ b) (h : y^b*x^a ∈ L) : y^b*x^(a+1) ∈ L := by
    have v := cl _ hx _ h
    rw [← mul_assoc,through e,smul_mul_assoc,mul_assoc,← pow_succ',mul_assoc,
      ← pow_succ,← one_smul K (y^b*x^(a+1)),smul_smul,mul_one,← sub_smul] at v
    exact (smul_mem_iff _ (sub_ne_zero.mpr (mt (hq.pow_eq_one_iff_dvd _).mp hb))).mp v
  have one : ¬ r ∣ 1 := by simp; omega
  have row (a : ℕ) : y^1*x^a ∈ L := by
    induction a with
    | zero => simpa
    | succ a ih => exact up _ _ one ih
  have col (b : ℕ) : y^b*x^1 ∈ L := by
    induction b with
    | zero => simpa
    | succ b ih => exact right _ _ one ih
  apply span_le.mpr
  rintro _ ⟨a,b,ha|hb,rfl⟩
  · have all (i : ℕ) : y^(i+1)*x^a ∈ L := by
      induction i with
      | zero => exact row _
      | succ i ih => exact right _ _ ha ih
    cases b with
    | succ b => exact all b
    | zero =>
      rw [pow_zero,one_mul]
      apply axis_back L (LinearMap.mulLeft K y) (fun _ _ h => uy.mul_right_inj.mp h)
      intro i
      have iter (j : ℕ) : ((LinearMap.mulLeft K y)^j : Module.End K A) (x^a) = y^j*x^a := by
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ',mul_apply_eq_comp,ih,pow_succ']; simp [mul_assoc]
      rw [iter]; exact all i
  · have all (i : ℕ) : y^b*x^(i+1) ∈ L := by
      induction i with
      | zero => exact col _
      | succ i ih => exact up _ _ hb ih
    cases a with
    | succ a => exact all a
    | zero =>
      rw [pow_zero,mul_one]
      apply axis_back L (LinearMap.mulRight K x) (fun _ _ h => ux.mul_left_inj.mp h)
      intro i
      have iter (j : ℕ) : ((LinearMap.mulRight K x)^j : Module.End K A) (y^b) = y^b*x^j := by
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ',mul_apply_eq_comp,ih,pow_succ]; simp [mul_assoc]
      rw [iter]; exact all i

theorem generator_bracket (B : Subalgebra K A) (hx : x ∈ B) (hy : y ∈ B)
    (uy : IsUnit y) (e : x*y = q • (y*x)) (ne : q ≠ 1) : x ∈ commSpace B.toSubmodule := by
  let v : B := ⟨y,hy⟩
  have inj : Function.Injective (LinearMap.mulLeft K v) :=
    fun _ _ h => Subtype.ext (uy.mul_right_inj.mp (congrArg B.val h))
  obtain ⟨w,hw⟩ := LinearMap.surjective_of_injective inj 1
  have eq : y*w.val = 1 := congrArg B.val hw
  have rev : w.val*y = 1 := uy.mul_right_inj.mp (by rw [← mul_assoc,eq,one_mul,mul_one])
  apply (smul_mem_iff _ (sub_ne_zero.mpr ne)).mp
  apply subset_span
  refine ⟨_,B.mul_mem w.property hx,y,hy,?_⟩
  rw [mul_assoc,e,mul_smul_comm,← mul_assoc,rev,one_mul,← mul_assoc,eq,one_mul,sub_smul,one_smul]

theorem generated_lie (hq : IsPrimitiveRoot q r) (hr : 2 ≤ r) (e : x*y = q • (y*x))
    (ux : IsUnit x) (uy : IsUnit y) :
    let B := (Algebra.adjoin K ({x,y} : Set A)).toSubmodule
    commSpace B = noncentralSpan K x y r ∧
    IsLeast {L : Submodule K A | ClosedBrackets L ∧ x ∈ L ∧ y ∈ L} (commSpace B) := by
  let B := Algebra.adjoin K ({x,y} : Set A)
  have hx : x ∈ B := Algebra.subset_adjoin (by simp)
  have hy : y ∈ B := Algebra.subset_adjoin (by simp)
  have a := generator_bracket B hx hy uy e (hq.ne_one hr)
  have b := generator_bracket B hy hx ux (flip_rel (hq.ne_zero (by omega)) e)
    (inv_ne_one.mpr (hq.ne_one hr))
  have le : commSpace B.toSubmodule ≤ B.toSubmodule := by
    apply span_le.mpr
    rintro _ ⟨u,i,v,j,rfl⟩
    exact B.sub_mem (B.mul_mem i j) (B.mul_mem j i)
  have cl : ClosedBrackets (commSpace B.toSubmodule) :=
    fun u i v j => subset_span ⟨u,le i,v,le j,rfl⟩
  have eq := le_antisymm (bracket_support hq e) (lie_minimal hq hr e ux uy _ cl a b)
  exact ⟨eq,⟨cl,a,b⟩,fun L h => eq.le.trans (lie_minimal hq hr e ux uy L h.1 h.2.1 h.2.2)⟩

end QuantumPowers
