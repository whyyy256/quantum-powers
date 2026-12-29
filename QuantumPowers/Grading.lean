module
public import QuantumPowers.LieWords
public import QuantumPowers.Bands
@[expose] public section
namespace QuantumPowers
open Module Submodule
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
variable {q : K} {x y : A} {r : ℕ}
noncomputable section

def grid (x y : A) (r : ℕ) (R : Submodule K A) (p : ℕ → ℕ → Prop) :=
  ⨆ i : Fin r, ⨆ j : Fin r, ⨆ (_ : p i.val j.val), (K ∙ y)^j.val * ((K ∙ x)^i.val * R)

theorem grid_le {R U : Submodule K A} {p : ℕ → ℕ → Prop} :
    grid x y r R p ≤ U ↔ ∀ i : Fin r, ∀ j : Fin r, p i.val j.val →
      ∀ z ∈ R, y^j.val*(x^i.val*z) ∈ U := by
  simp only [grid,iSup_le_iff,line_mul_le]
  constructor
  · intro h i j hp z hz
    exact h i j hp _ ((line_mul_le x i.val).mp le_rfl z hz)
  · intro h i j hp z hz
    have l : (K ∙ x)^i.val * R ≤ U.comap (LinearMap.mulLeft K (y^j.val)) :=
      (line_mul_le _ _).mpr (h i j hp)
    exact l hz

theorem grid_spans (hq : IsPrimitiveRoot q r) (hr : 0 < r) (e : x*y=q • (y*x))
    (p : ℕ → ℕ → Prop) (modp : ∀ a b, p a b ↔ p (a%r) (b%r)) :
    grid x y r (Algebra.adjoin K ({x^r,y^r} : Set A)).toSubmodule p =
      span K {z : A | ∃ a b : ℕ, p a b ∧ z = y^b*x^a} := by
  let R := Algebra.adjoin K ({x^r,y^r} : Set A)
  have h (i j a b : ℕ) : y^j*(x^i*((y^r)^b*(x^r)^a)) = y^(j+r*b)*x^(i+r*a) := by
    have t := through e r
    rw [hq.pow_eq_one,one_smul] at t
    have w := ((show Commute x (y^r) from t).pow_left i).pow_right b
    rw [← mul_assoc (x^i),w.eq,mul_assoc ((y^r)^b),← mul_assoc,pow_add,pow_add,pow_mul,pow_mul]
  apply le_antisymm
  · apply grid_le.mpr
    intro i j hp z hz
    have rel : x^r*y^r = (1:K) • (y^r*x^r) := by
      rw [through (across e r),hq.pow_eq_one,one_pow]
    rw [ordered_span rel] at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a,b,rfl⟩ := hz
      rw [h]
      refine subset_span ⟨_,_,(modp _ _).mpr ?_,rfl⟩
      simpa [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt]
    | zero => simp
    | add _ _ _ _ a b => rw [mul_add,mul_add]; exact add_mem a b
    | smul _ _ _ a => rw [mul_smul_comm,mul_smul_comm]; exact smul_mem _ _ a
  · apply span_le.mpr
    rintro _ ⟨a,b,hp,rfl⟩
    have v : (y^r)^(b/r)*(x^r)^(a/r) ∈ R :=
      R.mul_mem (R.pow_mem (Algebra.subset_adjoin (by simp)) _)
        (R.pow_mem (Algebra.subset_adjoin (by simp)) _)
    have g := (grid_le (K := K) (x := x) (y := y) (R := R.toSubmodule) (p := p) (r := r)).mp
      le_rfl ⟨a%r,Nat.mod_lt _ hr⟩ ⟨b%r,Nat.mod_lt _ hr⟩ ((modp a b).mp hp) _ v
    simp only [h,Nat.mod_add_div] at g
    exact g

variable [FiniteDimensional K A]
theorem weighted_rank (hq : IsPrimitiveRoot q r) (uy : IsUnit y) (f : Fin r → Submodule K A)
    (h : ∀ i, weight y (q^i.val) (f i)) :
    finrank K ↥(⨆ i, f i) = ∑ i, finrank K (f i) := by
  apply rank_sum
  obtain ⟨u,rfl⟩ := uy
  let L : Module.End K A := (LinearMap.mulLeft K (u⁻¹).val).comp (LinearMap.mulRight K u.val)
  have inj : Function.Injective (fun i : Fin r => q^i.val) :=
    fun i j he => Fin.ext (hq.pow_inj i.isLt j.isLt he)
  apply (L.eigenspaces_iSupIndep.comp inj).mono
  intro i z hz
  apply Module.End.mem_eigenspace_iff.mpr
  change (u⁻¹).val*(z*u.val) = q^i.val • z
  rw [h i z hz,mul_smul_comm,← mul_assoc,Units.inv_mul,one_mul]

open scoped Classical in
theorem grid_rank (hq : IsPrimitiveRoot q r) (hr : 0 < r) (e : x*y=q • (y*x))
    (ux : IsUnit x) (uy : IsUnit y) {R : Submodule K A}
    (cx : weight x (1:K) R) (cy : weight y (1:K) R) (p : ℕ → ℕ → Prop) :
    finrank K (grid x y r R p) =
      ∑ i : Fin r, ∑ j : Fin r, if p i.val j.val then finrank K R else 0 := by
  let f (i j : Fin r) := ⨆ (_ : p i.val j.val), (K ∙ y)^j.val * ((K ∙ x)^i.val * R)
  have cell (i j : Fin r) (U : Submodule K A) :
      f i j ≤ U ↔ (p i.val j.val → ∀ z ∈ R, y^j.val*(x^i.val*z) ∈ U) := by
    simp only [f,iSup_le_iff,line_mul_le]
    constructor
    · exact fun h hp z hz => h hp _ ((line_mul_le _ _).mp le_rfl z hz)
    · exact fun h hp _ hz => (show (K ∙ x)^i.val * R ≤ U.comap (LinearMap.mulLeft K (y^j.val))
        from (line_mul_le _ _).mpr (h hp)) hz
  have row (i : Fin r) : weight y (q^i.val) (⨆ j, f i j) := by
    let L := LinearMap.mulRight K y - q^i.val • LinearMap.mulLeft K y
    suffices t : (⨆ j, f i j) ≤ LinearMap.ker L from fun z hz => sub_eq_zero.mp (t hz)
    apply iSup_le
    intro j
    apply (cell ..).mpr
    intro hp z hz
    have comm := cy z hz
    rw [one_smul] at comm
    apply LinearMap.mem_ker.mpr
    change y^j.val*(x^i.val*z)*y - q^i.val • (y*(y^j.val*(x^i.val*z))) = 0
    rw [mul_assoc,mul_assoc,comm,← mul_assoc (x^i.val),across e,smul_mul_assoc,
      mul_smul_comm,← mul_assoc y,← pow_succ',← mul_assoc,← mul_assoc,← pow_succ,
      mul_assoc,sub_self]
  unfold grid
  rw [weighted_rank hq uy _ row]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weighted_rank hq.inv ux (f i)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : p i.val j.val
    · have he : f i j = (K ∙ y)^j.val * ((K ∙ x)^i.val * R) :=
        le_antisymm (iSup_le fun _ => le_rfl) (le_iSup (fun _ : p i.val j.val =>
          (K ∙ y)^j.val * ((K ∙ x)^i.val * R)) h)
      rw [he,line_rank uy,line_rank ux,ite_eq_left h]
    · simp [f,h]
  · intro j
    let L := LinearMap.mulRight K x - q⁻¹^j.val • LinearMap.mulLeft K x
    suffices t : f i j ≤ LinearMap.ker L from fun z hz => sub_eq_zero.mp (t hz)
    apply (cell ..).mpr
    intro hp z hz
    have comm := cx z hz
    rw [one_smul] at comm
    apply LinearMap.mem_ker.mpr
    change y^j.val*(x^i.val*z)*x - q⁻¹^j.val • (x*(y^j.val*(x^i.val*z))) = 0
    rw [mul_assoc,mul_assoc,comm,← mul_assoc (x^i.val),← pow_succ,pow_succ',mul_assoc x,
      ← mul_assoc,across (flip_rel (hq.ne_zero hr.ne') e),smul_mul_assoc,mul_assoc,sub_self]


theorem torus_ranks (hq : IsPrimitiveRoot q r) (hr : 0 < r) (e : x*y=q • (y*x))
    (ux : IsUnit x) (uy : IsUnit y) :
    let B := Algebra.adjoin K ({x,y} : Set A)
    let R := Algebra.adjoin K ({x^r,y^r} : Set A)
    R = B ⊓ Subalgebra.centralizer K {x,y} ∧
    finrank K B = r^2 * finrank K R ∧
    finrank K (commSpace B.toSubmodule) = (r^2-1) * finrank K R := by
  classical
  let B := Algebra.adjoin K ({x,y} : Set A)
  let R := Algebra.adjoin K ({x^r,y^r} : Set A)
  let Z := B ⊓ Subalgebra.centralizer K {x,y}
  have hx : x ∈ B := Algebra.subset_adjoin (by simp)
  have hy : y ∈ B := Algebra.subset_adjoin (by simp)
  have le : R ≤ Z := by
    have a := across e r
    have b := through e r
    rw [hq.pow_eq_one,one_smul] at a b
    apply Algebra.adjoin_le
    rintro u hu
    rcases (show u = x^r ∨ u = y^r by simpa using hu) with rfl|rfl
    · exact ⟨B.pow_mem hx _,(Subalgebra.mem_centralizer_iff K).mpr (by simp [a,← pow_succ,← pow_succ'])⟩
    · exact ⟨B.pow_mem hy _,(Subalgebra.mem_centralizer_iff K).mpr (by simp [b,← pow_succ,← pow_succ'])⟩
  have cx : weight x (1:K) Z.toSubmodule := fun z hz => by
    rw [one_smul]; exact ((Subalgebra.mem_centralizer_iff K).mp hz.2 x (by simp)).symm
  have cy : weight y (1:K) Z.toSubmodule := fun z hz => by
    rw [one_smul]; exact ((Subalgebra.mem_centralizer_iff K).mp hz.2 y (by simp)).symm
  have rx : weight x (1:K) R.toSubmodule := fun z hz => cx z (le hz)
  have ry : weight y (1:K) R.toSubmodule := fun z hz => cy z (le hz)
  let all := fun _ _ : ℕ => True
  have rank (U : Submodule K A) (i : weight x (1:K) U) (j : weight y (1:K) U) :
      finrank K (grid x y r U all) = r^2 * finrank K U := by
    rw [grid_rank hq hr e ux uy i j]
    simp [all,pow_two,mul_assoc]
  have eq : grid x y r R.toSubmodule all = B.toSubmodule := by
    rw [grid_spans hq hr e all (by simp [all]),ordered_span e]
    simp [all]
  have d : finrank K B = r^2 * finrank K R := by
    have t := rank _ rx ry
    rw [eq] at t
    exact t
  have sub : grid x y r Z.toSubmodule all ≤ B.toSubmodule :=
    grid_le.mpr fun i j _ z hz => B.mul_mem (B.pow_mem hy _) (B.mul_mem (B.pow_mem hx _) hz.1)
  have less := finrank_mono sub
  rw [rank _ cx cy] at less
  change r^2 * finrank K Z ≤ finrank K B at less
  rw [d] at less
  have back : finrank K Z ≤ finrank K R := Nat.le_of_mul_le_mul_left less (by positivity)
  have zz : R.toSubmodule = Z.toSubmodule :=
    eq_of_le_of_finrank_eq (show R.toSubmodule ≤ Z.toSubmodule from le)
      (le_antisymm (finrank_mono (show R.toSubmodule ≤ Z.toSubmodule from le)) back)
  refine ⟨Subalgebra.ext fun z => show z ∈ R.toSubmodule ↔ z ∈ Z.toSubmodule by rw [zz],d,?_⟩
  by_cases one : r = 1
  · subst r
    rw [one_pow,tsub_self,zero_mul]
    apply finrank_eq_zero.mpr
    apply le_bot_iff.mp
    apply le_trans (bracket_support hq e)
    simp [noncentralSpan]
  let p := fun i j : ℕ => ¬r ∣ i ∨ ¬r ∣ j
  have modp (a b : ℕ) : p a b ↔ p (a%r) (b%r) := by simp [p,Nat.dvd_iff_mod_eq_zero]
  have g : grid x y r R.toSubmodule p = commSpace B.toSubmodule := by
    rw [grid_spans hq hr e p modp]
    exact (generated_lie hq (by omega) e ux uy).1.symm
  change finrank K (commSpace B.toSubmodule) = (r^2-1)*finrank K R.toSubmodule
  rw [← g,grid_rank hq hr e ux uy rx ry]
  let : NeZero r := ⟨hr.ne'⟩
  have cnt (i j : Fin r) :
      (if p i.val j.val then finrank K R.toSubmodule else 0) +
      (if i = 0 then if j = 0 then finrank K R.toSubmodule else 0 else 0) =
      finrank K R.toSubmodule := by
    simp only [p,Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt,
      ← Fin.val_inj,Fin.val_zero]
    split_ifs <;> simp_all only [or_false,false_or,not_true_eq_false,not_false_eq_true,
      add_zero,zero_add]; tauto
  have total := congrArg (fun f : Fin r → Fin r → ℕ => ∑ i, ∑ j, f i j)
    (funext (fun i => funext (cnt i)))
  simp only [Finset.sum_add_distrib] at total
  have extra : (∑ i : Fin r, ∑ j : Fin r, if i = 0 then if j = 0 then finrank K R.toSubmodule else 0 else 0)
      = finrank K R.toSubmodule := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  rw [extra] at total
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,← mul_assoc,← sq] at total
  rw [Nat.sub_mul,one_mul,← total,Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl

end
end QuantumPowers
