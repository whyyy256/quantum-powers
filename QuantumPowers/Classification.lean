module

public import QuantumPowers.Lift

@[expose] public section

/-! Filtered version of the classification in Proposition D. -/
namespace QuantumPowers
open Module Submodule
universe u
variable {K : Type*} [Field K] {B : Type u} [CommRing B] [Algebra K B]
variable {q : K} {r : ℕ}

theorem gens_le {U : Submodule K B} {bs : List B} :
    gens K bs ≤ U ↔ ∀ x ∈ bs, x ∈ U := by
  induction bs with
  | nil => simp [gens]
  | cons b bs ih => simp only [gens,sup_le_iff,span_singleton_le_iff_mem,ih,List.forall_mem_cons]

theorem shift_unit [CharZero K] [FiniteDimensional K B] (b : B) :
    ∃ c : K, IsUnit (b-c • (1:B)) := by
  by_contra! h
  let L : Module.End K B := LinearMap.mulLeft K b
  have aux (c : K) : ∃ v, L.HasEigenvector c v := by
    by_contra! bad
    have inj : Function.Injective (LinearMap.mulLeft K (b-c • (1:B))) := by
      rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
      intro x hx
      by_contra ne
      apply bad x
      rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff]
      rw [LinearMap.mulLeft_apply,sub_mul,smul_mul_assoc,one_mul] at hx
      exact ⟨sub_eq_zero.mp hx,ne⟩
    obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective inj 1
    exact h c (IsUnit.of_mul_eq_one v hv)
  choose v hv using aux
  have li := L.eigenvectors_linearIndependent' id Function.injective_id v hv
  let : Infinite K := Infinite.of_injective (fun n : ℕ => (n:K)) Nat.cast_injective
  exact Finite.false li.finite

theorem make_units [CharZero K] [FiniteDimensional K B] (bs : List B) :
    ∃ us : List B, us.length = bs.length ∧ (∀ u ∈ us, IsUnit u) ∧
      gens K (1::us) = gens K (1::bs) := by
  choose c hc using (shift_unit (K := K) (B := B))
  let f := fun b => b - c b • (1:B)
  refine ⟨bs.map f,List.length_map _,?_,?_⟩
  · intro u hu
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hu
    exact hc b
  · apply le_antisymm
    · apply gens_le.mpr
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact mem_gens (by simp)
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hu
      exact sub_mem (mem_gens (by simp [hb])) (smul_mem _ _ (mem_gens (by simp)))
    · apply gens_le.mpr
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact mem_gens (by simp)
      have hm : f b ∈ gens K (1::bs.map f) := mem_gens (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨b,hb,rfl⟩))
      simpa [f] using add_mem hm (smul_mem _ (c b) (mem_gens (by simp : (1:B) ∈ 1::bs.map f)))

theorem line_list (b : B) (bs : List B) :
    (K ∙ b)*gens K bs = gens K (bs.map (b*·)) := by
  induction bs with
  | nil => simp [gens]
  | cons a bs ih =>
    rw [List.map_cons,gens,gens,Submodule.mul_sup,ih,span_mul_span,Set.singleton_mul_singleton]

theorem normalize_list (b : Bˣ) (bs : List B) (t : ℕ) :
    finrank K ↥(gens K (b.val :: bs) ^ t) =
      finrank K ↥(gens K (1 :: bs.map ((b⁻¹).val*·)) ^ t) := by
  have eq : (K ∙ (b⁻¹).val) * gens K (b.val::bs) = gens K (1::bs.map ((b⁻¹).val*·)) := by
    rw [line_list,List.map_cons,Units.inv_mul]
  rw [← eq,mul_pow,line_rank b⁻¹.isUnit]

def Filtered (K : Type*) [Field K] (k : ℕ) (c : ℕ → ℕ) : Prop :=
  ∃ (B : Type u) (_ : CommRing B) (_ : Algebra K B) (_ : Nontrivial B)
    (_ : FiniteDimensional K B) (bs : List B),
    bs.length = k ∧ ∀ t, c t = finrank K ↥(gens K (1::bs)^t)

def Realized (q : K) (r k : ℕ) (c : ℕ → ℕ) : Prop :=
  ∃ (A : Type u) (_ : Ring A) (_ : Algebra K A) (_ : Nontrivial A)
    (_ : FiniteDimensional K A) (xs : List A),
    xs.length = k+1 ∧ family q xs ∧ (∀ x ∈ xs, IsUnit x) ∧ ∀ t, c t = centerDims K xs r t

theorem from_filtered [CharZero K] (hq : IsPrimitiveRoot q r) (hr : 0 < r)
    {k : ℕ} {c : ℕ → ℕ} (h : Filtered.{u} K k c) :
    Realized.{u} q r k c := by
  obtain ⟨D,cr,al,nt,fd,ds,len,hc⟩ := h
  let : NeZero r := ⟨hr.ne'⟩
  obtain ⟨us,lu,units,eq⟩ := make_units (K := K) ds
  have hu : ∀ u ∈ (1::us), IsUnit u := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact isUnit_one
    · exact units _ hx
  obtain ⟨xs,lx,hx,ux,rank⟩ := Lift.realize hq _ hu
  refine ⟨_,inferInstance,inferInstance,inferInstance,inferInstance,xs,
    by rw [lx,List.length_cons,lu,len],hx,ux,?_⟩
  intro t
  rw [rank,eq,hc]

open scoped IsMulCommutative in
theorem to_filtered (hq : IsPrimitiveRoot q r) {k : ℕ} {c : ℕ → ℕ}
    (h : Realized.{u} q r k c) : Filtered.{u} K k c := by
  obtain ⟨A,ra,al,nt,fd,xs,len,hx,ux,hc⟩ := h
  let zs := xs.map (·^r)
  let S : Set A := {z | z ∈ zs}
  have comm : S.Pairwise Commute := by
    intro a ha b hb _
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    have eq := central hq hx hy b (mem_gens (K := K) (xs := zs) hb)
    rw [one_smul] at eq
    exact (show Commute y b from eq.symm).pow_left r
  let D := Algebra.adjoin K S
  let : IsMulCommutative D := Algebra.isMulCommutative_adjoin K comm
  let f : {z // z ∈ zs} → D := fun z => ⟨z.val,Algebra.subset_adjoin (s := S) z.property⟩
  let ds := zs.attach.map f
  have eq : ds.map D.val = zs := by
    change (zs.attach.map f).map D.val = zs
    rw [List.map_map]
    change zs.attach.map (fun z => id z.val) = zs
    rw [List.attach_map_val,List.map_id]
  have l : ds.length = k+1 := by simp [ds,zs,len]
  have rank (t : ℕ) : c t = finrank K ↥(gens K ds ^ t) := by
    rw [hc,centerDims]
    change finrank K ↥(gens K zs ^ t) = _
    rw [← eq,Lift.map_gens,← Submodule.map_pow,map_rank _ (fun _ _ h => Subtype.ext h)]
  have unit (u : D) (hu : u ∈ ds) : IsUnit u := by
    have mem : D.val u ∈ zs := eq ▸ List.mem_map.mpr ⟨u,hu,rfl⟩
    obtain ⟨x,hx',hxv⟩ := List.mem_map.mp mem
    have un : IsUnit u.val := by
      change IsUnit (D.val u)
      rw [← hxv]
      exact (ux x hx').pow r
    have inj : Function.Injective (LinearMap.mulLeft K u) := by
      intro a b he
      exact Subtype.ext (un.mul_right_inj.mp (congrArg D.val he))
    obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective inj 1
    exact IsUnit.of_mul_eq_one v hv
  obtain ⟨b,bs,he⟩ : ∃ b bs, ds = b::bs := by
    cases he : ds with
    | nil => simp [he] at l
    | cons b bs => exact ⟨b,bs,rfl⟩
  obtain ⟨u,hu⟩ := unit b (by simp [he])
  rw [he,← hu] at rank l
  refine ⟨D,inferInstance,inferInstance,inferInstance,inferInstance,bs.map ((u⁻¹).val*·),
    by simpa using l,fun t => (rank t).trans (normalize_list u bs t)⟩

theorem classification [CharZero K] (hq : IsPrimitiveRoot q r) (hr : 0 < r)
    (k : ℕ) (c : ℕ → ℕ) : Realized.{u} q r k c ↔ Filtered.{u} K k c :=
  ⟨to_filtered hq,from_filtered hq hr⟩

end QuantumPowers

