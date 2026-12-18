module

public import QuantumPowers.Shadow

@[expose] public section
/-! Standard monomials for a finite algebra, using only linear dependence. -/
namespace QuantumPowers.Macaulay
open Multiset Submodule Module
noncomputable section
open scoped Classical

def key (s : Mon) : ℕ ×ₗ ℕ := toLex (s.card,idx s)
theorem key_lt {s t : Mon} : key s < key t ↔
    s.card < t.card ∨ (s.card=t.card ∧ idx s < idx t) :=
  Prod.Lex.toLex_lt_toLex

theorem key_inj : Function.Injective key := by
  intro s t h
  have e : (s.card,idx s) = (t.card,idx t) := congrArg ofLex h
  exact idx_unique (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem key_mul {s t : Mon} (h : key s < key t) (i : ℕ) :
    key (i ::ₘ s) < key (i ::ₘ t) := by
  rw [key_lt] at h ⊢
  rw [card_cons,card_cons]
  rcases h with h|⟨e,h⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega,(earlier_idx (by simp [e])).mp
      ((earlier_cons _).mpr ((earlier_idx e).mpr h))⟩

def upto (F : Finset Mon) (t : ℕ) := F.filter fun s => s.card ≤ t

theorem count_upto (F : Finset Mon) (t : ℕ) :
    (upto F t).card = ∑ i ∈ Finset.range (t+1), (layer F i).card := by
  induction t with
  | zero => simp [upto,layer]
  | succ t ih =>
    rw [Finset.sum_range_succ,← ih]
    have eq : upto F (t+1) = upto F t ∪ layer F (t+1) := by
      ext s
      by_cases hs : s ∈ F <;> simp [upto,layer,hs]
      omega
    rw [eq,Finset.card_union_of_disjoint]
    apply Finset.disjoint_left.mpr
    intro s hs ht
    have := (Finset.mem_filter.mp hs).2
    have := (Finset.mem_filter.mp ht).2
    omega

variable {K B : Type*} [Field K] [CommRing B] [Algebra K B]

def val (b : ℕ → B) (s : Mon) := (s.map b).prod

@[simp] theorem val_cons (b : ℕ → B) (s : Mon) (i : ℕ) :
    val b (i ::ₘ s) = b i * val b s := by simp [val]

def standard (K : Type*) [Field K] [Algebra K B] (b : ℕ → B) (s : Mon) :=
  val b s ∉ span K (val b '' {t | key t < key s})

theorem standard_down {b : ℕ → B} {i : ℕ} {s : Mon} (h : standard K b (i ::ₘ s)) :
    standard K b s := by
  intro bad
  apply h
  rw [val_cons]
  let U := span K (val b '' {t | key t < key (i ::ₘ s)})
  have le : span K (val b '' {t | key t < key s}) ≤ U.comap (LinearMap.mulLeft K (b i)) := by
    apply span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    exact subset_span ⟨_,key_mul ht i,val_cons ..⟩
  exact le bad

theorem standard_li (K : Type*) [Field K] [Algebra K B] (b : ℕ → B) :
    LinearIndependent K (fun s : {s // standard K b s} => val b s.val) := by
  apply linearIndependent_iff'.mpr
  intro S c h i hi
  by_contra ne
  let T := S.filter (fun i => c i ≠ 0)
  have eq : ∑ j ∈ T, c j • val b j.val = 0 := by
    refine Eq.trans (Finset.sum_subset (Finset.filter_subset _ _ : T ⊆ S) ?_) h
    intro j hj he
    have z : c j = 0 := by by_contra e; exact he (Finset.mem_filter.mpr ⟨hj,e⟩)
    rw [z,zero_smul]
  obtain ⟨j,hj,mx⟩ := Finset.exists_max_image T (fun a => key a.val)
    ⟨i,Finset.mem_filter.mpr ⟨hi,ne⟩⟩
  rw [← Finset.add_sum_erase _ _ hj] at eq
  apply j.property
  apply (smul_mem_iff _ (Finset.mem_filter.mp hj).2).mp
  rw [eq_neg_of_add_eq_zero_left eq]
  apply neg_mem
  apply sum_mem
  intro l hl
  obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hl
  have lt := lt_of_le_of_ne (mx l hm) (fun h => hn (Subtype.ext (key_inj h)))
  exact smul_mem _ _ (subset_span ⟨_,lt,rfl⟩)

theorem reduce_val (K : Type*) [Field K] [Algebra K B] (b : ℕ → B) (t : ℕ) (s : Mon)
    (h : s.card ≤ t) :
    val b s ∈ span K (val b '' {u | standard K b u ∧ u.card ≤ t}) := by
  induction s using (InvImage.wf key wellFounded_lt).induction with
  | h s ih =>
    by_cases hs : standard K b s
    · exact subset_span ⟨_,⟨hs,h⟩,rfl⟩
    unfold standard at hs
    refine (span_le.mpr ?_ : span K (val b '' {u | key u < key s}) ≤ _) (not_not.mp hs)
    rintro _ ⟨u,hu,rfl⟩
    have := key_lt.mp hu
    exact ih u hu (by omega)

theorem monomial_span (K : Type*) [Field K] [Algebra K B] (b : ℕ → B)
    (bs : List B) (hin : ∀ i, b i ∈ gens K (1::bs)) (hs : ∀ x ∈ bs, ∃ i, b i=x)
    (t : ℕ) :
    gens K (1::bs)^t = span K (val b '' {s | s.card ≤ t}) := by
  have one : (1:B) ∈ gens K (1::bs) := mem_gens (by simp)
  induction t with
  | zero =>
    rw [pow_zero,one_eq_span]
    have eq : {s : Mon | s.card ≤ 0} = {0} := by ext; simp
    rw [eq,Set.image_singleton]
    simp [val]
  | succ t ih =>
    rw [pow_succ',ih]
    apply le_antisymm
    · apply Submodule.mul_le.mpr
      intro z hz x hx
      let U := span K (val b '' {s | s.card ≤ t+1})
      have sub : span K (val b '' {s | s.card ≤ t}) ≤ U.comap (LinearMap.mulLeft K z) := by
        apply span_le.mpr
        rintro _ ⟨s,he,rfl⟩
        have le : gens K (1::bs) ≤ U.comap (LinearMap.mulRight K (val b s)) := by
          apply gens_le.mpr
          intro y hy
          rcases List.mem_cons.mp hy with rfl|hy
          · exact subset_span ⟨s,Nat.le_succ_of_le he,(one_mul _).symm⟩
          obtain ⟨i,rfl⟩ := hs y hy
          exact subset_span ⟨i ::ₘ s,by rw [Set.mem_ofPred,card_cons]; exact Nat.succ_le_succ he,
            val_cons ..⟩
        exact le hz
      exact sub hx
    · apply span_le.mpr
      rintro _ ⟨s,he,rfl⟩
      change s.card ≤ t+1 at he
      by_cases h : s.card ≤ t
      · rw [← one_mul (val b s)]
        exact mul_mem_mul one (subset_span ⟨_,h,rfl⟩)
      obtain ⟨i,u,rfl,hu,_⟩ := peel (by omega : s.card=t+1)
      rw [val_cons]
      exact mul_mem_mul (hin i) (subset_span ⟨_,hu.le,rfl⟩)

theorem staircase (K' : Type*) [Field K'] [Algebra K' B]
    [FiniteDimensional K' B] (bs : List B) :
    ∃ F : Finset Mon, Down F ∧ ∀ t, finrank K' ↥(gens K' (1::bs)^t) = (upto F t).card := by
  let b (i : ℕ) := if hi : i < bs.length then bs[i] else (0:B)
  have hin (i : ℕ) : b i ∈ gens K' (1::bs) := by
    unfold b
    split
    · exact mem_gens (List.mem_cons_of_mem _ (List.getElem_mem _))
    · exact zero_mem _
  have hs : ∀ x ∈ bs, ∃ i, b i=x := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
    exact ⟨i.val,by simp [b,i.isLt]⟩
  let S : Set Mon := {s | standard K' b s}
  have li := standard_li K' b
  have hf : S.Finite := Set.finite_coe_iff.mp li.finite
  let F := hf.toFinset
  have mem (s : Mon) : s ∈ F ↔ standard K' b s := hf.mem_toFinset
  refine ⟨F,fun i s h => (mem s).mpr (standard_down ((mem _).mp h)),?_⟩
  intro t
  let f : (upto F t) → S := fun s => ⟨s.val,(mem _).mp (Finset.mem_filter.mp s.property).1⟩
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun a : S => a.val) e)
  let v := fun s : (upto F t) => val b s.val
  have lin : LinearIndependent K' v := li.comp f inj
  have eq : gens K' (1::bs)^t = span K' (Set.range v) := by
    rw [monomial_span K' b bs hin hs]
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨s,he,rfl⟩
      refine span_mono ?_ (reduce_val K' b t s he)
      rintro _ ⟨u,⟨hu,ht⟩,rfl⟩
      exact ⟨⟨u,Finset.mem_filter.mpr ⟨(mem _).mpr hu,ht⟩⟩,rfl⟩
    · apply span_mono
      rintro _ ⟨s,rfl⟩
      exact ⟨_,(Finset.mem_filter.mp s.property).2,rfl⟩
  rw [eq,finrank_span_eq_card lin,Fintype.card_coe]

def OSequence (k : ℕ) (d : ℕ → ℕ) : Prop :=
  d 0 = 1 ∧ d 1 ≤ k ∧ (∃ N, ∀ i ≥ N, d i = 0) ∧
    ∀ i, 0 < i → d (i+1) ≤ grow i (d i)

def Numerical (k : ℕ) (c : ℕ → ℕ) : Prop :=
  ∃ d, OSequence k d ∧ ∀ t, c t = ∑ i ∈ Finset.range (t+1), d i

theorem necessary {k : ℕ} {c : ℕ → ℕ} (h : Filtered K k c) : Numerical k c := by
  obtain ⟨A,ra,al,nt,fd,bs,len,hc⟩ := h
  obtain ⟨F,down,eq⟩ := staircase K bs
  let d := fun i => (layer F i).card
  have formula (t : ℕ) : c t = ∑ i ∈ Finset.range (t+1), d i :=
    (hc t).trans ((eq t).trans (count_upto F t))
  have base : d 0 = 1 := by
    have h0 := (formula 0).symm.trans (hc 0)
    rw [pow_zero,one_eq_span,finrank_span_singleton one_ne_zero] at h0
    simpa using h0
  refine ⟨d,⟨base,?_,?_,fun _ hi => shadow_bound down hi⟩,formula⟩
  · have h1 := (formula 1).symm.trans (hc 1)
    rw [pow_one,Finset.sum_range_succ,Finset.sum_range_one,base] at h1
    have hle := gens_bound (K := K) (1::bs)
    rw [List.length_cons,len] at hle
    omega
  · refine ⟨F.sup Multiset.card + 1,?_⟩
    intro i hi
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro s hs
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hs
    have := Finset.le_sup (f := Multiset.card) hm
    omega

end
end QuantumPowers.Macaulay

