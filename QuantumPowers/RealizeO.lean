module

public import QuantumPowers.Staircase

@[expose] public section
/-! The colex initial multicomplex and its commuting truncated translations. -/
namespace QuantumPowers.Macaulay
open Multiset Submodule Module
noncomputable section
open scoped Classical

variable {k : ℕ} {d : ℕ → ℕ}

theorem capacity (h : OSequence k d) (i : ℕ) : d i ≤ bin i k := by
  induction i with
  | zero => simp [h.1]
  | succ i ih =>
    cases i with
    | zero => simpa using h.2.1
    | succ i =>
      have le := (grow_strict i).monotone ih
      rw [at_bin] at le
      exact (h.2.2.2 _ (Nat.succ_pos _)).trans le

theorem colex_model (h : OSequence k d) :
    ∃ F : Finset Mon, (0:Mon) ∈ F ∧ Down F ∧ (∀ s ∈ F, Below s k) ∧
      ∀ i, (layer F i).card = d i := by
  let S : Set Mon := {s | idx s < d s.card}
  obtain ⟨N,hN⟩ := h.2.2.1
  have finite : S.Finite := by
    apply Set.Finite.of_injOn (f := fun s => (s.card,idx s))
      (t := Set.Iio N ×ˢ Set.Iio ((Finset.range N).sup d)) _ _ ((Set.finite_Iio _).prod
        (Set.finite_Iio _))
    · intro s hs
      change idx s < d s.card at hs
      have lt : s.card < N := by
        by_contra! ge
        rw [hN _ ge] at hs
        omega
      exact ⟨lt,hs.trans_le (Finset.le_sup (f := d) (Finset.mem_range.mpr lt))⟩
    · intro s _ t _ he
      exact idx_unique (congrArg Prod.fst he) (congrArg Prod.snd he)
  let F := finite.toFinset
  have mem (s : Mon) : s ∈ F ↔ idx s < d s.card := finite.mem_toFinset
  have empty : (0:Mon) ∈ F := (mem _).mpr (by rw [card_zero,h.1]; exact Nat.zero_lt_one)
  refine ⟨F,empty,?_,fun s hs => idx_lt.mp (((mem _).mp hs).trans_le (capacity h _)),?_⟩
  · intro i s hs
    by_cases hz : s = 0
    · rwa [hz]
    have pos := card_pos.mpr hz
    rw [mem,card_cons] at hs
    have low : idx (0 ::ₘ s) ≤ idx (i ::ₘ s) := by
      rcases Nat.eq_zero_or_pos i with rfl|hi
      · rfl
      · exact (lower_idx hi s).le
    rw [idx_zero_cons] at low
    have lt := (low.trans_lt hs).trans_le (h.2.2.2 _ pos)
    apply (mem _).mpr
    cases he : s.card with
    | zero => omega
    | succ l =>
      rw [he] at lt
      exact (grow_strict l).lt_iff_lt.mp lt
  · intro i
    rw [← Finset.card_range (d i)]
    apply Finset.card_bij (fun s _ => idx s)
    · intro s hs
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_range.mpr (he ▸ (mem _).mp hm)
    · intro s hs t ht he
      exact idx_unique ((Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp ht).2.symm) he
    · intro n hn
      have lt := Finset.mem_range.mp hn
      obtain ⟨s,e,he⟩ := idx_exists (lt.trans_le (capacity h _))
      exact ⟨s,Finset.mem_filter.mpr ⟨(mem s).mpr (by rwa [e,he]),e⟩,he⟩

variable {F : Finset Mon} {s t : Mon}

theorem submonomial (h : Down F) (hs : s+t ∈ F) : t ∈ F := by
  induction s using Multiset.induction_on with
  | empty => simpa using hs
  | cons i s ih =>
    rw [cons_add] at hs
    exact ih (h i _ hs)

variable (K : Type*) [Field K]

def shift (F : Finset Mon) (s : Mon) : Module.End K (F → K) where
  toFun f i := if h : i.val+s ∈ F then f ⟨i.val+s,h⟩ else 0
  map_add' f g := by funext i; by_cases h : i.val+s ∈ F <;> simp [h]
  map_smul' c f := by funext i; by_cases h : i.val+s ∈ F <;> simp [h]

theorem shift_mul (h : Down F) (s t : Mon) :
    shift K F s * shift K F t = shift K F (s+t) := by
  apply LinearMap.ext
  intro f
  funext i
  by_cases hm : i.val+s ∈ F
  · simp [shift,hm,← add_assoc]
  · have hn : i.val+(s+t) ∉ F := by
      rw [← add_assoc,add_comm _ t]
      exact fun e => hm (submonomial h e)
    simp [shift,hm,hn]

theorem shift_zero (F : Finset Mon) : shift K F 0 = 1 := by
  apply LinearMap.ext
  intro f
  funext i
  simp [shift]

theorem shift_vanish (h : Down F) (hs : s ∉ F) : shift K F s = 0 := by
  apply LinearMap.ext
  intro f
  funext i
  have hn : i.val+s ∉ F := fun e => hs (submonomial h e)
  simp [shift,hn]

theorem shift_independent (empty : (0:Mon) ∈ F) (t : ℕ) :
    LinearIndependent K (fun s : upto F t => shift K F s.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let w : F := ⟨i.val,(Finset.mem_filter.mp i.property).1⟩
  let proj : Module.End K (F → K) →ₗ[K] K :=
    (LinearMap.proj (⟨0,empty⟩ : F)).comp (LinearMap.applyₗ (R := K) (Pi.single w (1:K)))
  have e (s : upto F t) : proj (shift K F s.val) = if s = i then 1 else 0 := by
    change shift K F s.val (Pi.single w 1) ⟨0,empty⟩ = _
    have hs : s.val ∈ F := (Finset.mem_filter.mp s.property).1
    change (if h : 0 + s.val ∈ F then (Pi.single w (1 : K) : F → K) ⟨0 + s.val,h⟩ else (0 : K)) = _
    simp only [zero_add,dite_eq_left hs,Pi.single_apply,Subtype.ext_iff,w]
  have hh := congrArg proj hc
  simp only [map_sum,map_smul,_root_.map_zero,e] at hh
  simpa using hh

universe u

open scoped IsMulCommutative in
theorem sufficient (K : Type u) [Field K] {c : ℕ → ℕ} (h : Numerical k c) :
    Filtered.{u} K k c := by
  obtain ⟨d,hd,hc⟩ := h
  obtain ⟨F,empty,down,below,size⟩ := colex_model hd
  let : Nonempty (↥F) := ⟨⟨0,empty⟩⟩
  let S := Set.range (shift K F)
  have comm : S.Pairwise Commute := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
    change shift K F s * shift K F t = shift K F t * shift K F s
    rw [shift_mul K down,shift_mul K down,add_comm]
  let B := Algebra.adjoin K S
  let : IsMulCommutative B := Algebra.isMulCommutative_adjoin K comm
  let v : Mon → B := fun s => ⟨shift K F s,Algebra.subset_adjoin (s := S) ⟨s,rfl⟩⟩
  let b (i : ℕ) := v {i}
  let bs := (List.range k).map b
  have ev (s : Mon) : val b s = v s := by
    induction s using Multiset.induction_on with
    | empty =>
      simp only [val, Multiset.map_zero, prod_zero]
      apply Subtype.ext
      exact (shift_zero K F).symm
    | cons i s ih =>
      rw [val_cons,ih]
      apply Subtype.ext
      change shift K F {i} * shift K F s = shift K F (i ::ₘ s)
      rw [shift_mul K down,singleton_add]
  have outside (s : Mon) (hs : s ∉ F) : v s = 0 := Subtype.ext (shift_vanish K down hs)
  have hin (i : ℕ) : b i ∈ gens K (1::bs) := by
    by_cases hi : i < k
    · exact mem_gens (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
    · have hi' : ({i}:Mon) ∉ F := fun hh => hi (below _ hh i (by simp))
      rw [show b i = 0 from outside _ hi']
      exact zero_mem _
  have hs : ∀ x ∈ bs, ∃ i, b i = x := by
    intro x hx
    obtain ⟨i,_,he⟩ := List.mem_map.mp hx
    exact ⟨i,he⟩
  refine ⟨B,inferInstance,inferInstance,inferInstance,inferInstance,bs,by simp [bs],?_⟩
  intro t
  let g := fun s : upto F t => v s.val
  have li : LinearIndependent K g :=
    LinearIndependent.of_comp B.val.toLinearMap (shift_independent K empty t)
  have sp : gens K (1::bs)^t = span K (Set.range g) := by
    rw [monomial_span K b bs hin hs]
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨s,he,rfl⟩
      rw [ev]
      by_cases hh : s ∈ F
      · exact subset_span ⟨⟨s, Finset.mem_filter.mpr ⟨hh,he⟩⟩, rfl⟩
      · rw [outside s hh]
        exact zero_mem _
    · apply span_mono
      rintro _ ⟨s,rfl⟩
      exact ⟨s.val,(Finset.mem_filter.mp s.property).2,ev _⟩
  rw [sp, finrank_span_eq_card li,Fintype.card_coe,count_upto,hc]
  exact Finset.sum_congr rfl (fun i _ => (size i).symm)

theorem filtered_iff (K : Type u) [Field K] (k : ℕ) (c : ℕ → ℕ) :
    Filtered.{u} K k c ↔ Numerical k c := ⟨necessary, sufficient K⟩

end
end QuantumPowers.Macaulay

