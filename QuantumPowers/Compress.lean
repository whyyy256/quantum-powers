module

public import QuantumPowers.Colex

@[expose] public section
/-! Two-variable compression of finite multicomplexes. -/
namespace QuantumPowers.Macaulay
open Multiset
noncomputable section
open scoped Classical

def layer (F : Finset Mon) (d : ℕ) := F.filter (fun s => s.card = d)
def Down (F : Finset Mon) := ∀ i s, i ::ₘ s ∈ F → s ∈ F
def Shifted (F : Finset Mon) := ∀ i j, i < j → ∀ s, j ::ₘ s ∈ F → i ::ₘ s ∈ F

structure Same (i j : ℕ) (s t : Mon) : Prop where
  size : s.card = t.card
  pair : count i s + count j s = count i t + count j t
  other : ∀ a, a ≠ i → a ≠ j → count a s = count a t

variable {i j a : ℕ} {s t u : Mon} {F : Finset Mon}

theorem Same.refl (s : Mon) : Same i j s s := ⟨rfl,rfl,fun _ _ _ => rfl⟩
theorem Same.symm (e : Same i j s t) : Same i j t s :=
  ⟨e.size.symm,e.pair.symm,fun a h g => (e.other a h g).symm⟩
theorem Same.trans (e : Same i j s t) (f : Same i j t u) : Same i j s u :=
  ⟨e.size.trans f.size,e.pair.trans f.pair,fun a h g => (e.other a h g).trans (f.other a h g)⟩
theorem Same.unique (e : Same i j s t) (h : count j s = count j t) : s = t := by
  apply Multiset.ext.mpr
  intro a
  by_cases ha : a = i
  · rw [ha]; have := e.pair; omega
  by_cases hb : a = j
  · rw [hb]; exact h
  exact e.other a ha hb

theorem swap_same (h : i < j) (s : Mon) : Same i j (i ::ₘ s) (j ::ₘ s) := by
  constructor
  · simp
  · simp [h.ne,h.ne']; omega
  · intro a hi hj; simp [hi,hj]

theorem Same.cancel (e : Same i j (a ::ₘ s) (a ::ₘ t)) : Same i j s t := by
  obtain ⟨sz,p,o⟩ := e
  constructor
  · simpa using sz
  · simp only [count_cons] at p; omega
  · intro b hb hc
    simpa only [count_cons,Nat.add_right_cancel_iff] using o b hb hc

def row (i j : ℕ) (F : Finset Mon) (s : Mon) : Finset ℕ :=
  (F.filter (Same i j s)).image (count j)

theorem in_row (h : t ∈ F) (e : Same i j s t) : count j t ∈ row i j F s :=
  Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨h,e⟩,rfl⟩

theorem row_eq (e : Same i j s t) : row i j F s = row i j F t := by
  unfold row
  congr 1
  ext u
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ => ⟨e.symm.trans,e.trans⟩

def pos (R : Finset ℕ) (n : ℕ) := (R.filter (· < n)).card

theorem pos_lt {R : Finset ℕ} {n : ℕ} (hn : n ∈ R) : pos R n < R.card :=
  Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
    ⟨n,hn,by simp⟩)

theorem pos_inc {R : Finset ℕ} {n m : ℕ} (hn : n ∈ R) (h : n<m) : pos R n < pos R m := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨n,?_,by simp⟩)
  · exact Finset.monotone_filter_right _ (fun _ _ e => e.trans h)
  · exact Finset.mem_filter.mpr ⟨hn,h⟩

theorem pos_le (R : Finset ℕ) (n : ℕ) : pos R n ≤ n := by
  have h : R.filter (· < n) ⊆ Finset.range n := by
    intro a ha
    exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
  exact (Finset.card_le_card h).trans (Finset.card_range _).le

theorem pos_full (R : Finset ℕ) {l : ℕ} (h : l < R.card) : ∃ n ∈ R, pos R n = l := by
  have eq : R.image (pos R) = Finset.range R.card := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.image_subset_iff.mpr fun n hn => Finset.mem_range.mpr (pos_lt hn)
    rw [Finset.card_range,Finset.card_image_of_injOn]
    intro a ha b hb eq
    rcases lt_trichotomy a b with lt|rfl|lt
    · exact ((pos_inc ha lt).ne eq).elim
    · rfl
    · exact ((pos_inc hb lt).ne eq.symm).elim
  exact Finset.mem_image.mp (eq.symm ▸ Finset.mem_range.mpr h)

theorem slide_exists (h : i < j) (s : Mon) (l : ℕ) (hl : l ≤ count j s) :
    ∃ t, Same i j s t ∧ count j t = l ∧ idx t ≤ idx s := by
  by_cases he : l = count j s
  · exact ⟨s,Same.refl _,he.symm,le_rfl⟩
  obtain ⟨u,rfl⟩ := exists_cons_of_mem (count_pos.mp (by omega : 0 < count j s))
  rw [count_cons_self] at he hl
  have lt : count j (i ::ₘ u) < count j (j ::ₘ u) := by simp [h.ne']
  obtain ⟨t,e,c,b⟩ := slide_exists h (i ::ₘ u) l (by rw [count_cons_of_ne h.ne']; omega)
  exact ⟨t,(swap_same h u).symm.trans e,c,b.trans (lower_idx h u).le⟩
termination_by count j s

def slide (h : i < j) (F : Finset Mon) (s : Mon) :=
  (slide_exists h s _ (pos_le (row i j F s) (count j s))).choose

theorem slide_spec (h : i < j) (F : Finset Mon) (s : Mon) :
    Same i j s (slide h F s) ∧ count j (slide h F s) = pos (row i j F s) (count j s) ∧
    idx (slide h F s) ≤ idx s :=
  (slide_exists h s _ (pos_le (row i j F s) (count j s))).choose_spec

theorem slide_inj (h : i < j) (F : Finset Mon) : Set.InjOn (slide h F) F := by
  intro s hs t ht eq
  obtain ⟨e,c,_⟩ := slide_spec h F s
  obtain ⟨e',c',_⟩ := slide_spec h F t
  rw [eq] at e c
  have st := e.trans e'.symm
  rw [row_eq st, c'] at c
  apply st.unique
  rcases lt_trichotomy (count j s) (count j t) with lt|he|lt
  · exact ((pos_inc (in_row hs st.symm) lt).ne c.symm).elim
  · exact he
  · exact ((pos_inc (in_row ht (Same.refl _)) lt).ne c).elim

theorem slide_mem (h : i < j) :
    s ∈ F.image (slide h F) ↔ count j s < (row i j F s).card := by
  constructor
  · intro hs
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨e,c,_⟩ := slide_spec h F u
    rw [c,← row_eq e]
    exact pos_lt (in_row hu (Same.refl _))
  · intro hs
    obtain ⟨n,hn,hp⟩ := pos_full _ hs
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hu,e⟩ := Finset.mem_filter.mp hu
    obtain ⟨e',c,_⟩ := slide_spec h F u
    rw [← row_eq e,hp] at c
    exact Finset.mem_image.mpr ⟨u,hu,(e'.symm.trans e.symm).unique c⟩

theorem row_out (down : Down F) (ai : a ≠ i) (aj : a ≠ j) :
    row i j F (a ::ₘ s) ⊆ row i j F s := by
  intro n hn
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hu,e⟩ := Finset.mem_filter.mp hu
  have he := e.other a ai aj
  obtain ⟨t,rfl⟩ := exists_cons_of_mem (count_pos.mp
    (by rw [← he,count_cons_self]; omega : 0 < count a u))
  rw [count_cons_of_ne aj.symm]
  exact in_row (down a t hu) e.cancel

theorem row_in (down : Down F) (h : i < j) {n : ℕ} (hn : n ∈ row i j F (i ::ₘ s)) :
    (n < count i s + count j s + 1 → n ∈ row i j F s) ∧
    (0 < n → n-1 ∈ row i j F s) := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hu,e⟩ := Finset.mem_filter.mp hu
  constructor
  · intro hn
    have eq := e.pair
    rw [count_cons_self,count_cons_of_ne h.ne'] at eq
    obtain ⟨t,rfl⟩ := exists_cons_of_mem (count_pos.mp (by omega : 0 < count i u))
    rw [count_cons_of_ne h.ne']
    exact in_row (down i t hu) e.cancel
  · intro hn
    obtain ⟨t,rfl⟩ := exists_cons_of_mem (count_pos.mp hn)
    rw [count_cons_self,Nat.add_sub_cancel]
    exact in_row (down j t hu) ((swap_same h s).symm.trans e).cancel

theorem row_bound (down : Down F) (h : i < j) (bad : (row i j F s).card ≤ count j s) :
    (row i j F (i ::ₘ s)).card ≤ (row i j F s).card := by
  have miss : ∃ b ≤ count j s, b ∉ row i j F s := by
    by_contra! e
    have sub : Finset.range (count j s+1) ⊆ row i j F s :=
      fun a ha => e a (Nat.le_of_lt_succ (Finset.mem_range.mp ha))
    have := Finset.card_le_card sub
    rw [Finset.card_range] at this
    omega
  obtain ⟨b,hb,nb⟩ := miss
  have skip (n : ℕ) (hn : n ∈ row i j F (i ::ₘ s)) : n ≠ b ∧ n ≠ b+1 := by
    obtain ⟨u,v⟩ := row_in down h hn
    constructor
    · rintro rfl; exact nb (u (by omega))
    · intro eq
      apply nb
      simpa [eq] using v (by omega)
  apply Finset.card_le_card_of_injOn (fun n => if n < b then n else n-1)
  · intro n hn
    obtain ⟨u,v⟩ := row_in down h hn
    have := skip n hn
    dsimp only
    split
    · exact u (by omega)
    · exact v (by omega)
  · intro a ha c hc eq
    have := skip a ha
    have := skip c hc
    dsimp only at eq
    split_ifs at eq <;> omega

theorem slide_down (h : i < j) (down : Down F) : Down (F.image (slide h F)) := by
  intro a s hs
  rw [slide_mem h] at hs ⊢
  by_contra! bad
  by_cases hi : a = i
  · subst a
    rw [count_cons_of_ne h.ne'] at hs
    exact hs.not_ge ((row_bound down h bad).trans bad)
  by_cases hj : a = j
  · subst a
    rw [count_cons_self,← row_eq (swap_same h s)] at hs
    have := row_bound down h bad
    omega
  rw [count_cons_of_ne (Ne.symm hj)] at hs
  exact hs.not_ge ((Finset.card_le_card (row_out down hi hj)).trans bad)

theorem slide_layer (h : i < j) (F : Finset Mon) (d : ℕ) :
    (layer (F.image (slide h F)) d).card = (layer F d).card := by
  have eq : layer (F.image (slide h F)) d = (layer F d).image (slide h F) := by
    ext t
    simp only [layer,Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨s,hs,rfl⟩,e⟩
      exact ⟨s,⟨hs,(slide_spec h F s).1.size.trans e⟩,rfl⟩
    · rintro ⟨s,⟨hs,e⟩,rfl⟩
      exact ⟨⟨s,hs,rfl⟩,(slide_spec h F s).1.size.symm.trans e⟩
  rw [eq]
  exact Finset.card_image_of_injOn ((slide_inj h F).mono (Finset.filter_subset _ _))

theorem compress {F : Finset Mon} (down : Down F) :
    ∃ G, Down G ∧ Shifted G ∧ ∀ d, (layer G d).card = (layer F d).card := by
  classical
  by_cases shifted : Shifted F
  · exact ⟨F,down,shifted,fun _ => rfl⟩
  unfold Shifted at shifted
  push Not at shifted
  obtain ⟨i,j,h,s,hj,hi⟩ := shifted
  have lt : (∑ t ∈ F.image (slide h F), idx t) < ∑ t ∈ F, idx t := by
    rw [Finset.sum_image (slide_inj h F)]
    apply Finset.sum_lt_sum (fun t _ => (slide_spec h F t).2.2)
    refine ⟨_,hj,lt_of_le_of_ne (slide_spec h F _).2.2 ?_⟩
    intro eq
    have same := idx_unique (slide_spec h F _).1.size.symm eq
    have miss : count j (i ::ₘ s) ∉ row i j F (j ::ₘ s) := by
      intro hh
      obtain ⟨t,ht,e⟩ := Finset.mem_image.mp hh
      obtain ⟨ht,r⟩ := Finset.mem_filter.mp ht
      exact hi (((r.symm.trans (swap_same h s).symm).unique e) ▸ ht)
    have pos' := (slide_spec h F (j ::ₘ s)).2.1
    rw [same] at pos'
    have low : count j (i ::ₘ s) < count j (j ::ₘ s) := by simp [h.ne']
    have strict : (row i j F (j ::ₘ s)).filter (· < count j (j ::ₘ s)) ⊂
        Finset.range (count j (j ::ₘ s)) := by
      refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨_,Finset.mem_range.mpr low,by simp [miss]⟩
      exact fun _ hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
    have less := Finset.card_lt_card strict
    rw [Finset.card_range] at less
    unfold pos at pos'
    rw [← pos'] at less
    exact (lt_irrefl _ less)
  obtain ⟨G,dg,sg,cg⟩ := compress (slide_down h down)
  exact ⟨G,dg,sg,fun d => (cg d).trans (slide_layer h F d)⟩
termination_by ∑ t ∈ F, idx t

end
end QuantumPowers.Macaulay

