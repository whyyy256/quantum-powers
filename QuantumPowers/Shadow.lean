module

public import QuantumPowers.Compress

@[expose] public section
/-! Shadow bound by deletion of the least allowed variable. -/
namespace QuantumPowers.Macaulay
open Multiset
open scoped Classical
noncomputable section

def part (F : Finset Mon) (z d : ℕ) :=
  (layer F d).filter (fun s => ∀ i ∈ s, z ≤ i)

def tailSet (F : Finset Mon) (z : ℕ) := F.filter (fun s => z ::ₘ s ∈ F)

variable {F : Finset Mon} {s : Mon} {z d : ℕ}
theorem mem_part : s ∈ part F z d ↔ s ∈ F ∧ s.card=d ∧ ∀ i ∈ s, z ≤ i := by
  simp [part,layer,and_assoc]

theorem mem_tail (down : Down F) : s ∈ tailSet F z ↔ z ::ₘ s ∈ F :=
  Finset.mem_filter.trans ⟨And.right,fun h => ⟨down _ _ h,h⟩⟩

theorem tail_down (down : Down F) (z : ℕ) : Down (tailSet F z) := by
  intro i s hs
  rw [mem_tail down,cons_swap] at hs
  exact (mem_tail down).mpr (down i _ hs)

theorem tail_shift (down : Down F) (sf : Shifted F) (z : ℕ) : Shifted (tailSet F z) := by
  intro i j lt s hs
  rw [mem_tail down,cons_swap] at hs ⊢
  exact sf i j lt _ hs

theorem split_size (down : Down F) (z d : ℕ) :
    (part F z (d+1)).card =
      (part (tailSet F z) z d).card + (part F (z+1) (d+1)).card := by
  let R := part F z (d+1)
  have a : (R.filter (fun s => z ∈ s)).card = (part (tailSet F z) z d).card := by
    symm
    apply Finset.card_bij (fun s _ => z ::ₘ s)
    · intro s hs
      obtain ⟨h,e,b⟩ := mem_part.mp hs
      refine Finset.mem_filter.mpr ⟨mem_part.mpr ⟨(mem_tail down).mp h,by simp [e],?_⟩,
        mem_cons_self ..⟩
      intro i hi
      rcases mem_cons.mp hi with rfl|hi
      · exact le_rfl
      · exact b i hi
    · intro s _ t _ h; exact (cons_inj_right _).mp h
    · intro s hs
      obtain ⟨hr,hz⟩ := Finset.mem_filter.mp hs
      obtain ⟨t,rfl⟩ := exists_cons_of_mem hz
      obtain ⟨h,e,b⟩ := mem_part.mp hr
      refine ⟨t,mem_part.mpr ⟨(mem_tail down).mpr h,by simpa using e,?_⟩,rfl⟩
      exact fun _ hi => b _ (mem_cons_of_mem hi)
  have b : R.filter (fun s => ¬ z ∈ s) = part F (z+1) (d+1) := by
    ext s
    simp only [R,Finset.mem_filter,mem_part]
    constructor
    · rintro ⟨⟨h,e,lo⟩,ne⟩
      exact ⟨h,e,fun i hi => lt_of_le_of_ne (lo i hi) (by rintro rfl; contradiction)⟩
    · rintro ⟨h,e,lo⟩
      exact ⟨⟨h,e,fun i hi => (lo i hi).trans' (Nat.le_succ _)⟩,
        fun hz => (Nat.not_succ_le_self _) (lo _ hz)⟩
  rw [← a,← b, Finset.card_filter_add_card_filter_not]

theorem has_tail (down : Down F) (sf : Shifted F) (pos : 0 < (part F z (d+1)).card) :
    0 < (part (tailSet F z) z d).card := by
  obtain ⟨s,hs⟩ := Finset.card_pos.mp pos
  obtain ⟨h,e,b⟩ := mem_part.mp hs
  obtain ⟨i,t,rfl,ht,_⟩ := peel e
  have hi := b i (mem_cons_self ..)
  apply Finset.card_pos.mpr
  refine ⟨t,mem_part.mpr ⟨(mem_tail down).mpr ?_,ht,fun _ ha => b _ (mem_cons_of_mem ha)⟩⟩
  rcases hi.eq_or_lt with rfl|lt
  · exact h
  · exact sf z i lt _ h

theorem shifted_bound {F : Finset Mon} (down : Down F) (sf : Shifted F) (d z : ℕ)
    (hd : 0 < d) :
    (part F z (d+1)).card ≤ grow d (part (tailSet F z) z d).card := by
  by_cases pos : 0 < (part F z (d+1)).card
  · have ht := has_tail down sf pos
    have e := split_size down z d
    have lt : (part F (z+1) (d+1)).card < (part F z (d+1)).card := by omega
    have sub : part (tailSet F (z+1)) (z+1) d ⊆ part (tailSet F z) (z+1) d := by
      intro t h
      obtain ⟨a,b,c⟩ := mem_part.mp h
      exact mem_part.mpr ⟨(mem_tail down).mpr (sf z _ (Nat.lt_succ_self z) t
        ((mem_tail down).mp a)),b,c⟩
    have aux := shifted_bound down sf d (z+1) hd
    have small : (part (tailSet F z) (z+1) d).card ≤ cut d (part (tailSet F z) z d).card := by
      cases d with
      | zero => omega
      | succ l =>
        have de := split_size (tail_down down z) z l
        cases l with
        | zero =>
          have hp := has_tail (tail_down down z) (tail_shift down sf z) ht
          have eq (n : ℕ) : cut 1 n = n-1 := by simpa [cut] using (expand (bin_pos 0 n)).2
          rw [eq]
          omega
        | succ l =>
          have ih := shifted_bound (tail_down down z) (tail_shift down sf z) (l+1) z
            (by omega)
          have hh := cut_bound _ _ _ ih
          omega
    have mono : Monotone (grow d) := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      exact (grow_strict n).monotone
    have eq (n : ℕ) : n + grow d (cut d n) = grow d n := by
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      exact grow_cut l n
    rw [← eq,e]
    exact Nat.add_le_add_left (aux.trans (mono ((Finset.card_le_card sub).trans small))) _
  · omega
termination_by (d,(part F z (d+1)).card)
decreasing_by all_goals omega

theorem shadow_bound (down : Down F) (hd : 0 < d) :
    (layer F (d+1)).card ≤ grow d (layer F d).card := by
  obtain ⟨G,dg,sg,cg⟩ := compress down
  have aux := shifted_bound dg sg d 0 hd
  have eq (H : Finset Mon) (m : ℕ) : part H 0 m = layer H m := by simp [part]
  rw [eq,eq] at aux
  rw [← cg,← cg]
  refine aux.trans ?_
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  apply (grow_strict n).monotone
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))

end
end QuantumPowers.Macaulay

