module

public import QuantumPowers.Macaulay

@[expose] public section
/-! Zero-based colex ranks of monomials (multisets of variable indices). -/
namespace QuantumPowers.Macaulay
open Multiset
abbrev Mon := Multiset ℕ

def Below (s : Mon) (k : ℕ) := ∀ i ∈ s, i < k

noncomputable def peak (s : Mon) := if h : s ≠ 0 then
  (Multiset.exists_max_image id h).choose else 0

theorem peak_spec {s : Mon} (h : s ≠ 0) : peak s ∈ s ∧ Below s (peak s+1) := by
  rw [peak,dite_eq_left h]
  obtain ⟨a,b⟩ := (Multiset.exists_max_image id h).choose_spec
  exact ⟨a, fun i hi => Nat.lt_succ_of_le (b i hi)⟩

theorem peel {s : Mon} {d : ℕ} (hs : s.card = d+1) :
    ∃ i t, s = i ::ₘ t ∧ t.card = d ∧ Below t (i+1) := by
  obtain ⟨h,h'⟩ := peak_spec (s := s) (card_pos.mp (by omega))
  obtain ⟨t,ht⟩ := exists_cons_of_mem h
  refine ⟨peak s,t,ht,?_,fun i hi => h' i (ht.symm ▸ mem_cons_of_mem hi)⟩
  have := congrArg Multiset.card ht
  rw [card_cons] at this
  omega

noncomputable def indexAux : ℕ → Mon → ℕ
  | 0, _ => 0
  | d+1, s => bin (d+1) (peak s) + indexAux d (s.erase (peak s))

noncomputable def idx (s : Mon) := indexAux s.card s

theorem idx_cons {s : Mon} {i : ℕ} (hi : Below s (i+1)) :
    idx (i ::ₘ s) = bin (s.card+1) i + idx s := by
  have e : peak (i ::ₘ s) = i := by
    obtain ⟨h,h'⟩ := peak_spec (s := i ::ₘ s) (by simp)
    have le := h' i (mem_cons_self ..)
    rcases mem_cons.mp h with he | he
    · exact he
    · have := hi _ he
      omega
  rw [idx,card_cons,indexAux,e,erase_cons_head]
  rfl

theorem idx_lt {s : Mon} {k : ℕ} : idx s < bin s.card k ↔ Below s k := by
  induction h : s.card generalizing k s with
  | zero =>
    obtain rfl := card_eq_zero.mp h
    simp [idx,indexAux,Below]
  | succ d ih =>
    obtain ⟨i,t,rfl,ht,hi⟩ := peel h
    have lt := (ih ht).mpr hi
    rw [idx_cons hi,ht]
    have le : bin (d+1) i + idx t < bin (d+1) (i+1) := by rw [pascal]; omega
    constructor
    · intro hh j hj
      have ilt := (bin_strict d).lt_iff_lt.mp
        (lt_of_le_of_lt (Nat.le_add_right _ _) hh)
      rcases mem_cons.mp hj with rfl|hj
      · exact ilt
      · have := hi j hj
        omega
    · intro hb
      exact le.trans_le ((bin_strict d).monotone (hb _ (mem_cons_self ..)))

theorem idx_unique {s t : Mon} (hc : s.card=t.card) (h : idx s=idx t) : s=t := by
  induction hd : s.card generalizing s t with
  | zero => rw [card_eq_zero.mp hd,card_eq_zero.mp (hc.symm.trans hd)]
  | succ d ih =>
    obtain ⟨i,u,rfl,hu,hi⟩ := peel hd
    obtain ⟨j,v,rfl,hv,hj⟩ := peel (hc.symm.trans hd)
    have ei := idx_lt.mpr hi
    have ej := idx_lt.mpr hj
    rw [hu] at ei
    rw [hv] at ej
    rw [idx_cons hi,idx_cons hj,hu,hv] at h
    have eq : i=j := (digit_eq ei).symm.trans ((congrArg (digit d) h).trans (digit_eq ej))
    subst j
    rw [ih (hu.trans hv.symm) (Nat.add_left_cancel h) hu]

theorem idx_exists {d k n : ℕ} (hn : n < bin d k) :
    ∃ s : Mon, s.card=d ∧ idx s=n := by
  induction d generalizing k n with
  | zero =>
    have : n=0 := by rw [bin_zero] at hn; omega
    exact ⟨0,rfl,this.symm⟩
  | succ d ih =>
    obtain ⟨lo,hi⟩ := bounds d n
    rw [pascal] at hi
    obtain ⟨s,hs,e⟩ := ih (by omega : n-bin (d+1) (digit d n) < bin d (digit d n+1))
    have h : Below s (digit d n+1) := idx_lt.mp (by rw [hs,e]; omega)
    exact ⟨digit d n ::ₘ s,by rw [card_cons,hs],by rw [idx_cons h,hs,e,Nat.add_sub_of_le lo]⟩

theorem idx_zero_cons (s : Mon) : idx (0 ::ₘ s) = grow s.card (idx s) := by
  induction hd : s.card generalizing s with
  | zero =>
    obtain rfl := card_eq_zero.mp hd
    rw [idx_cons (by simp [Below]),card_zero,bin_empty,zero_add]
    rfl
  | succ d ih =>
    obtain ⟨i,t,rfl,ht,hi⟩ := peel hd
    have lt := idx_lt.mpr hi
    rw [ht] at lt
    have hi' : Below (0 ::ₘ t) (i+1) := by
      intro j hj
      rcases mem_cons.mp hj with rfl | hj
      · omega
      · exact hi _ hj
    rw [cons_swap,idx_cons hi',idx_cons hi,card_cons,ht,ih t ht,(expand lt).1]

def Earlier (s t : Mon) := ∃ i, count i s < count i t ∧ ∀ j > i, count j s = count j t

theorem earlier_cons {s t : Mon} (i : ℕ) :
    Earlier (i ::ₘ s) (i ::ₘ t) ↔ Earlier s t := by
  simp only [Earlier,count_cons,Nat.add_lt_add_iff_right,Nat.add_right_cancel_iff]

theorem earlier_idx {s t : Mon} (hc : s.card=t.card) :
    Earlier s t ↔ idx s < idx t := by
  induction hd : s.card generalizing s t with
  | zero =>
    rw [card_eq_zero.mp hd,card_eq_zero.mp (hc.symm.trans hd)]
    simp [Earlier]
  | succ d ih =>
    obtain ⟨i,u,rfl,hu,hi⟩ := peel hd
    obtain ⟨j,v,rfl,hv,hj⟩ := peel (hc.symm.trans hd)
    have aux {a b : ℕ} {p l : Mon} (hp : Below p (a+1)) (hl : Below l (b+1))
        (h : a < b) (hc : p.card=l.card) :
        Earlier (a ::ₘ p) (b ::ₘ l) ∧ idx (a ::ₘ p) < idx (b ::ₘ l) := by
      have bel : Below (a ::ₘ p) b := by
        intro k hk
        rcases mem_cons.mp hk with rfl|hk
        · exact h
        · have := hp k hk
          omega
      constructor
      · refine ⟨b,?_,?_⟩
        · rw [count_eq_zero_of_notMem (fun hh => (lt_irrefl b) (bel b hh))]
          exact count_pos.mpr (mem_cons_self ..)
        · intro k hk
          rw [count_eq_zero_of_notMem (fun ha => (by have := bel k ha; omega))]
          symm
          apply count_eq_zero_of_notMem
          intro hm
          rcases mem_cons.mp hm with rfl|hm
          · omega
          · have := hl _ hm
            omega
      · have := idx_lt.mpr bel
        rw [card_cons,hc] at this
        rw [idx_cons hl]
        exact this.trans_le (Nat.le_add_right _ _)
    rcases lt_trichotomy i j with h|rfl|h
    · exact iff_of_true (aux hi hj h (hu.trans hv.symm)).1 (aux hi hj h (hu.trans hv.symm)).2
    · rw [earlier_cons,idx_cons hi,idx_cons hj,hu,hv,Nat.add_lt_add_iff_left,
        ih (hu.trans hv.symm) hu]
    · obtain ⟨⟨a,ha,h1⟩,lt⟩ := aux hj hi h (hv.trans hu.symm)
      refine iff_of_false ?_ (not_lt.mpr lt.le)
      rintro ⟨b,hb,h2⟩
      rcases lt_trichotomy a b with h|rfl|h
      · exact hb.ne (h1 b h).symm
      · omega
      · exact ha.ne (h2 _ h).symm

theorem lower_idx {i j : ℕ} (h : i < j) (s : Mon) : idx (i ::ₘ s) < idx (j ::ₘ s) := by
  apply (earlier_idx (by simp)).mp
  refine ⟨j,by simp [h.ne'],?_⟩
  intro l hl
  simp [hl.ne',(h.trans hl).ne']

end QuantumPowers.Macaulay

