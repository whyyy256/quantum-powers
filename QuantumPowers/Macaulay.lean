module

public import QuantumPowers.Classification

@[expose] public section
/-! Greedy Macaulay expansions and the numerical inequality for a shifted slice. -/
namespace QuantumPowers.Macaulay

/-- Number of degree d monomials in v variables. -/
def bin : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d+1, v => (v+d).choose (d+1)

@[simp] theorem bin_zero (v : ℕ) : bin 0 v = 1 := rfl
@[simp] theorem bin_empty (d : ℕ) : bin (d+1) 0 = 0 := by simp [bin]
@[simp] theorem bin_one (v : ℕ) : bin 1 v = v := by simp [bin]

theorem pascal (d v : ℕ) : bin (d+1) (v+1) = bin (d+1) v + bin d (v+1) := by
  rw [bin,bin,show v+1+d=v+d+1 by omega,Nat.choose_succ_succ,add_comm]
  cases d with
  | zero => simp
  | succ d => rw [bin,show v+1+d=v+d.succ by omega]

theorem bin_pos (d v : ℕ) : 0 < bin d (v+1) := by
  cases d with
  | zero => simp
  | succ d => exact Nat.choose_pos (by omega : d+1 ≤ v+1+d)

theorem bin_strict (d : ℕ) : StrictMono (bin (d+1)) := by
  apply strictMono_nat_of_lt_succ
  intro v
  rw [pascal]
  exact Nat.lt_add_of_pos_right (bin_pos d v)

def digit (d n : ℕ) := Nat.findGreatest (fun v => bin (d+1) v ≤ n) n

theorem bounds (d n : ℕ) :
    bin (d+1) (digit d n) ≤ n ∧ n < bin (d+1) (digit d n+1) := by
  constructor
  · exact Nat.findGreatest_spec (P := fun v => bin (d+1) v ≤ n)
      (Nat.zero_le n) (by simp)
  · by_contra! h
    have le := (bin_strict d).id_le (digit d n+1)
    have := Nat.le_findGreatest (P := fun v => bin (d+1) v ≤ n) (le.trans h) h
    exact (Nat.not_succ_le_self _) this

theorem digit_eq {d v a : ℕ} (h : a < bin d (v+1)) :
    digit d (bin (d+1) v+a) = v := by
  obtain ⟨l,u⟩ := bounds d (bin (d+1) v+a)
  have h1 := (bin_strict d).lt_iff_lt.mp (lt_of_le_of_lt (Nat.le_add_right _ _) u)
  have h2 := (bin_strict d).lt_iff_lt.mp
    (lt_of_le_of_lt l (show bin (d+1) v+a < bin (d+1) (v+1) by rw [pascal]; omega))
  omega

/-- The usual n^{⟨d⟩}. The zero-degree branch terminates the expansion. -/
def grow : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, n =>
    let v := digit d n
    bin (d+1+1) v + grow d (n - bin (d+1) v)

def cut : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, n =>
    let v := digit d n
    bin (d+1) (v-1) + cut d (n - bin (d+1) v)

theorem expand {d v a : ℕ} (h : a < bin d (v+1)) :
    grow (d+1) (bin (d+1) v+a) = bin (d+1+1) v + grow d a ∧
    cut (d+1) (bin (d+1) v+a) = bin (d+1) (v-1) + cut d a := by
  simp only [grow,cut,digit_eq h,Nat.add_sub_cancel_left,and_self]

@[simp] theorem at_zero (d : ℕ) : grow d 0 = 0 ∧ cut d 0 = 0 := by
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih => simpa only [bin_empty,zero_add,Nat.zero_sub,ih.1,ih.2] using (expand (v := 0) (a := 0) (bin_pos d 0))

theorem at_bin (d v : ℕ) : grow (d+1) (bin (d+1) v) = bin (d+1+1) v := by
  simpa only [add_zero,(at_zero d).1] using (expand (bin_pos d v)).1

theorem decomp {n : ℕ} (d : ℕ) (hn : 0 < n) :
    ∃ v a, n = bin (d+1) (v+1)+a ∧ a < bin d (v+1+1) := by
  obtain ⟨l,u⟩ := bounds d n
  cases h : digit d n with
  | zero =>
    rw [h,pascal,bin_empty] at u
    have one : bin d 1 = 1 := by
      cases d with
      | zero => rfl
      | succ d => rw [bin,add_comm,Nat.choose_self]
    rw [one] at u
    omega
  | succ v =>
    rw [h] at l u
    rw [pascal d (v+1)] at u
    exact ⟨v,n-bin (d+1) (v+1), by omega,by omega⟩

theorem smaller (d n v : ℕ) (h : n < bin d (v+1)) :
    grow d n < bin (d+1) (v+1) ∧ cut d n ≤ bin d v ∧
    (d ≠ 0 → cut d n < bin d v ∨ v = 0) := by
  induction d generalizing v n with
  | zero => simp [grow,cut]
  | succ d ih =>
    by_cases hn : n = 0
    · subst n
      rw [(at_zero _).1,(at_zero _).2]
      cases v <;> simp [bin_pos]
    obtain ⟨w,a,rfl,ha⟩ := decomp d (Nat.pos_of_ne_zero hn)
    have lt := (bin_strict d).lt_iff_lt.mp (lt_of_le_of_lt (Nat.le_add_right _ _) h)
    obtain ⟨lo,hi,hh⟩ := ih a (w+1) ha
    have sharp : cut d a < bin d (w+1) := by
      by_cases hd : d = 0
      · subst d; simp [cut]
      · exact (hh hd).resolve_right (by omega)
    rw [(expand ha).1,(expand ha).2,Nat.add_sub_cancel]
    have lg := (bin_strict (d+1)).monotone (show w+1+1 ≤ v+1 by omega)
    have lc := (bin_strict d).monotone (show w+1 ≤ v by omega)
    rw [pascal _ (w+1)] at lg
    rw [pascal _ w] at lc
    omega

theorem grow_strict (d : ℕ) : StrictMono (grow (d+1)) := by
  induction d with
  | zero =>
    have e (n : ℕ) : grow 1 n = bin 2 n := by simpa using at_bin 0 n
    exact fun i j h => by rw [e,e]; exact bin_strict 1 h
  | succ d ih =>
    apply strictMono_nat_of_lt_succ
    intro n
    obtain ⟨v,a,eq,ha⟩ := decomp (d+1) (Nat.succ_pos n)
    change n+1 = _ at eq
    rw [eq,(expand ha).1]
    cases a with
    | zero =>
      rw [add_zero] at eq
      exact lt_of_lt_of_le (smaller _ n v (by omega : n < bin (d+1+1) (v+1))).1
        (Nat.le_add_right _ _)
    | succ a =>
      have h : n = bin (d+1+1) (v+1)+a := Nat.succ.inj eq
      rw [h,(expand (show a < bin (d+1) (v+1+1) by omega)).1]
      exact Nat.add_lt_add_left (ih (Nat.lt_succ_self a)) _

theorem grow_cut (d n : ℕ) :
    n + grow (d+1) (cut (d+1) n) = grow (d+1) n := by
  induction d generalizing n with
  | zero =>
    have e (n : ℕ) : grow 1 n = bin 2 n ∧ cut 1 n = n-1 := by
      simpa [grow,cut,bin_one] using (expand (d := 0) (bin_pos 0 n))
    rw [(e n).2,(e _).1,(e _).1]
    cases n with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel,pascal 1 n,bin_one,add_comm]
  | succ d ih =>
    by_cases hn : n = 0
    · simp [hn]
    obtain ⟨v,a,rfl,ha⟩ := decomp (d+1) (Nat.pos_of_ne_zero hn)
    have sharp := ((smaller _ _ (v+1) ha).2.2 (by omega)).resolve_right (by omega)
    rw [(expand ha).1,(expand ha).2,Nat.add_sub_cancel,(expand sharp).1,
      pascal (d+1+1) v]
    have := ih a
    omega

theorem cut_bound (d n b : ℕ) (h : n ≤ grow (d+1) b) : n ≤ cut (d+1+1) n + b := by
  by_cases hn : n = 0
  · omega
  obtain ⟨v,a,rfl,ha⟩ := decomp (d+1) (Nat.pos_of_ne_zero hn)
  have le : bin (d+1) (v+1) ≤ b := by
    apply (grow_strict d).le_iff_le.mp
    rw [at_bin]
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [(expand ha).2,Nat.add_sub_cancel,pascal (d+1) v]
  suffices a ≤ cut (d+1) a + j by omega
  by_cases zero : a=0
  · omega
  have sub : ∀ t, j < bin d (v+1+1) → t = d → a ≤ grow t j := by
    rintro _ hj rfl
    rw [(expand hj).1] at h
    omega
  cases d with
  | zero =>
    by_cases hj : j < bin 0 (v+1+1)
    · have := sub 0 hj rfl
      rw [grow] at this
      omega
    · rw [bin_zero] at hj
      have e : cut 1 a = a-1 := by simpa [cut] using (expand (bin_pos 0 a)).2
      rw [e]
      omega
  | succ d =>
    apply cut_bound d
    by_cases hj : j < bin (d+1) (v+1+1)
    · exact sub _ hj rfl
    · have hh := (grow_strict d).monotone (le_of_not_gt hj)
      rw [at_bin] at hh
      exact ha.le.trans hh
termination_by d

theorem grow_first (n : ℕ) : grow 1 n = bin 2 n := by simpa using at_bin 0 n

end QuantumPowers.Macaulay

