module

public import QuantumPowers.RealizeO

@[expose] public section

namespace QuantumPowers
universe u
namespace Macaulay

/-- The first difference, with the value before degree zero taken to be zero. -/
def diff (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => c 0
  | i+1 => c (i+1) - c i

theorem numerical_iff (k : ℕ) (c : ℕ → ℕ) :
    Numerical k c ↔ Monotone c ∧ OSequence k (diff c) := by
  constructor
  · rintro ⟨d,h,hc⟩
    have step (i : ℕ) : c (i+1) = c i + d (i+1) := by
      rw [hc,Finset.sum_range_succ,← hc]
    have eq : diff c = d := by
      funext i
      cases i with
      | zero => simpa [diff] using hc 0
      | succ i => rw [diff,step,Nat.add_sub_cancel_left]
    rw [eq]
    exact ⟨monotone_nat_of_le_succ (fun i => by rw [step i]; omega),h⟩
  · rintro ⟨mono,h⟩
    refine ⟨diff c,h,?_⟩
    intro i
    induction i with
    | zero => simp [diff]
    | succ i ih =>
      rw [Finset.sum_range_succ,← ih,diff,Nat.add_sub_of_le (mono (Nat.le_succ i))]

/-- Check the nondecreasing sequence c through N, continued constantly from N.
The parameter k is the number of generators after normalization. -/
def check (k : ℕ) (c : ℕ → ℕ) (N : ℕ) : Bool :=
  decide (c 0 = 1 ∧ diff c 1 ≤ k ∧ ∀ i : Fin (N+1),
    c i.val ≤ c (i.val+1) ∧ (0 < i.val → diff c (i.val+1) ≤ grow i.val (diff c i.val)))

theorem check_iff {k N : ℕ} {c : ℕ → ℕ} (tail : ∀ t ≥ N, c t = c N) :
    check k c N = true ↔ Numerical k c := by
  rw [check,decide_eq_true_eq,numerical_iff]
  have vanish (i : ℕ) (hi : N ≤ i) : diff c (i+1) = 0 := by
    rw [diff,tail (i+1) (by omega),tail i hi,Nat.sub_self]
  constructor
  · rintro ⟨h0,h1,h⟩
    refine ⟨monotone_nat_of_le_succ ?_,h0,h1,⟨N+1,?_⟩,?_⟩
    · intro i
      by_cases hi : i < N+1
      · exact (h ⟨i,hi⟩).1
      · rw [tail (i+1) (by omega),tail i (by omega)]
    · rintro (_|i) hi
      · omega
      · exact vanish i (by omega)
    · intro i pos
      by_cases hi : i < N+1
      · exact (h ⟨i,hi⟩).2 pos
      · rw [vanish i (by omega)]
        exact Nat.zero_le _
  · rintro ⟨mono,h0,h1,_,hg⟩
    exact ⟨h0,h1,fun i => ⟨mono (Nat.le_succ _),hg i.val⟩⟩

/-- A finite prefix followed by an infinite constant tail. -/
def table (prefixes : List ℕ) (last i : ℕ) := prefixes[i]?.getD last

theorem table_iff (k : ℕ) (xs : List ℕ) (last : ℕ) :
    check k (table xs last) xs.length = true ↔ Numerical k (table xs last) := by
  apply check_iff
  intro t ht
  simp [table,List.getElem?_eq_none ht]

end Macaulay

open Macaulay

theorem numerical_classification {K : Type u} [Field K] [CharZero K] {q : K} {r : ℕ}
    (hq : IsPrimitiveRoot q r) (hr : 0 < r) (k : ℕ) (c : ℕ → ℕ) :
    Realized.{u} q r k c ↔ Numerical k c :=
  (classification hq hr k c).trans (filtered_iff K k c)

end QuantumPowers

