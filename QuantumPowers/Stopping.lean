module

public import QuantumPowers.Recover

@[expose] public section

/-! A finite stopping rule for reconstruction. -/
namespace QuantumPowers
open Module Submodule
variable {K A : Type*} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
variable {C : Submodule K A} {z : A}

theorem plateau (hz : z ∈ C) (hu : IsUnit z) (n : ℕ) :
    finrank K ↥(C^n) ≤ finrank K ↥(C^(n+1)) ∧
    (finrank K ↥(C^n) = finrank K ↥(C^(n+1)) →
      ∀ i ≥ n, finrank K ↥(C^i) = finrank K ↥(C^n)) := by
  have sub : (K ∙ z)^1 * C^n ≤ C^(n+1) := by
    rw [pow_one,pow_succ']
    exact mul_le_mul' ((span_singleton_le_iff_mem ..).mpr hz) le_rfl
  have rank := line_rank (W := C^n) hu 1
  refine ⟨rank.symm.le.trans (Submodule.finrank_mono sub), ?_⟩
  intro eq i hi
  have same := Submodule.eq_of_le_of_finrank_eq sub (rank.trans eq)
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    have e : C^(i+1) = (K ∙ z)^1 * C^i := by
      calc
        _ = C^(n+1) * C^(i-n) := by rw [← pow_add,show n+1+(i-n)=i+1 by omega]
        _ = _ := by rw [← same,mul_assoc,← pow_add,Nat.add_sub_of_le hi]
    rw [e,line_rank hu,ih]

theorem stop_exists [Nontrivial A] (hz : z ∈ C) (hu : IsUnit z) :
    ∃ n < finrank K A, finrank K ↥(C^n) = finrank K ↥(C^(n+1)) := by
  by_contra! no
  have grow (n : ℕ) (le : n ≤ finrank K A) : n+1 ≤ finrank K ↥(C^n) := by
    induction n with
    | zero => rw [pow_zero,one_eq_span,finrank_span_singleton one_ne_zero]
    | succ n ih =>
      have lt := lt_of_le_of_ne (plateau hz hu n).1 (no n (by omega))
      exact (Nat.succ_le_succ (ih (by omega))).trans lt
  have aux := grow _ le_rfl
  exact (Nat.not_succ_le_self _) (aux.trans (Submodule.finrank_le _))

variable [Nontrivial A] [CharZero K] {q : K} {r k : ℕ} {xs : List A}

/-- The pure ranks through the first equality on consecutive multiples suffice.
The formulas below use only values with index at most r*(n+1). -/
theorem finite_recovery (hq : IsPrimitiveRoot q r) (hr : 2 ≤ r) (hx : family q xs)
    (units : ∀ x ∈ xs, IsUnit x) (len : xs.length = k+1) (hk : 0 < k) :
    let p := fun m => finrank K (pure (gens K xs) m)
    (∃ n < finrank K A, p (r*n) = p (r*(n+1))) ∧
    (∀ n, p (r*n) = p (r*(n+1)) → ∀ m,
      p m = (m%r+k).choose k * p (r*min (m/r) n) ∧
      finrank K ↥(gens K xs ^ m) = convolution r (fun t => p (r*min t n)) (k+1) m) := by
  obtain ⟨z,hz⟩ : ∃ z, z ∈ xs := by
    cases xs with
    | nil => simp at len
    | cons z zs => exact ⟨z,by simp⟩
  let C := gens K (xs.map (·^r))
  have mem : z^r ∈ C := mem_gens (List.mem_map.mpr ⟨z,hz,rfl⟩)
  have unit := (units z hz).pow r
  obtain ⟨_,_,pures,_⟩ := recover_many hq hr hx units (by omega)
  dsimp only at pures ⊢
  constructor
  · obtain ⟨n,hn,e⟩ := stop_exists mem unit
    exact ⟨n,hn,(pures n).trans (e.trans (pures (n+1)).symm)⟩
  · intro n eq m
    rw [pures,pures] at eq
    have stable := (plateau mem unit n).2 eq
    have trunc : (fun t => finrank K (pure (gens K xs) (r*min t n))) = centerDims K xs r := by
      funext t
      rw [pures]
      rcases le_total t n with h|h
      · rw [min_eq_left h]
      · rw [min_eq_right h]
        exact (stable t h).symm
    obtain ⟨w,p⟩ := propositionC hq (by omega) hx units len m
    rw [trunc,pures]
    refine ⟨p.trans ?_,w⟩
    congr 1
    exact (congrFun trunc (m/r)).symm.trans (pures _)

end QuantumPowers
