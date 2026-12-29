module

public import QuantumPowers.Pencil

@[expose] public section

/-! Detection of the order, also for singular generators. -/
namespace QuantumPowers
open Submodule Module
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
variable {q : K} {r : ℕ} {x y : A}

theorem pure_le (V : Submodule K A) (m : ℕ) : pure V m ≤ V^m := by
  apply span_le.mpr
  rintro _ ⟨z,hz,rfl⟩
  exact V.pow_mem_pow hz m

theorem term_span (hq : q ≠ 0) (e : x*y = q • (y*x)) (m : ℕ) :
    plane K x y ^ m =
      span K (Set.range fun i : Fin (m+1) => y^(m-i.val)*x^i.val) := by
  rw [word_span hq e]
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact smul_mem _ _ (subset_span ⟨⟨i,by omega⟩, rfl⟩)
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply (smul_mem_iff _ (inv_ne_zero (top hq i.val))).mp
    exact subset_span ⟨i.val, Nat.le_of_lt_succ i.isLt, rfl⟩

/-- Non-nilpotence gives a uniform rank bound even for singular generators. -/
theorem product_lower [FiniteDimensional K A] (hq : IsPrimitiveRoot q r) (hr : 0 < r)
    (e : x*y = q • (y*x)) (hn : ¬ IsNilpotent (y*x)) (m : ℕ) :
    min (m+1) r ≤ finrank K ↥(plane K x y ^ m) := by
  have lin := independent_prefix e hn m (min (m+1) r) (fun i j he =>
    Fin.ext (hq.pow_inj (by omega : i.val < r) (by omega : j.val < r) he))
  have le : span K (Set.range fun i : Fin (min (m+1) r) => y^(m-i.val)*x^i.val) ≤
      plane K x y ^ m := by
    rw [term_span (hq.ne_zero hr.ne') e]
    apply span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨i.val, by omega⟩,rfl⟩
  simpa only [finrank_span_eq_card lin, Fintype.card_fin] using Submodule.finrank_mono le

theorem below [CharZero K] (hq : IsPrimitiveRoot q r) (e : x*y = q • (y*x)) {m : ℕ} (hm : m < r) :
    pure (plane K x y) m = plane K x y ^ m := by
  have h := hq.ne_zero (by omega)
  apply le_antisymm (pure_le _ _)
  rw [word_span h e, pure_span h e]
  apply span_mono
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨i,low hq hm hi,rfl⟩

theorem potter [CharZero K] (hq : IsPrimitiveRoot q r) (hr : 0 < r)
    (e : x*y = q • (y*x)) (s : K) :
    (s • x + y)^r = y^r + s^r • x^r := by
  have h := hq.ne_zero hr.ne'
  rw [expand_line h e, Finset.sum_range_succ]
  have eq : (∑ i ∈ Finset.range r, s^i • ((factors q r).coeff i • term q x y r i)) =
      y^r := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hr)]
    · simp [term]
    · intro i hi hn
      have hz : (factors q r).coeff i = 0 := by
        by_contra ne
        have := ((support_iff hq hr r i).mp ne).2
        rw [Nat.mod_self, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)] at this
        omega
      rw [hz, zero_smul, smul_zero]
  rw [eq]
  simp [term, smul_smul, top h r]

theorem endpoint [CharZero K] (hq : IsPrimitiveRoot q r) (hr : 0 < r)
    (e : x*y = q • (y*x)) :
    pure (plane K x y) r = plane K (x^r) (y^r) := by
  have h := hq.ne_zero hr.ne'
  apply le_antisymm
  · rw [pure_span h e]
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    have le : i ≤ r := le_of_not_gt fun he => hi (beyond he)
    rcases le.eq_or_lt with rfl|lt
    · simp only [term, Nat.sub_self, pow_zero, one_mul]
      exact smul_mem _ _ (subset_span (by simp))
    · have := ((support_iff hq hr r i).mp hi).2
      rw [Nat.mod_self, Nat.mod_eq_of_lt lt] at this
      rw [show i = 0 by omega]
      simp only [term, Nat.sub_zero, pow_zero, mul_one]
      exact smul_mem _ _ (subset_span (by simp))
  · apply span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl|hz
    · exact subset_span ⟨x, subset_span (by simp), rfl⟩
    · obtain rfl := Set.mem_singleton_iff.mp hz
      exact subset_span ⟨y, subset_span (by simp), rfl⟩

theorem detect [CharZero K] [FiniteDimensional K A] (hq : IsPrimitiveRoot q r)
    (hr : 2 ≤ r) (e : x*y = q • (y*x)) (hn : ¬ IsNilpotent (y*x)) :
    let V := plane K x y
    (∀ m < r, pure V m = V^m ∧ finrank K (pure V m) = m+1) ∧
    (finrank K (pure V r) ≤ 2 ∧ finrank K (pure V r) < finrank K ↥(V^r)) := by
  have pos : 0 < r := by omega
  have h := hq.ne_zero pos.ne'
  constructor
  · intro m hm
    refine ⟨below hq e hm, ?_⟩
    rw [below hq e hm, term_span h e,
        finrank_span_eq_card (independent_words e hn m (fun i j he =>
          Fin.ext (hq.pow_inj (by omega : i.val < r) (by omega : j.val < r) he))),
        Fintype.card_fin]
  · rw [endpoint hq pos e]
    constructor
    · let f : Bool → A := fun i => if i then x^r else y^r
      have eq : ({x^r,y^r} : Set A) = Set.range f := by
        ext z
        simp [f, or_comm]
      rw [plane, eq]
      exact (finrank_range_le_card (R := K) f).trans (by simp)
    · apply Submodule.finrank_lt_finrank_of_lt
      refine lt_of_le_of_ne (by rw [← endpoint hq pos e]; exact pure_le _ _) ?_
      intro eq
      have mem : y^(r-1)*x ∈ plane K (x^r) (y^r) := by
        rw [eq, term_span h e]
        exact subset_span ⟨⟨1,by omega⟩, by simp⟩
      obtain ⟨a,b,hab⟩ := mem_span_pair.mp mem
      have comm : (y^(r-1)*x)*y = y*(y^(r-1)*x) := by
        rw [← hab, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
          mul_smul_comm, across e, hq.pow_eq_one, one_smul, ← pow_succ, ← pow_succ']
      rw [mul_assoc, e, mul_smul_comm, ← mul_assoc, ← mul_assoc, ← pow_succ,
        ← pow_succ'] at comm
      have ne : y^(r-1+1)*x ≠ 0 := by simpa using product_ne e hn (r-1+1) 1
      exact hq.ne_one hr (smul_left_injective K ne (comm.trans (one_smul K _).symm))

end QuantumPowers
