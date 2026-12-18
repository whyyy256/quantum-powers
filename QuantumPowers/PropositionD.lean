module

public import QuantumPowers.Criterion
public import QuantumPowers.Matrices

@[expose] public section

/-! Proposition D with a variable positive matrix size. Here k counts all generators. -/
namespace QuantumPowers
open Module Submodule Macaulay
universe u
variable {K : Type u} [Field K] {q : K} {r k : ℕ} {c : ℕ → ℕ}

def MatrixRealized (q : K) (r k : ℕ) (c : ℕ → ℕ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ xs : List (Matrix (Fin n) (Fin n) K),
    xs.length = k ∧ family q xs ∧ (∀ x ∈ xs, IsUnit x) ∧
      ∀ t, c t = centerDims K xs r t

/-- The regular representation preserves the dimensions of all the central powers. -/
theorem matrix_realized_iff :
    MatrixRealized q r (k+1) c ↔ Realized.{u} q r k c := by
  constructor
  · rintro ⟨n,hn,xs,h⟩
    let : NeZero n := ⟨hn.ne'⟩
    exact ⟨Matrix (Fin n) (Fin n) K,inferInstance,inferInstance,inferInstance,
      inferInstance,xs,h⟩
  · rintro ⟨A,ra,al,nt,fd,xs,len,hx,units,hc⟩
    let f := Algebra.leftMulMatrix (finBasis K A)
    have inj : Function.Injective f.toLinearMap := Algebra.leftMulMatrix_injective _
    refine ⟨finrank K A,finrank_pos,xs.map f,by rwa [List.length_map],?_,?_,?_⟩
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ hx
      intro a b e
      simpa only [map_mul,map_smul] using congrArg f e
    · intro y hy
      obtain ⟨x,h,rfl⟩ := List.mem_map.mp hy
      exact (units x h).map f
    · intro t
      have mg (ys : List A) : gens K (ys.map f) = (gens K ys).map f.toLinearMap := by
        induction ys with
        | nil => simp [gens]
        | cons y ys ih =>
          rw [List.map_cons,gens,gens,ih,Submodule.map_sup,Submodule.map_span,Set.image_singleton]
          rfl
      have eq : (xs.map f).map (·^r) = (xs.map (·^r)).map f := by
        simp [List.map_map,Function.comp_def]
      rw [hc,centerDims,centerDims,eq,mg,← Submodule.map_pow,map_rank _ inj]

theorem matrix_numerical_iff [CharZero K] (hq : IsPrimitiveRoot q r) (hr : 0 < r)
    (hk : 0 < k) (c : ℕ → ℕ) :
    MatrixRealized q r k c ↔ Numerical (k-1) c := by
  cases k with
  | zero => omega
  | succ k => exact matrix_realized_iff.trans (numerical_classification hq hr k c)

/-- With k invertible matrices and variable matrix size, the finite O-sequence
criterion on the first differences is necessary and sufficient. -/
theorem propositionD [CharZero K] (hq : IsPrimitiveRoot q r) (hr : 0 < r)
    (hk : 0 < k) (c : ℕ → ℕ) :
    MatrixRealized q r k c ↔
      Monotone c ∧ c 0 = 1 ∧ diff c 1 ≤ k-1 ∧ (∃ N, ∀ i ≥ N, diff c i = 0) ∧
        ∀ i, 0 < i → diff c (i+1) ≤ grow i (diff c i) :=
  (matrix_numerical_iff hq hr hk c).trans (numerical_iff _ _)

theorem propositionD_table [CharZero K] (hq : IsPrimitiveRoot q r) (hr : 0 < r)
    (hk : 0 < k) (xs : List ℕ) (last : ℕ) :
    MatrixRealized q r k (table xs last) ↔ check (k-1) (table xs last) xs.length = true :=
  (matrix_numerical_iff hq hr hk _).trans (table_iff _ _ _).symm

end QuantumPowers

