module
public import QuantumPowers.Matrices
@[expose] public section

namespace QuantumPowers
open Module Submodule

/-- A single nilpotent block, with the last coordinate sent to zero in the output. -/
noncomputable def slide (n : ℕ) : Module.End ℂ (Fin (n+1) → ℂ) where
  toFun v i := if h : i.val+1 < n+1 then v ⟨i.val+1,h⟩ else 0
  map_add' v w := by ext i; simp; split <;> simp
  map_smul' a v := by ext i; simp

theorem slide_pow (n j : ℕ) (v : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    (slide n ^ j) v i = if h : i.val+j < n+1 then v ⟨i.val+j,h⟩ else 0 := by
  induction j generalizing i with
  | zero => simp [show i.val ≤ n by omega]
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (if h : i.val+1 < n+1 then (slide n ^ j) v ⟨i.val+1,h⟩ else 0) = _
    split
    · rw [ih]
      simp [Nat.add_assoc, Nat.add_comm 1 j]
    · rw [dite_eq_right (by omega)]

/-- Both ranks can still be nonzero in degree w-1 on a double nilpotent block of size w. -/
theorem sharp_nil (n : ℕ) (q : ℂ) :
    let X := slide n
    let Y : Module.End ℂ (Fin (n+1) → ℂ) := 0
    let V := plane ℂ X Y
    X*Y=q • (Y*X) ∧ X^(n+1)=0 ∧ Y^(n+1)=0 ∧ pure V n ≠ ⊥ ∧ V^n ≠ ⊥ := by
  have h : slide n ^ n ≠ 0 := by
    intro e
    have a := slide_pow n n (fun _ => 1) 0
    simp [e] at a
  have nz : pure (plane ℂ (slide n) 0) n ≠ ⊥ := by
    intro eq
    have mem : slide n ^ n ∈ pure (plane ℂ (slide n) 0) n :=
      subset_span ⟨slide n,subset_span (by simp),rfl⟩
    rw [eq,mem_bot] at mem
    exact h mem
  refine ⟨by simp,?_,by simp,nz,fun e => nz (bot_unique ((pure_le _ _).trans e.le))⟩
  apply LinearMap.ext
  intro v
  funext i
  rw [slide_pow, dite_eq_right (by omega)]
  rfl

end QuantumPowers
