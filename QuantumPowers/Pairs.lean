module
public import QuantumPowers.Heights
public import QuantumPowers.Sequences
@[expose] public section
namespace QuantumPowers
open Module Submodule
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : ℂ} {r : ℕ}
local notation "M" => Matrix ι ι ℂ

theorem squares (X Y : Mˣ) (hq : IsPrimitiveRoot q 2)
    (e : X.val*Y.val = q • (Y.val*X.val)) :
    let V := plane ℂ X.val Y.val
    let scalar := ∃ a : ℂ, X.val^2 * (Y⁻¹).val^2 = a • (1 : M)
    (scalar ∧ finrank ℂ (pure V 2) = 1 ∧ finrank ℂ ↥(V^2) = 2) ∨
    (¬scalar ∧ finrank ℂ (pure V 2) = 2 ∧ finrank ℂ ↥(V^2) = 3) := by
  let V := plane ℂ X.val Y.val
  have line : (ℂ ∙ (Y.val^2)) ≤ pure V 2 := by
    unfold V
    rw [endpoint hq (by decide) e]
    exact (span_singleton_le_iff_mem ..).mpr (subset_span (by simp))
  have dim := finrank_span_singleton (K := ℂ) (Y.isUnit.pow 2).ne_zero
  have iff : (∃ a : ℂ, X.val^2 * (Y⁻¹).val^2 = a • (1 : M)) ↔ finrank ℂ (pure V 2) = 1 := by
    constructor
    · rintro ⟨a,ha⟩
      have mem : X.val^2 ∈ ℂ ∙ Y.val^2 := by
        apply mem_span_singleton.mpr
        refine ⟨a,?_⟩
        have h := congrArg (fun z => z * (Y^2).val) ha
        rw [mul_assoc,← Units.inv_pow_eq_pow_inv,Units.inv_mul,mul_one,smul_mul_assoc,one_mul,
          Units.val_pow_eq_pow_val] at h
        exact h.symm
      have le : pure V 2 ≤ ℂ ∙ Y.val^2 := by
        unfold V
        rw [endpoint hq (by decide) e]
        apply span_le.mpr
        simp [Set.insert_subset_iff,mem]
      rwa [le_antisymm le line]
    · intro h
      have mem : X.val^2 ∈ ℂ ∙ Y.val^2 := by
        rw [eq_of_le_of_finrank_eq line (dim.trans h.symm)]
        unfold V
        rw [endpoint hq (by decide) e]
        exact subset_span (by simp)
      obtain ⟨a,ha⟩ := mem_span_singleton.mp mem
      refine ⟨a,?_⟩
      rw [← ha,smul_mul_assoc,← Units.inv_pow_eq_pow_inv,← Units.val_pow_eq_pow_val,
        Units.mul_inv]
  obtain ⟨w,p⟩ := matrix_theorem4 X Y hq (by decide) e 2
  have lo := (height_bound X Y hq (by decide) e).1
  dsimp only [V] at *
  simp only [Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd,one_mul] at p w
  rw [iff]
  omega

theorem sharp_tail {r h m : ℕ} (hr : 2 ≤ r) (hm : r*h ≤ m+1) :
    words r h m = r*h ∧ powers r h m = (m%r+1)*h := by
  have b := Nat.mod_lt m (by omega : 0 < r)
  have le : h ≤ m/r + 1 := by
    by_contra! bad
    have j := Nat.mul_le_mul_left r bad
    rw [Nat.mul_succ, Nat.mul_succ] at j
    have := Nat.div_add_mod m r
    omega
  simp [words,powers,min_eq_right hm,min_eq_right le]

theorem arbitrarily_late_gap {r h : ℕ} (hr : 2 ≤ r) (hh : 0 < h) (N : ℕ) :
    ∃ m ≥ N, powers r h m < words r h m := by
  refine ⟨r*(h+N),by nlinarith,?_⟩
  obtain ⟨w,p⟩ := sharp_tail (h := h) (m := r*(h+N)) hr (by nlinarith)
  rw [p,w,Nat.mul_mod_right,zero_add,one_mul]
  nlinarith

end QuantumPowers
