module
public import QuantumPowers.Profiles
@[expose] public section
namespace QuantumPowers
open Module Submodule
variable {K A : Type*} [Field K] [CharZero K] [Ring A] [Nontrivial A] [Algebra K A]
    [FiniteDimensional K A] {q : K} {r k : ℕ} {xs : List A}

theorem conv_gap (hr : 2 ≤ r) (hk : 0 < k) {c : ℕ → ℕ} (base : c 0=1) :
    c 1 < convolution r c (k+1) r := by
  have pos : 0 < r := by omega
  have mono (j : ℕ) : convolution r c j r ≤ convolution r c (j+1) r := by
    conv_rhs => rw [convolution]
    simpa using (Finset.single_le_sum (f := fun i => convolution r c j (r-i))
      (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
  have le := monotone_nat_of_le_succ (f := fun j => convolution r c j r) mono (Nat.zero_le k)
  change convolution r c 0 r ≤ _ at le
  rw [convolution,Nat.mod_self,Nat.div_self pos,ite_eq_left rfl] at le
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [convolution,min_eq_right (Nat.sub_le _ _),Nat.sub_add_cancel pos]
  let s : Finset ℕ := {0,1}
  have sub : s ⊆ Finset.range r := by
    intro i hi
    simp [s] at hi
    exact Finset.mem_range.mpr (by omega)
  have h := Finset.sum_le_sum_of_subset (f := fun i => convolution r c (l+1) (r-i)) sub
  simp [s,low_conv c l (r-1) (by omega : r-1 < r),base] at h
  change c 1 ≤ convolution r c (l+1) r at le
  have b := Nat.choose_pos (by omega : l ≤ r-1+l)
  omega

theorem first_separation (hq : IsPrimitiveRoot q r) (hr : 2 ≤ r) (hk : 0 < k)
    (hx : family q xs) (hu : ∀ x ∈ xs, IsUnit x) (len : xs.length = k+1) :
    let V := gens K xs
    let P := fun i => finrank K (pure V i)
    let H := fun i => finrank K ↥(V^i)
    (∀ m < r, P m = (m+k).choose k ∧ H m = P m) ∧
    IsLeast {m | P m < H m} r ∧ IsLeast {m | P m < (m+k).choose k} r := by
  let c := centerDims K xs r
  let P := fun i => finrank K (pure (gens K xs) i)
  let H := fun i => finrank K ↥(gens K xs ^ i)
  have b : c 0 = 1 := by
    unfold c centerDims
    rw [pow_zero,one_eq_span,finrank_span_singleton one_ne_zero]
  have f := propositionC hq (by omega) hx hu len
  have low (m : ℕ) (hm : m < r) : P m = (m+k).choose k ∧ H m = P m := by
    change centerDims K xs r 0 = 1 at b
    unfold P H
    rw [(f m).1,(f m).2,low_conv _ _ _ hm,Nat.mod_eq_of_lt hm,Nat.div_eq_of_lt hm,b,mul_one]
    exact ⟨rfl,rfl⟩
  have gap : P r < H r := by
    unfold P H
    rw [(f r).1,(f r).2,Nat.div_self (by omega : 0 < r),Nat.mod_self,zero_add,Nat.choose_self,one_mul]
    exact conv_gap hr hk b
  obtain ⟨p,order,_,_⟩ := recover_many hq hr hx hu (by omega)
  have le : P r ≤ k+1 := order.1.2.trans_eq (p.trans len)
  refine ⟨low,⟨gap,?_⟩,⟨le.trans_lt (more_than_first hk hr),?_⟩⟩
  · intro m h
    exact le_of_not_gt fun lt => (low m lt).2.symm.not_lt h
  · intro m h
    exact le_of_not_gt fun lt => (low m lt).1.not_lt h

theorem two_centers (X Y : Aˣ) (hq : IsPrimitiveRoot q r) (hr : 2 ≤ r)
    (e : X.val*Y.val=q • (Y.val*X.val)) (t : ℕ) :
    centerDims K [Y.val,X.val] r t = min (t+1) (deg K (((Y⁻¹).val*X.val)^r)) := by
  have h : family q [Y.val,X.val] := by simp [family,e]
  have u : ∀ z ∈ [Y.val,X.val], IsUnit z := by simp [X.isUnit,Y.isUnit]
  have c := (recover_many hq hr h u (by simp)).2.2.1 t
  have p := (theorem4 X Y hq hr e (IsIntegral.of_finite K _) (r*t)).2
  have g : gens K [Y.val,X.val] = plane K X.val Y.val := by
    simp [gens,plane,span_insert,sup_comm]
  rw [g] at c
  dsimp only at c
  rw [← c,p,Nat.mul_mod_right,Nat.mul_div_cancel_left _ (by omega : 0 < r),zero_add,one_mul]
end QuantumPowers
