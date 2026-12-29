module

import QuantumPowers
import Lean.Util.CollectAxioms

/-! Reject all nonstandard axioms in the project's declarations. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  for (name, _) in env.constants do
    if (`QuantumPowers).isPrefixOf name then
      n := n + 1
      for ax in ← collectAxioms name do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "{name} depends on {ax}"
  if n == 0 then throwError "No project theorems were checked"
  logInfo m!"Checked {n} declarations in QuantumPowers (including generated lemmas)."

open QuantumPowers

#print axioms QuantumPowers.matrix_theorem4
#print axioms QuantumPowers.propositionA
#print axioms QuantumPowers.propositionB
#print axioms QuantumPowers.singular_matrices
#print axioms QuantumPowers.propositionC
#print axioms QuantumPowers.classification
#print axioms QuantumPowers.finite_recovery
#print axioms QuantumPowers.parameter_rigidity

-- 双生成元，三次单位根。
example : (List.range 10).map (words 3 1) = [1,2,3,3,3,3,3,3,3,3] := by decide
example : (List.range 10).map (powers 3 1) = [1,2,3,1,2,3,1,2,3,1] := by decide

-- 奇异算例，r = 3, h = 1, u = 2, v = 0。
example : (List.range 9).map (fun m => min (m+1) (3*1+2+0)) =
    [1,2,3,4,5,5,5,5,5] := by decide
example : (List.range 9).map (fun m =>
    let s := m%3+1
    min (s*(m/3+1)) (s*1+slots 3 s 2+slots 3 s 0)) =
    [1,2,3,2,4,5,2,4,5] := by decide

-- 三生成元，中心序列从第 1 项起为 3。
example : (List.range 10).map (convolution 3 (fun t => if t=0 then 1 else 3) 3) =
    [1,3,6,10,15,21,25,27,27,27] := by decide
example : (List.range 10).map (fun m =>
    (m%3+2).choose 2 * (if m/3=0 then 1 else 3)) =
    [1,3,6,3,9,18,3,9,18,3] := by decide

#print axioms QuantumPowers.Macaulay.shadow_bound
#print axioms QuantumPowers.Macaulay.filtered_iff
#print axioms QuantumPowers.propositionD
#print axioms QuantumPowers.propositionD_table

open QuantumPowers.Macaulay

-- 五个生成元，差分为 1,4,8,13,19,0,...。最末一步达到 Macaulay 上界。
example : grow 2 8 = 13 ∧ grow 3 13 = 19 := by decide

example {q : ℂ} {r : ℕ} (hq : IsPrimitiveRoot q r) (hr : 0 < r) :
    MatrixRealized q r 5 (table [1,5,13,26] 45) := by
  rw [propositionD_table hq hr (by decide : 0 < 5)]
  decide

-- 将最后一项提高一，任何矩阵阶数都不能实现。
example {q : ℂ} {r : ℕ} (hq : IsPrimitiveRoot q r) (hr : 0 < r) :
    ¬ MatrixRealized q r 5 (table [1,5,13,26] 46) := by
  rw [propositionD_table hq hr (by decide : 0 < 5)]
  decide

-- 排除下降、首项或一次项不合法，以及平台后再次增长。
example : check 4 (table [1,3] 2) 2 = false ∧
    check 4 (table [] 2) 0 = false ∧ check 4 (table [1] 6) 1 = false ∧
    check 4 (table [1,2,2] 3) 3 = false ∧ check 0 (table [] 1) 0 = true := by decide

#print axioms QuantumPowers.height_iff
#print axioms QuantumPowers.squares
#print axioms QuantumPowers.relation_spectrum
#print axioms QuantumPowers.fifth_order
#print axioms QuantumPowers.many_tail
#print axioms QuantumPowers.profiles_iff
#print axioms QuantumPowers.commutator_split
#print axioms QuantumPowers.generated_lie
#print axioms QuantumPowers.torus_ranks
#print axioms QuantumPowers.solvable_iff
#print axioms QuantumPowers.polynomial_root
#print axioms QuantumPowers.clock_basis
#print axioms QuantumPowers.standard_form
#print axioms QuantumPowers.standard_converse
#print axioms QuantumPowers.simple_iff
#print axioms QuantumPowers.simple_similarity
#print axioms QuantumPowers.matrix_model
#print axioms QuantumPowers.stable_ranks
#print axioms QuantumPowers.square_zero_geometry
#print axioms QuantumPowers.theorem5
#print axioms QuantumPowers.anti_max
#print axioms QuantumPowers.first_separation
#print axioms QuantumPowers.two_centers
#print axioms QuantumPowers.product_lower
#print axioms QuantumPowers.Boundary.boundaryA
#print axioms QuantumPowers.Boundary.boundaryB
#print axioms QuantumPowers.Boundary.same_charpoly
#print axioms QuantumPowers.Boundary.different_squares
#print axioms QuantumPowers.sharp_nil

-- 六阶可逆复矩阵中，两两反交换的矩阵最多可取三个。
example : AntiFamily 3 6 ∧ ¬ AntiFamily 4 6 := by
  rw [anti_iff, anti_iff]
  decide
