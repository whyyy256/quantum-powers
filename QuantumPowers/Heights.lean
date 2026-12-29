module
public import QuantumPowers.Matrices
@[expose] public section
namespace QuantumPowers
open Polynomial Module

theorem diagonal_degree {I : Type} [Fintype I] {h : ℕ} (v : I → ℂ)
    (a : Fin h → ℂ) (ha : Function.Injective a)
    (e : ∀ i, ∃ j, v i = a j) (f : ∀ j, ∃ i, v i = a j) :
    deg ℂ v = h := by
  have evalAt (i : I) (p : ℂ[X]) : (aeval v p) i = p.eval (v i) := by
    simp
  let p := ∏ j, (X - C (a j))
  have mon : p.Monic := monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)
  have ann : aeval v p = 0 := by
    funext i
    obtain ⟨j,hj⟩ := e i
    rw [evalAt,hj]
    simp only [p,eval_prod,eval_sub,eval_X,eval_C,Pi.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
  apply le_antisymm
  · have d := natDegree_le_natDegree (minpoly.min ℂ v mon ann)
    simpa [p,natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (a j))] using d
  · by_contra! lt
    apply minpoly.ne_zero (IsIntegral.of_finite ℂ v)
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ ha _ (by simpa using lt)
    intro j
    obtain ⟨i,hi⟩ := f j
    rw [← hi,← evalAt,minpoly.aeval]
    rfl

theorem clock_step {r : ℕ} [NeZero r] {q : ℂ} (hq : IsPrimitiveRoot q r)
    (i : Fin r) : q ^ (i+1 : Fin r).val = q * q^i.val := by
  cases r with
  | zero => exact Fin.elim0 i
  | succ r =>
    rw [Fin.val_add_one,← pow_succ']
    split
    · subst i
      rw [pow_zero,Fin.val_last,hq.pow_eq_one]
    · rfl

theorem height_exists {r n h : ℕ} {q : ℂ} (hq : IsPrimitiveRoot q r) (hr : 0 < r)
    (hd : r ∣ n) (hh : 0 < h) (hn : r*h ≤ n) :
    ∃ X Y : (Matrix (Fin n) (Fin n) ℂ)ˣ, X.val*Y.val = q • (Y.val*X.val) ∧
      deg ℂ (((Y⁻¹).val*X.val)^r) = h := by
  obtain ⟨l,rfl⟩ := hd
  have hl := Nat.le_of_mul_le_mul_left hn hr
  let : NeZero r := ⟨hr.ne'⟩
  let I := Fin r × Fin l
  let V := I → ℂ
  let j (i : Fin l) : Fin h := ⟨min i.val (h-1),by omega⟩
  let t (i : I) := q^i.1.val * ((j i.2).val+1 : ℕ)
  let a (u : Fin h) := (((u.val+1 : ℕ)^r : ℕ) : ℂ)
  have inj : Function.Injective a := by
    intro u w he
    have he' : (u.val+1)^r = (w.val+1)^r := by unfold a at he; exact_mod_cast he
    exact Fin.ext (Nat.succ.inj (Nat.pow_left_injective hr.ne' he'))
  have ev (i : I) : (t^r) i = a (j i.2) := by
    simp only [Pi.pow_apply,t,a,mul_pow,Nat.cast_pow]
    rw [← pow_mul,mul_comm i.1.val r,pow_mul,hq.pow_eq_one,one_pow,one_mul]
  have d : deg ℂ (t^r) = h := by
    refine diagonal_degree _ a inj (fun i => ⟨_,ev i⟩) ?_
    intro u
    refine ⟨(0,⟨u.val,by omega⟩),?_⟩
    rw [ev]
    congr 1
    exact Fin.ext (min_eq_left (by simp; omega))
  have ut : IsUnit t := by
    apply Pi.isUnit_iff.mpr
    intro i
    apply isUnit_iff_ne_zero.mpr
    exact mul_ne_zero (pow_ne_zero _ (hq.ne_zero hr.ne')) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  let b := finBasisOfFinrankEq ℂ V (show finrank ℂ V = r*l by simp [V,I])
  let F := LinearMap.toMatrixAlgEquiv b
  let G := F.toAlgHom.comp (Algebra.lmul ℂ V)
  let perm : I ≃ I := Equiv.prodCongr (Equiv.subRight (1 : Fin r)) (Equiv.refl _)
  let L := LinearEquiv.funCongrLeft ℂ ℂ perm
  let Y : (Module.End ℂ V)ˣ := ⟨L.toLinearMap,L.symm.toLinearMap,
    by ext v; simp,by ext v; simp⟩
  have rel : Algebra.lmul ℂ V t * Y.val = q • (Y.val * Algebra.lmul ℂ V t) := by
    apply LinearMap.ext
    intro v
    funext i
    change t i * v (i.1-1,i.2) = q * (t (i.1-1,i.2) * v (i.1-1,i.2))
    have e := clock_step hq (i.1-1)
    rw [sub_add_cancel] at e
    simp only [t,e,mul_assoc]
  obtain ⟨U,hu⟩ := ut.map G
  obtain ⟨W,hw⟩ := Y.isUnit.map F
  refine ⟨W*U,W,?_,?_⟩
  · have eq : U.val * W.val = q • (W.val * U.val) := by
      rw [hu,hw]
      have eq := congrArg F rel
      rw [map_mul,map_smul,map_mul] at eq
      exact eq
    rw [Units.val_mul,mul_assoc,eq,mul_smul_comm]
  · rw [Units.val_mul,← mul_assoc,Units.inv_mul,one_mul,hu,← map_pow,deg,
      minpoly.algHom_eq G (F.injective.comp Algebra.lmul_injective)]
    exact d

theorem height_iff {r n h : ℕ} [NeZero n] {q : ℂ} (hq : IsPrimitiveRoot q r) (hr : 2 ≤ r) :
    (∃ X Y : (Matrix (Fin n) (Fin n) ℂ)ˣ, X.val*Y.val = q • (Y.val*X.val) ∧
      deg ℂ (((Y⁻¹).val*X.val)^r) = h) ↔ r ∣ n ∧ 0 < h ∧ r*h ≤ n := by
  refine ⟨?_,fun ⟨d,p,b⟩ => height_exists hq (by omega) d p b⟩
  rintro ⟨X,Y,e,rfl⟩
  simpa only [Fintype.card_fin,Nat.succ_le_iff] using And.intro (order_divides X Y hq e) (height_bound X Y hq hr e)

end QuantumPowers
