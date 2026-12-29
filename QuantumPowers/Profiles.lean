module
public import QuantumPowers.PropositionD
public import QuantumPowers.Pairs
public import QuantumPowers.Asymptotic
public import QuantumPowers.Rigidity
@[expose] public section
namespace QuantumPowers
open Module Macaulay
variable {K : Type*} [Field K] [CharZero K] {q : K} {r : ℕ}

/-- Both proposed profiles can be tested without guessing the central sequence. -/
theorem profiles_iff (hq : IsPrimitiveRoot q r) (hr : 0 < r) (k : ℕ) (H P : ℕ → ℕ) :
    (∃ n : ℕ, 0 < n ∧ ∃ xs : List (Matrix (Fin n) (Fin n) K),
      xs.length = k+1 ∧ family q xs ∧ (∀ x ∈ xs, IsUnit x) ∧
      ∀ m, H m = finrank K ↥(gens K xs ^ m) ∧ P m = finrank K (pure (gens K xs) m)) ↔
    let c := fun t => P (r*t)
    Numerical k c ∧ ∀ m, H m = convolution r c (k+1) m ∧
      P m = (m%r+k).choose k * c (m/r) := by
  let c := fun t => P (r*t)
  have test : MatrixRealized q r (k+1) c ↔ Numerical k c :=
    matrix_numerical_iff hq hr (Nat.succ_pos k) c
  constructor
  · rintro ⟨n,hn,xs,len,hx,hu,h⟩
    have f := propositionC hq hr hx hu len
    have eq : c = centerDims K xs r := by
      funext t
      have e := (h (r*t)).2.trans (f (r*t)).2
      simpa [Nat.mul_div_cancel_left _ hr] using e
    refine ⟨test.mp ⟨n,hn,xs,len,hx,hu,congrFun eq⟩,fun m => ?_⟩
    change H m = convolution r c (k+1) m ∧ P m = _ * c _
    rw [eq]
    exact ⟨(h m).1.trans (f m).1,(h m).2.trans (f m).2⟩
  · rintro ⟨num,h⟩
    obtain ⟨n,hn,xs,len,hx,hu,hc⟩ := test.mpr num
    refine ⟨n,hn,xs,len,hx,hu,fun m => ?_⟩
    have f := propositionC hq hr hx hu len m
    dsimp only at f
    rw [← funext hc] at f
    exact ⟨(h m).1.trans f.1.symm,(h m).2.trans f.2.symm⟩

local notation "M" => Matrix (Fin 5) (Fin 5) ℂ
theorem fifth_order {q : ℂ} (hq : IsPrimitiveRoot q 5) :
    ∃ X Y U W : Mˣ, X.val*Y.val = q • (Y.val*X.val) ∧
      U.val*W.val = q^2 • (W.val*U.val) ∧
      plane ℂ X.val Y.val ≠ plane ℂ U.val W.val ∧
      ∀ m, finrank ℂ ↥(plane ℂ X.val Y.val ^ m) = finrank ℂ ↥(plane ℂ U.val W.val ^ m) ∧
        finrank ℂ (pure (plane ℂ X.val Y.val) m) = finrank ℂ (pure (plane ℂ U.val W.val) m) := by
  have hp : IsPrimitiveRoot (q^2) 5 := hq.pow_of_coprime 2 (by decide)
  obtain ⟨X,Y,e,h⟩ := height_exists (n := 5) (h := 1) hq (by decide) (by decide) (by decide) (by decide)
  obtain ⟨U,W,g,j⟩ := height_exists (n := 5) (h := 1) hp (by decide) (by decide) (by decide) (by decide)
  refine ⟨X,Y,U,W,e,g,?_,fun m => ?_⟩
  · intro eq
    have nn : ¬ IsNilpotent (X.val*Y.val-Y.val*X.val) := by
      rw [e,show q • (Y.val*X.val)-Y.val*X.val = (q-1) • (Y.val*X.val) by module]
      exact not_nil_scale (sub_ne_zero.mpr (hq.ne_one (by decide)))
        (fun hn => hn.not_isUnit (Y.isUnit.mul X.isUnit))
    rcases parameter_rigidity hq (by decide) e nn eq g with ⟨l,_⟩|⟨l,_⟩
    · exact hq.ne_one (by decide) (by
        have z : q*q = 1*q := by rw [← pow_two,l,one_mul]
        exact mul_right_cancel₀ (hq.ne_zero (by decide)) z)
    · exact hq.pow_ne_one_of_pos_of_lt (by decide : 3 ≠ 0) (by decide)
        (by rw [show 3=2+1 by decide,pow_succ,l,inv_mul_cancel₀ (hq.ne_zero (by decide))])
  · obtain ⟨a,b⟩ := matrix_theorem4 X Y hq (by decide) e m
    obtain ⟨u,v⟩ := matrix_theorem4 U W hp (by decide) g m
    rw [h] at a b
    rw [j] at u v
    exact ⟨a.trans u.symm,b.trans v.symm⟩
end QuantumPowers
