module

public import QuantumPowers.Ends
public import QuantumPowers.Detection

@[expose] public section

/-! The singular formula in block coordinates. -/
namespace QuantumPowers
open Module Submodule
variable {K A B D E : Type*} [Field K] [Ring A] [Algebra K A]
  [Ring B] [Algebra K B] [Ring D] [Algebra K D]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {q : K} {r : ℕ}

theorem length_bound (U : Submodule K (Module.End K E)) (h : ∃ n : ℕ, U^n = ⊥)
    (m : ℕ) (hm : finrank K E ≤ m) : U^m = ⊥ := by
  let F := fun n : ℕ => U^n • (⊤ : Submodule K E)
  have step (n : ℕ) : F (n+1) = U • F n := by
    dsimp [F]
    rw [pow_succ']
    exact Submodule.smul_assoc _ _ _
  have down (n : ℕ) : F (n+1) ≤ F n := by
    induction n with
    | zero =>
      unfold F
      rw [pow_zero,Submodule.one_smul]
      exact le_top
    | succ n ih =>
      rw [step,step n]
      rw [step n] at ih
      exact Submodule.smul_mono le_rfl ih
  obtain ⟨k,hk⟩ := h
  have strict (n : ℕ) (nz : F n ≠ ⊥) : F (n+1) < F n := by
    refine lt_of_le_of_ne (down _) ?_
    intro eq
    have stable (d : ℕ) : F (n+d) = F n := by
      induction d with
      | zero => rfl
      | succ d ih => rw [← Nat.add_assoc,step,ih,← step,eq]
    apply nz
    rw [← stable k]
    dsimp [F]
    rw [pow_add,hk,Submodule.mul_bot,Submodule.bot_smul]
  have rank (n : ℕ) (nz : F n ≠ ⊥) : finrank K (F n) + n ≤ finrank K E := by
    induction n with
    | zero => exact Submodule.finrank_le _
    | succ n ih =>
      have ne : F n ≠ ⊥ := fun eq => nz (eq_bot_iff.mpr ((down n).trans eq.le))
      have := Submodule.finrank_lt_finrank_of_lt (strict n ne)
      have := ih ne
      omega
  have zero : F m = ⊥ := by
    by_contra ne
    have := rank m ne
    exact ne (Submodule.finrank_eq_zero.mp (by omega))
  apply (Submodule.eq_bot_iff _).mpr
  intro f hf
  ext v
  have hmem : f v ∈ F m := Submodule.smul_mem_smul (n := v) hf (Submodule.mem_top)
  rw [zero] at hmem
  exact hmem

theorem double_nil {X Y : Module.End K E} (h0 : q ≠ 0) (e : X*Y=q • (Y*X))
    (hx : IsNilpotent X) (hy : IsNilpotent Y) (m : ℕ) (hm : finrank K E ≤ m) :
    plane K X Y ^ m = ⊥ := by
  apply length_bound _ _ m hm
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨a+b,?_⟩
  rw [word_span h0 e]
  apply eq_bot_iff.mpr
  apply span_le.mpr
  rintro _ ⟨i,_,rfl⟩
  change term q X Y (a+b) i = 0
  by_cases hi : a ≤ i
  · rw [term,pow_eq_zero_of_le hi ha,mul_zero,smul_zero]
  · rw [term,pow_eq_zero_of_le (by omega : b ≤ a+b-i) hb,zero_mul,smul_zero]

theorem discard {x y : A} {X Y : B} (h0 : q ≠ 0) (e : x*y = q • (y*x))
    (e' : X*Y=q • (Y*X)) {m : ℕ} (hz : plane K X Y ^ m = ⊥) [CharZero K] :
    finrank K ↥(plane K (x,X) (y,Y) ^ m) = finrank K ↥(plane K x y ^ m) ∧
    finrank K (pure (plane K (x,X) (y,Y)) m) = finrank K (pure (plane K x y) m) := by
  have ee : (x,X)*(y,Y)=q • ((y,Y)*(x,X)) := Prod.ext e e'
  have h (i : ℕ) (hi : i ≤ m) : term q (x,X) (y,Y) m i =
      LinearMap.inl K A B (term q x y m i) := by
    refine Prod.ext rfl ?_
    change term q X Y m i = 0
    rw [word_span h0 e'] at hz
    have mem : term q X Y m i ∈ (⊥ : Submodule K B) := by
      rw [← hz]
      exact subset_span ⟨i,hi,rfl⟩
    exact mem
  have aux (p : ℕ → Prop) (le : ∀ i, p i → i ≤ m) :
      finrank K (span K {u | ∃ i, p i ∧ term q (x,X) (y,Y) m i = u}) =
      finrank K (span K {u | ∃ i, p i ∧ term q x y m i = u}) := by
    have eq : {u | ∃ i, p i ∧ term q (x,X) (y,Y) m i = u} =
        LinearMap.inl K A B '' {u | ∃ i, p i ∧ term q x y m i = u} := by
      ext a
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact ⟨_,⟨i,hi,rfl⟩,(h i (le i hi)).symm⟩
      · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
        exact ⟨i,hi,h i (le i hi)⟩
    rw [eq,← Submodule.map_span,map_rank _ LinearMap.inl_injective]
  rw [word_span h0 ee,word_span h0 e,pure_span h0 ee,pure_span h0 e]
  exact ⟨aux (· ≤ m) (fun _ hi => hi),aux _ (fun _ hn => le_of_not_gt fun ht => hn (beyond ht))⟩

theorem slots_add (hr : 0 < r) (s h u : ℕ) :
    slots r s (r*h+u) = s*h + slots r s u := by
  rw [slots,slots,Nat.mul_add_div hr,Nat.mul_add_mod]
  ring

variable [FiniteDimensional K A] [FiniteDimensional K B] [FiniteDimensional K D]

theorem deg_cycle {t y : A} (ht : IsUnit t) (hy : IsUnit y)
    (hq : IsPrimitiveRoot q r) (hr : 0 < r) (e : t*y=q • (y*t)) :
    deg K t = r*deg K (t^r) := by
  rcases subsingleton_or_nontrivial A with h|h
  · have z (a : A) : deg K a = 0 := by
      rw [← all_powers_rank (K := K)]
      exact Submodule.finrank_eq_zero.mpr ((Submodule.eq_bot_iff _).mpr
        (fun _ _ => Subsingleton.elim ..))
    rw [z,z,mul_zero]
  · exact degree_unit (IsIntegral.of_finite K _) (IsIntegral.of_finite K _) hy ht hq hr e

/-- Proposition B in the four common blocks. The normalized coordinates are
T = Y⁻¹X on blocks 11 and 01, and Z = X⁻¹Y on block 10. -/
theorem propositionB [CharZero K] (hq : IsPrimitiveRoot q r) (hr : 2 ≤ r)
    {y t : A} (hy : IsUnit y) (ht : IsUnit t) (e : t*y=q • (y*t))
    {b n : B} (hb : IsUnit b) (hn : IsNilpotent n) (e1 : n*b=q • (b*n))
    {x z : D} (hx : IsUnit x) (hz : IsNilpotent z) (e2 : z*x=q⁻¹ • (x*z))
    {X Y : Module.End K E} (hX : IsNilpotent X) (hY : IsNilpotent Y)
    (e0 : X*Y=q • (Y*X)) (m : ℕ) (hm : finrank K E ≤ m) :
    let V := plane K (((y*t,b*n),x),X) (((y,b),x*z),Y)
    let h := deg K (t^r)
    let u := deg K n
    let v := deg K z
    let s := m%r+1
    finrank K ↥(V^m) = min (m+1) (r*h+u+v) ∧
    finrank K (pure V m) = min (s*(m/r+1)) (s*h+slots r s u+slots r s v) := by
  have pos : 0 < r := by omega
  have h0 := hq.ne_zero pos.ne'
  have hyb : IsUnit (y,b) := by
    obtain ⟨a,rfl⟩ := hy
    obtain ⟨c,rfl⟩ := hb
    exact ⟨⟨_,((a⁻¹).val,(c⁻¹).val),Prod.ext a.mul_inv c.mul_inv,
      Prod.ext a.inv_mul c.inv_mul⟩,rfl⟩
  have rel : (t,n)*(y,b)=q • ((y,b)*(t,n)) := Prod.ext e e1
  have pair : ((y,b)*(t,n),x)*((y,b),x*z)=q • (((y,b),x*z)*((y,b)*(t,n),x)) := by
    apply Prod.ext
    · change (y,b)*(t,n)*(y,b) = q • ((y,b)*((y,b)*(t,n)))
      rw [mul_assoc,rel,mul_smul_comm]
    · change x*(x*z) = q • (x*z*x)
      rw [mul_assoc x z,e2,mul_smul_comm,smul_inv_smul₀ h0]
  obtain ⟨wi,pi⟩ := discard h0 pair e0 (double_nil h0 e0 hX hY m hm)
  obtain ⟨w,p⟩ := split_formula hyb hx hq pos rel e2 hz m
  rw [degree_split K ht hn,deg_cycle ht hy hq pos e] at w p
  rw [slots_add pos] at p
  exact ⟨wi.trans w,pi.trans p⟩

/-- In the singular blocks, the degree of the normalized nilpotent is
the precise vanishing threshold of the original generator. -/
theorem nil_index {y n : A} (hy : IsUnit y) (h0 : q ≠ 0) (e : n*y = q • (y*n))
    (hn : IsNilpotent n) (i : ℕ) :
    (y*n)^i = 0 ↔ deg K n ≤ i := by
  have h := normalized h0 e i i le_rfl
  rw [term,Nat.sub_self,pow_zero,one_mul] at h
  have hh : (y*n)^i = 0 ↔ n^i = 0 := by
    calc
      _ ↔ ((factors q i).coeff i)⁻¹ • (y*n)^i = 0 := by
        rw [smul_eq_zero, or_iff_right (inv_ne_zero (top h0 i))]
      _ ↔ y^i*n^i = 0 := by rw [h]
      _ ↔ n^i = 0 := by
        simpa only [mul_zero] using ((hy.pow i).mul_right_inj (b := n^i) (c := 0))
  rw [hh]
  constructor
  · intro he
    have hdeg := Polynomial.natDegree_le_of_dvd
      (minpoly.dvd K n (p := Polynomial.X^i) (by simp [he]))
      (pow_ne_zero i Polynomial.X_ne_zero)
    rwa [Polynomial.natDegree_X_pow] at hdeg
  · exact fun le => pow_eq_zero_of_le le (nil_degree K hn)

end QuantumPowers
