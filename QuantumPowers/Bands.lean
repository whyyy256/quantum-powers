module

public import QuantumPowers.Many

@[expose] public section

/-! Homogeneous layers with a fixed space of central factors. -/
namespace QuantumPowers
open Module Submodule
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
variable {q : K} {r : ℕ} {y : A} {U C Y W : Submodule K A}

noncomputable def band (C W : Submodule K A) (r a m : ℕ) :=
  ⨆ (i : ℕ) (j : ℕ) (_ : r*i+j=m), C^(a+i)*W^j

theorem band_le {a m : ℕ} :
    band C W r a m ≤ U ↔ ∀ i j : ℕ, r*i+j=m → C^(a+i)*W^j ≤ U := by
  simp only [band,iSup_le_iff]

theorem band_small {a m : ℕ} (hm : m < r) :
    band C W r a m = C^a*W^m := by
  apply le_antisymm
  · rw [band_le]
    intro i j h
    have hi : i = 0 := by
      by_contra! ne
      have := Nat.le_mul_of_pos_right r (Nat.pos_of_ne_zero ne)
      omega
    subst i
    simp at h
    simp [h]
  · simpa using (band_le (C := C) (W := W) (a := a) (r := r) (m := m)).mp le_rfl
      0 m (by simp)

theorem band_words (h : C ≤ W^r) (m : ℕ) : band C W r 0 m = W^m := by
  apply le_antisymm
  · rw [band_le]
    rintro i j rfl
    rw [zero_add,pow_add,pow_mul]
    exact mul_le_mul' (pow_le_pow_left h _) le_rfl
  · simpa using (band_le (C := C) (W := W) (a := 0) (r := r) (m := m)).mp le_rfl
      0 m (by simp)

theorem band_split (hr : 0 < r) (hw : Commute Y W) (hc : Commute Y C) (hs : Y^r ≤ C)
    (a m : ℕ) :
    band C (Y ⊔ W) r a m =
    ⨆ k : Fin (min m (r-1) + 1), Y^k.val * band C W r a (m-k.val) := by
  apply le_antisymm
  · rw [band_le]
    intro i j hij
    rw [expand_right hw]
    intro l n hln
    let k : Fin (min m (r-1)+1) := ⟨l%r,by
      have := Nat.mod_lt l hr
      have := Nat.mod_le l r
      omega⟩
    apply le_iSup_of_le k
    have hdiv : k.val + r*(l/r) = l := Nat.mod_add_div l r
    have he : r*(i+l/r)+n=m-k.val := by rw [Nat.mul_add]; omega
    have aux := (band_le (C := C) (W := W) (a := a) (m := m-k.val)).mp le_rfl _ _ he
    refine le_trans ?_ (mul_le_mul' le_rfl aux)
    nth_rw 1 [← hdiv]
    rw [pow_add Y, pow_mul Y, ← mul_assoc, ← mul_assoc, (hc.pow_left k.val
      |>.pow_right (a+i)).symm.eq, ← Nat.add_assoc, pow_add C (a+i), ← mul_assoc, ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left hs _)) le_rfl
  · apply iSup_le
    intro k
    simp only [band, Submodule.mul_iSup]
    refine iSup_le fun i => iSup_le fun j => iSup_le fun hij => ?_
    have h : r*i+(k.val+j)=m := by omega
    have aux := (band_le (C := C) (W := Y ⊔ W) (a := a) (m := m)).mp le_rfl _ _ h
    refine le_trans ?_ aux
    rw [← mul_assoc, (hc.pow_left k.val |>.pow_right (a+i)).eq, mul_assoc]
    exact mul_le_mul' le_rfl ((sup_expand hw _).mp le_rfl _ _ rfl)

theorem rank_sum [FiniteDimensional K A] {ι : Type*} [Fintype ι]
    (f : ι → Submodule K A) (hi : iSupIndep f) :
    finrank K ↥(⨆ i, f i) = ∑ i, finrank K (f i) := by
  classical
  rw [← Finset.sup_univ_eq_iSup]
  suffices ∀ s : Finset ι, finrank K ↥(s.sup f) = ∑ i ∈ s, finrank K (f i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    have dis : Disjoint (f i) (s.sup f) := by
      rw [Finset.sup_eq_iSup]
      exact hi.disjoint_biSup (y := s) h
    have aux := Submodule.finrank_sup_add_finrank_inf_eq (f i) (s.sup f)
    rw [dis.eq_bot, finrank_bot, add_zero, ih] at aux
    rw [Finset.sup_insert, Finset.sum_insert h, aux]

theorem line_rank (hy : IsUnit y) (k : ℕ) :
    finrank K ↥((K ∙ y)^k * W) = finrank K W := by
  obtain ⟨u,hu⟩ := hy.pow k
  let f : A ≃ₗ[K] A :=
    { LinearMap.mulLeft K u.val with
      invFun := fun z => (u⁻¹).val*z
      left_inv := fun z => by simp [← mul_assoc]
      right_inv := fun z => by simp [← mul_assoc] }
  rw [line_pow, ← hu, span_singleton_mul]
  exact f.finrank_map_eq W

def weight (y : A) (q : K) (U : Submodule K A) :=
  ∀ z ∈ U, z*y = q • (y*z)

theorem weight_mul {s : K} (hu : weight y q U) (hw : weight y s W) :
    weight y (q*s) (U*W) := by
  intro z hz
  refine Submodule.mul_induction_on (C := fun v => v*y = (q*s) • (y*v)) hz ?_ ?_
  · intro a ha b hb
    rw [mul_assoc,hw b hb,mul_smul_comm,← mul_assoc,hu a ha,smul_mul_assoc,
      smul_smul,mul_comm s q,mul_assoc]
  · intro a b ha hb
    rw [add_mul,ha,hb,mul_add,smul_add]

theorem weight_pow (hw : weight y q W) (n : ℕ) : weight y (q^n) (W^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,one_eq_span]
    intro z hz
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hz
    simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact weight_mul ih hw

theorem weight_band (hq : IsPrimitiveRoot q r) (hw : weight y q W) (hc : weight y (1:K) C)
    (a m : ℕ) : weight y (q^m) (band C W r a m) := by
  let L := LinearMap.mulRight K y - q^m • LinearMap.mulLeft K y
  suffices band C W r a m ≤ LinearMap.ker L from fun z hz =>
    sub_eq_zero.mp (LinearMap.mem_ker.mp (this hz))
  apply band_le.mpr
  rintro i j rfl
  have e := weight_mul (weight_pow hc (a+i)) (weight_pow hw j)
  rw [one_pow,one_mul] at e
  intro z hz
  apply LinearMap.mem_ker.mpr
  change z*y-q^(r*i+j) • (y*z) = 0
  rw [pow_add,pow_mul,hq.pow_eq_one,one_pow,one_mul,e z hz,sub_self]

theorem band_rank [FiniteDimensional K A] (hy : IsUnit y)
    (hq : IsPrimitiveRoot q r) (hr : 0 < r)
    (hw : weight y q W) (hc : weight y (1:K) C) (hs : y^r ∈ C) (a m : ℕ) :
    finrank K (band C ((K ∙ y) ⊔ W) r a m) =
      ∑ i ∈ Finset.range (min m (r-1)+1), finrank K (band C W r a (m-i)) := by
  rw [band_split hr (line_comm (hq.ne_zero hr.ne') hw) (line_comm one_ne_zero hc)
      (by rw [line_pow,span_singleton_le_iff_mem]; exact hs)]
  rw [rank_sum]
  · simp_rw [line_rank hy]
    exact Fin.sum_univ_eq_sum_range (fun i => finrank K (band C W r a (m-i))) _
  · obtain ⟨u,rfl⟩ := hy
    let L : Module.End K A := (LinearMap.mulLeft K (u⁻¹).val).comp (LinearMap.mulRight K u.val)
    let val := fun i : Fin (min m (r-1)+1) => q^(m-i.val)
    have inj : Function.Injective val := by
      intro i j eq
      change q^(m-i.val) = q^(m-j.val) at eq
      have aux : q^m * q^j.val = q^m * q^i.val := by
        have h := congrArg (fun z => z * q^(i.val+j.val)) eq
        rw [← pow_add, ← pow_add, show m-i.val+(i.val+j.val)=m+j.val by omega,
            show m-j.val+(i.val+j.val)=m+i.val by omega, pow_add,pow_add] at h
        exact h
      exact Fin.ext (hq.pow_inj (by omega : i.val < r) (by omega : j.val < r)
        (mul_left_cancel₀ (pow_ne_zero _ (hq.ne_zero hr.ne')) aux.symm))
    apply (L.eigenspaces_iSupIndep.comp inj).mono
    intro i
    rw [line_mul_le]
    intro z hz
    apply Module.End.mem_eigenspace_iff.mpr
    change (u⁻¹).val * (u.val^i.val*z*u.val) = q^(m-i.val) • (u.val^i.val*z)
    rw [mul_assoc,weight_band hq hw hc a (m-i.val) z hz, mul_smul_comm,
      mul_smul_comm, ← mul_assoc (u.val^i.val), ← pow_succ, pow_succ',
      ← mul_assoc, ← mul_assoc, Units.inv_mul,one_mul]

end QuantumPowers
