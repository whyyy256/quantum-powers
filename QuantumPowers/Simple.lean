module
public import QuantumPowers.Standard
@[expose] public section
namespace QuantumPowers
open Module Submodule
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
variable {X Y : Module.End K E} {q : K} {r : ℕ}

def SimplePair (X Y : Module.End K E) :=
  ∀ P : Submodule K E, P ≤ P.comap X → P ≤ P.comap Y → P ≠ ⊥ → P = ⊤

variable [FiniteDimensional K E]
theorem order_dvd_dim (hq : IsPrimitiveRoot q r) (e : X*Y=q • (Y*X))
    (ux : IsUnit X) (uy : IsUnit Y) : r ∣ finrank K E := by
  have d := congrArg LinearMap.det e
  rw [LinearMap.det_smul,map_mul,map_mul,mul_comm (LinearMap.det X)] at d
  have u := (LinearMap.isUnit_iff_isUnit_det _).mp (uy.mul ux)
  rw [map_mul] at u
  exact hq.dvd_of_pow_eq_one _ (u.mul_left_inj.mp (d.symm.trans (one_mul _).symm))

variable [Nontrivial E] [IsAlgClosed K]
theorem SimplePair.scalar (h : SimplePair X Y) (Z : Module.End K E)
    (a : Commute X Z) (b : Commute Y Z) : ∃ c : K, Z = c • 1 := by
  obtain ⟨c,hc⟩ := Z.exists_eigenvalue
  have st (T : Module.End K E) (t : Commute T Z) : Z.eigenspace c ≤ (Z.eigenspace c).comap T := by
    intro v hv
    apply Module.End.mem_eigenspace_iff.mpr
    rw [← mul_apply_eq_comp,t.symm.eq,mul_apply_eq_comp,Module.End.mem_eigenspace_iff.mp hv,map_smul]
  have all := h _ (st X a) (st Y b) hc
  exact ⟨c,LinearMap.ext fun v => Module.End.mem_eigenspace_iff.mp (show v ∈ Z.eigenspace c by rw [all]; trivial)⟩

theorem SimplePair.scalars (hq : IsPrimitiveRoot q r) (e : X*Y=q • (Y*X))
    (h : SimplePair X Y) : ∃ a b : K, X^r = a • 1 ∧ Y^r = b • 1 := by
  have l := across e r
  have t := through e r
  rw [hq.pow_eq_one,one_smul] at l t
  obtain ⟨a,ha⟩ := h.scalar _ ((Commute.refl X).pow_right r) l.symm
  obtain ⟨b,hb⟩ := h.scalar _ t ((Commute.refl Y).pow_right r)
  exact ⟨a,b,ha,hb⟩

theorem simple_iff (hq : IsPrimitiveRoot q r) (hr : 0 < r) (e : X*Y=q • (Y*X))
    (ux : IsUnit X) (uy : IsUnit Y) : SimplePair X Y ↔ finrank K E = r := by
  constructor
  · intro h
    obtain ⟨_,b,_,hb⟩ := h.scalars hq e
    obtain ⟨a,ha⟩ := X.exists_eigenvalue
    obtain ⟨v,hv⟩ := ha.exists_hasEigenvector
    let f (i : Fin r) := (Y^i.val) v
    let P := span K (Set.range f)
    have mem (i : Fin r) : f i ∈ P := subset_span (Set.mem_range_self _)
    have z : f ⟨0,hr⟩ = v := by simp [f]
    have sx : P ≤ P.comap X := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      change X ((Y^i.val) v) ∈ P
      rw [← mul_apply_eq_comp,through e,LinearMap.smul_apply,mul_apply_eq_comp,hv.apply_eq_smul,map_smul]
      exact P.smul_mem _ (P.smul_mem _ (mem i))
    have sy : P ≤ P.comap Y := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      change Y ((Y^i.val) v) ∈ P
      rw [← mul_apply_eq_comp,← pow_succ']
      by_cases t : i.val+1 < r
      · exact mem ⟨_,t⟩
      rw [show i.val+1=r by omega,hb,LinearMap.smul_apply]
      exact P.smul_mem _ (z ▸ mem ⟨0,hr⟩)
    have top := h P sx sy (fun hp => hv.2 (by
      have t := mem ⟨0,hr⟩; rwa [hp,mem_bot,z] at t))
    have le := finrank_range_le_card (R := K) f
    change finrank K (span K (Set.range f)) ≤ _ at le
    rw [show span K (Set.range f) = ⊤ from top,finrank_top,Fintype.card_fin] at le
    exact le_antisymm le (Nat.le_of_dvd finrank_pos (order_dvd_dim hq e ux uy))
  · intro dim P sx sy ne
    have rel : (X.restrict sx : Module.End K P)*Y.restrict sy =
        q • (Y.restrict sy * X.restrict sx) :=
      LinearMap.ext fun v => Subtype.ext (DFunLike.congr_fun e v.val)
    have d := order_dvd_dim hq rel (restrict_unit sx ux) (restrict_unit sy uy)
    have pos : 0 < finrank K P := finrank_pos_iff.mpr (nontrivial_iff_ne_bot.mpr ne)
    exact eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (dim ▸ Nat.le_of_dvd pos d))

variable [CharZero K] [NeZero r]
theorem clock_simple (hq : IsPrimitiveRoot q r) (e : X*Y=q • (Y*X))
    (ux : IsUnit X) (uy : IsUnit Y) (s : SimplePair X Y)
    {a b : K} (ha : X^r = a^r • 1) (hb : Y^r = b^r • 1) :
    ∃ B : Basis (Fin r) K E, ∀ i, X (B i) = (a*q^i.val) • B i ∧ Y (B i) = b • B (i+1) := by
  have hr := NeZero.pos r
  have na : a ≠ 0 := fun h => (ux.pow r).ne_zero (by rw [ha,h,zero_pow hr.ne',zero_smul])
  have nb : b ≠ 0 := fun h => (uy.pow r).ne_zero (by rw [hb,h,zero_pow hr.ne',zero_smul])
  let D := a⁻¹ • X
  let S := b⁻¹ • Y
  have hd : D^r = 1 := by simp [D,smul_pow,ha,inv_smul_smul₀ (pow_ne_zero r na)]
  have hs : S^r = 1 := by simp [S,smul_pow,hb,inv_smul_smul₀ (pow_ne_zero r nb)]
  have rel : D*S=q • (S*D) := by
    simp only [D,S,smul_mul_assoc,mul_smul_comm,e]; module
  let J := LinearEquiv.ofBijective _ (clock_basis hq hr hd hs rel)
  have dim := J.finrank_eq
  rw [Module.finrank_pi_fintype,(simple_iff hq hr e ux uy).mp s] at dim
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at dim
  have pos : 0 < finrank K (D.eigenspace 1) := Nat.pos_of_ne_zero fun h => by
    rw [h,mul_zero] at dim; omega
  let : Nontrivial (D.eigenspace 1) := finrank_pos_iff.mp pos
  obtain ⟨w,hw⟩ := exists_ne (0 : D.eigenspace 1)
  let f (i : Fin r) := (S^i.val) w.val
  have eig (i : Fin r) : D (f i) = q^i.val • f i := by
    have t := Module.End.mem_eigenspace_iff.mp w.property
    rw [one_smul] at t
    unfold f
    rw [← mul_apply_eq_comp,through rel,LinearMap.smul_apply,mul_apply_eq_comp,t]
  have us : IsUnit S := (isUnit_pow_iff hr.ne').mp (hs.symm ▸ isUnit_one : IsUnit (S^r))
  have li : LinearIndependent K f := by
    apply D.eigenvectors_linearIndependent' (fun i : Fin r => q^i.val)
      (fun i j h => Fin.ext (hq.pow_inj i.isLt j.isLt h))
    intro i
    refine ⟨Module.End.mem_eigenspace_iff.mpr (eig i),fun h => hw (Subtype.ext ?_)⟩
    exact ((Module.End.isUnit_iff _).mp (us.pow i.val)).1 (by rw [Submodule.coe_zero,map_zero]; exact h)
  have top := eq_top_of_finrank_eq (S := span K (Set.range f))
    (by rw [finrank_span_eq_card li,Fintype.card_fin,(simple_iff hq hr e ux uy).mp s])
  refine ⟨Basis.mk li top.ge,fun i => ?_⟩
  simp only [Basis.mk_apply]
  have step : S^(i+1 : Fin r).val = S^(i.val+1) := by
    cases r with
    | zero => exact Fin.elim0 i
    | succ n =>
      rw [Fin.val_add_one]
      split
      · subst i; rw [pow_zero,Fin.val_last,hs]
      · rfl
  constructor
  · rw [show X = a • D from (smul_inv_smul₀ na X).symm,LinearMap.smul_apply,eig,smul_smul]
  · rw [show Y = b • S from (smul_inv_smul₀ nb Y).symm,LinearMap.smul_apply]
    unfold f
    rw [step,pow_succ',mul_apply_eq_comp]

theorem simple_similarity (hq : IsPrimitiveRoot q r) (e : X*Y=q • (Y*X))
    (ux : IsUnit X) (uy : IsUnit Y) (s : SimplePair X Y)
    {X' Y' : Module.End K E} (e' : X'*Y'=q • (Y'*X'))
    (ux' : IsUnit X') (uy' : IsUnit Y') (s' : SimplePair X' Y') :
    (∃ J : E ≃ₗ[K] E, LinearEquiv.conjAlgEquiv K J X = X' ∧
      LinearEquiv.conjAlgEquiv K J Y = Y') ↔ X^r = X'^r ∧ Y^r = Y'^r := by
  obtain ⟨a,b,ha,hb⟩ := s.scalars hq e
  constructor
  · rintro ⟨J,rfl,rfl⟩
    rw [← map_pow,← map_pow,ha,hb,map_smul,map_smul,map_one]
    exact ⟨rfl,rfl⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨u,rfl⟩ := IsAlgClosed.exists_pow_nat_eq a (NeZero.pos r)
    obtain ⟨v,rfl⟩ := IsAlgClosed.exists_pow_nat_eq b (NeZero.pos r)
    obtain ⟨B,h⟩ := clock_simple hq e ux uy s ha hb
    obtain ⟨C,t⟩ := clock_simple hq e' ux' uy' s' (hx.symm.trans ha) (hy.symm.trans hb)
    let J := B.equiv C (Equiv.refl _)
    have ij (i) : J (B i) = C i := Basis.equiv_apply ..
    have ji (i) : J.symm (C i) = B i := by rw [← ij,J.symm_apply_apply]
    refine ⟨J,C.ext fun i => ?_,C.ext fun i => ?_⟩
    · change J (X (J.symm (C i))) = X' (C i)
      rw [ji,(h i).1,map_smul,ij,(t i).1]
    · change J (Y (J.symm (C i))) = Y' (C i)
      rw [ji,(h i).2,map_smul,ij,(t i).2]

end QuantumPowers
