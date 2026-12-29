module
public import QuantumPowers.Roots
public import QuantumPowers.Stable
@[expose] public section
namespace QuantumPowers
open Module Submodule
variable {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
variable {q : K} {r : ℕ} {D S : Module.End K E}

theorem cyclic_sum {M : Type*} [AddCommGroup M] (f : ℕ → M) (h : f r = f 0) :
    ∑ i ∈ Finset.range r, f (i+1) = ∑ i ∈ Finset.range r, f i := by
  rw [← sub_eq_zero,← Finset.sum_sub_distrib,Finset.sum_range_sub,h,sub_self]

noncomputable def fourier (r : ℕ) (D : Module.End K E) (a : K) :=
  ∑ i ∈ Finset.range r, a⁻¹^i • D^i

omit [CharZero K] in
theorem fourier_eigen (hd : D^r = 1) {a : K} (ha : a^r = 1) (na : a ≠ 0) (v : E) :
    D (fourier r D a v) = a • fourier r D a v := by
  have z : (a⁻¹^r) • D^r = (a⁻¹^0) • D^0 := by simp [hd,inv_pow,ha]
  have rel : D * fourier r D a = a • fourier r D a := by
    unfold fourier
    rw [Finset.mul_sum,← cyclic_sum (fun i => a⁻¹^i • D^i) z,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm,pow_succ' (a⁻¹),pow_succ' D,smul_smul,← mul_assoc,
      mul_inv_cancel₀ na,one_mul]
  exact DFunLike.congr_fun rel v

omit [CharZero K] in
theorem fourier_sum (hq : IsPrimitiveRoot q r) (hr : 0 < r) (D : Module.End K E) :
    ∑ i : Fin r, fourier r D (q^i.val) = (r:K) • (1 : Module.End K E) := by
  unfold fourier
  rw [Finset.sum_comm,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hr)]
  · simp only [pow_zero,one_smul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]
  intro j hj hn
  have g := hq.inv.pow_ne_one_of_pos_of_lt hn (Finset.mem_range.mp hj)
  have z : ∑ i ∈ Finset.range r, (q⁻¹^j)^i = 0 := by
    apply (mul_eq_zero.mp (show (∑ i ∈ Finset.range r, (q⁻¹^j)^i)*(q⁻¹^j-1) = 0 by
      rw [geom_sum_mul,← pow_mul,mul_comm,pow_mul,hq.inv.pow_eq_one,one_pow,sub_self])).resolve_right
    exact sub_ne_zero.mpr g
  rw [← Finset.sum_smul]
  have eq (i : Fin r) : (q^i.val)⁻¹^j = (q⁻¹^j)^i.val := by
    rw [← inv_pow,← pow_mul,mul_comm,pow_mul]
  simp_rw [eq]
  rw [Fin.sum_univ_eq_sum_range (fun i => (q⁻¹^j)^i),z,zero_smul]

noncomputable def assemble (D S : Module.End K E) (r : ℕ) :
    (Fin r → D.eigenspace 1) →ₗ[K] E where
  toFun v := ∑ i, (S^i.val) (v i).val
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum]

theorem clock_basis (hq : IsPrimitiveRoot q r) (hr : 0 < r) (hd : D^r = 1) (hs : S^r = 1)
    (e : D*S = q • (S*D)) : Function.Bijective (assemble D S r) := by
  have ns := hq.ne_zero hr.ne'
  have back (i : Fin r) (v : E) : (S^(r-i.val)) ((S^i.val) v) = v := by
    rw [← mul_apply_eq_comp,← pow_add,Nat.sub_add_cancel i.isLt.le,hs]; rfl
  constructor
  · rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    let w (i : Fin r) := (S^i.val) (v i).val
    have zero : ∑ i, w i = 0 := hv
    have mem (i : Fin r) : w i ∈ D.eigenspace (q^i.val) := by
      apply Module.End.mem_eigenspace_iff.mpr
      have t := DFunLike.congr_fun (through e i.val) (v i).val
      simpa [w,mul_apply_eq_comp,Module.End.mem_eigenspace_iff.mp (v i).property] using t
    have inj : Function.Injective (fun i : Fin r => q^i.val) :=
      fun i j h => Fin.ext (hq.pow_inj i.isLt j.isLt h)
    funext i
    have dis := iSupIndep_def.mp (D.eigenspaces_iSupIndep.comp inj) i
    have z : w i = 0 := by
      apply Submodule.disjoint_def.mp dis _ (mem i)
      rw [← Finset.add_sum_erase _ w (Finset.mem_univ i)] at zero
      rw [eq_neg_of_add_eq_zero_left zero]
      exact neg_mem (sum_mem (fun j hj => Submodule.mem_iSup_of_mem j
        (Submodule.mem_iSup_of_mem (Finset.mem_erase.mp hj).1 (mem j))))
    apply Subtype.ext
    rw [← back i (v i).val,show (S^i.val) (v i).val = 0 from z,map_zero]; rfl
  · intro v
    have nr : (r:K) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    let z := (r:K)⁻¹ • v
    let w (i : Fin r) := fourier r D (q^i.val) z
    have mem (i : Fin r) : (S^(r-i.val)) (w i) ∈ D.eigenspace 1 := by
      have eq : (q^i.val)^r = 1 := by rw [← pow_mul,mul_comm,pow_mul,hq.pow_eq_one,one_pow]
      have eig : D (w i) = q^i.val • w i := fourier_eigen hd eq (pow_ne_zero _ ns) _
      apply Module.End.mem_eigenspace_iff.mpr
      rw [← mul_apply_eq_comp,through e,LinearMap.smul_apply,mul_apply_eq_comp,eig,map_smul,
        smul_smul,← pow_add,Nat.sub_add_cancel i.isLt.le,hq.pow_eq_one]
    refine ⟨fun i => ⟨_,mem i⟩,?_⟩
    change ∑ i : Fin r, (S^i.val) ((S^(r-i.val)) (w i)) = v
    have t (i : Fin r) : (S^i.val) ((S^(r-i.val)) (w i)) = w i := by
      rw [← mul_apply_eq_comp,← pow_add,Nat.add_sub_of_le i.isLt.le,hs]; rfl
    simp_rw [t]
    unfold w
    rw [← LinearMap.sum_apply,fourier_sum hq hr,LinearMap.smul_apply]
    exact smul_inv_smul₀ nr v
end QuantumPowers
