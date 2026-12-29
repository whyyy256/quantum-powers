module
public import QuantumPowers.Multiparameter
@[expose] public section
namespace QuantumPowers
open Module Submodule Matrix
variable {p : ℕ} [Fact p.Prime] {q : ℂ} {I : Type} [Fintype I] [DecidableEq I]
local notation "F" => ZMod p
local notation "V" => (I → ZMod p)
variable {A : Type*} [Ring A] [Algebra ℂ A]

theorem phase_flip (hq : IsPrimitiveRoot q p) {a : F} {x y : A}
    (h : x*y=phase q a • (y*x)) : y*x=phase q (-a) • (x*y) := by
  rw [h,smul_smul,← phase_add hq,neg_add_cancel]
  simp [phase]

theorem lift_words (hq : IsPrimitiveRoot q p) (U : I → A) (hu : ∀ i, IsUnit (U i)) (x : V) :
    ∃ W : A, IsUnit W ∧ ∀ (y : A) (g : V →ₗ[F] F),
      (∀ i, U i * y = phase q (g (Pi.single i 1)) • (y*U i)) →
      W*y = phase q (g x) • (y*W) := by
  let b := Pi.basisFun F I
  have ind (s : Finset I) :
      ∃ W : A, IsUnit W ∧ ∀ (y : A) (g : V →ₗ[F] F),
      (∀ i, U i * y = phase q (g (Pi.single i 1)) • (y*U i)) →
      W*y = phase q (g (∑ i ∈ s, x i • b i)) • (y*W) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,isUnit_one,by simp [phase]⟩
    | @insert i s hi ih =>
      obtain ⟨w,hw,t⟩ := ih
      refine ⟨U i ^ (x i).val*w,((hu i).pow _).mul hw,?_⟩
      intro y g h
      have pow (a d : F) : phase q (a*d) = phase q d ^ a.val := by
        have l := pow_mod_orderOf q (a.val*d.val)
        rw [← hq.eq_orderOf] at l
        rw [phase,ZMod.val_mul,l,mul_comm,pow_mul]; rfl
      rw [Finset.sum_insert hi,map_add,map_smul,smul_eq_mul,phase_add hq,pow,
        mul_assoc,t y g h,mul_smul_comm,← mul_assoc,across (h i),smul_mul_assoc,
        smul_smul,mul_comm (phase q _),mul_assoc]
      simp [b]
  have t := ind Finset.univ
  have eq : ∑ i, x i • b i = x := b.sum_repr x
  rwa [eq] at t

variable {B : (I → ZMod p) →ₗ[ZMod p] (I → ZMod p) →ₗ[ZMod p] ZMod p}

theorem generators_iff (hq : IsPrimitiveRoot q p) (n : ℕ) :
    Representation q B n ↔ ∃ U : I → Matrix (Fin n) (Fin n) ℂ, (∀ i, IsUnit (U i)) ∧
      ∀ i j, U i*U j = phase q (B (Pi.single i 1) (Pi.single j 1)) • (U j*U i) := by
  constructor
  · rintro ⟨E,ag,md,fd,T,dim,u,h⟩
    let f := LinearMap.toMatrixAlgEquiv (finBasisOfFinrankEq ℂ E dim)
    refine ⟨fun i => f (T (Pi.single i 1)),fun i => (u _).map f,?_⟩
    intro i j
    rw [← map_mul,h,map_smul,map_mul]
  · rintro ⟨U,u,h⟩
    choose W unit t using lift_words hq U u
    let f : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin n → ℂ) := Matrix.toLinAlgEquiv'
    refine ⟨Fin n → ℂ,inferInstance,inferInstance,inferInstance,fun x => f (W x),by simp,
      fun x => (unit x).map f,?_⟩
    intro x y
    have eq : W x*W y = phase q (B x y) • (W y*W x) := by
      apply t x _ (B.flip y)
      intro i
      have a := t y (U i) (-B (Pi.single i 1)) (fun j => phase_flip hq (h i j))
      simpa using phase_flip hq a
    rw [← map_mul,eq,map_smul,map_mul]

def Admits (q : ℂ) (H : Matrix I I F) (n : ℕ) :=
  ∃ U : I → Matrix (Fin n) (Fin n) ℂ, (∀ i, IsUnit (U i)) ∧
    ∀ i j, U i * U j = q^(H i j).val • (U j * U i)

theorem theorem5 (hq : IsPrimitiveRoot q p) (H : Matrix I I F)
    (sk : ∀ i j, H i j = -H j i) (diag : ∀ i, H i i = 0) (n : ℕ) :
    Even (finrank F H.mulVecLin.range) ∧
    (Admits q H n ↔ p^(finrank F H.mulVecLin.range/2) ∣ n) := by
  let B : V →ₗ[F] V →ₗ[F] F := Matrix.toBilin' H
  let b (i : I) : V := Pi.single i 1
  have entry (i j : I) : B (b i) (b j) = H i j := by
    simp [B,b]
  have skew (x y : V) : B x y = -B y x := by
    simp only [B,Matrix.toBilin'_apply,← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [sk j i]; ring
  have alt (x : V) : B x x = 0 := by
    have ind (s : Finset I) : B (∑ i ∈ s, x i • b i) (∑ i ∈ s, x i • b i) = 0 := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi,map_add B,LinearMap.add_apply,map_add,map_add,ih,add_zero,
            skew (∑ j ∈ s, x j • b j),map_smul B,LinearMap.smul_apply,map_smul,entry,diag,
            smul_zero,smul_zero,zero_add,add_neg_cancel]
    have e : ∑ i, x i • b i = x := by funext j; simp [b,Finset.sum_apply,Pi.single_apply]
    simpa only [e] using ind Finset.univ
  have ker : B.ker = H.mulVecLin.ker := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    constructor
    · intro h
      funext i
      have z := skew (b i) x
      rw [h,LinearMap.zero_apply,neg_zero] at z
      unfold B at z
      rw [Matrix.toBilin'_apply'] at z
      simpa [b] using z
    · intro h
      apply LinearMap.ext
      intro y
      rw [skew]
      unfold B
      rw [Matrix.toBilin'_apply',LinearMap.zero_apply]
      rw [show H.mulVec x = 0 from h,dotProduct_zero,neg_zero]
  have rank : finrank F B.range = finrank F H.mulVecLin.range := by
    have s := B.finrank_range_add_finrank_ker
    rw [ker] at s
    exact Nat.add_right_cancel (s.trans H.mulVecLin.finrank_range_add_finrank_ker.symm)
  rw [← rank,← representation_iff hq B alt, generators_iff hq n]
  refine ⟨alternating_rank B alt,?_⟩
  unfold Admits phase
  unfold b at entry
  simp_rw [entry]

def AntiFamily (k n : ℕ) :=
  ∃ U : Fin k → Matrix (Fin n) (Fin n) ℂ, (∀ i, IsUnit (U i)) ∧
    ∀ i j, i ≠ j → U i*U j = -(U j*U i)

theorem anti_iff (k n : ℕ) : AntiFamily k n ↔ 2^(k/2) ∣ n := by
  let H : Matrix (Fin k) (Fin k) (ZMod 2) := Matrix.of (fun i j => if i=j then 0 else 1)
  have diag (i) : H i i = 0 := by simp [H]
  have skew (i j) : H i j = -H j i := by
    by_cases e : i = j
    · simp [e,diag]
    · simp [H,e,Ne.symm e]
  have rt : IsPrimitiveRoot (-1:ℂ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)
  obtain ⟨even,h⟩ := theorem5 rt H skew diag n
  have le : H.mulVecLin.ker ≤ (ZMod 2) ∙ (fun _ : Fin k => (1:ZMod 2)) := by
    intro x hx
    have zero : H.mulVec x = 0 := hx
    refine mem_span_singleton.mpr ⟨∑ j, x j,?_⟩
    funext i
    change (∑ j, x j)*1 = x i
    have e : (∑ j, x j) = H.mulVec x i + x i := by
      have z : (∑ j : Fin k, if i=j then x j else 0) = x i := by simp
      rw [← z]
      simp only [Matrix.mulVec,dotProduct,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases a : i = j <;> simp [H,a]
    rw [mul_one,e,zero,Pi.zero_apply,zero_add]
  have b := (finrank_mono le).trans (finrank_span_le_card ({fun _ : Fin k => (1:ZMod 2)} : Set (Fin k → ZMod 2)))
  simp at b
  have d := H.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi] at d
  obtain ⟨m,hm⟩ := even
  rw [show finrank (ZMod 2) H.mulVecLin.range / 2 = k/2 by simp at d; omega] at h
  rw [← h]
  constructor
  · rintro ⟨U,u,t⟩
    refine ⟨U,u,fun i j => ?_⟩
    by_cases a : i = j
    · simp [a,diag]
    · simpa [H,a,show (1:ZMod 2).val=1 by decide] using t i j a
  · rintro ⟨U,u,t⟩
    exact ⟨U,u,fun i j a => by simpa [H,a,show (1:ZMod 2).val=1 by decide] using t i j⟩

theorem anti_max (ν m : ℕ) (odd : Odd m) :
    IsGreatest {k | AntiFamily k (2^ν*m)} (2*ν+1) := by
  constructor
  · exact (anti_iff ..).mpr (by rw [show (2*ν+1)/2=ν by omega]; exact dvd_mul_right _ _)
  · intro k h
    have d := (anti_iff ..).mp h
    by_contra! gt
    have z := dvd_trans (pow_dvd_pow (2:ℕ) (by omega : ν+1 ≤ k/2)) d
    rw [pow_succ,mul_dvd_mul_iff_left (by positivity : (2:ℕ)^ν ≠ 0)] at z
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr z)
end QuantumPowers
