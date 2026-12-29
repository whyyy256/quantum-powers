module
public import QuantumPowers.Alternating
public import Mathlib.Algebra.Field.ZMod
@[expose] public section
namespace QuantumPowers
open Module Submodule
variable {p : ℕ} [Fact p.Prime] {q : ℂ}
local notation "F" => ZMod p
variable {V : Type} [AddCommGroup V] [Module (ZMod p) V]
local notation "Form" => V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p

def phase (q : ℂ) (a : F) := q^a.val

theorem phase_add (hq : IsPrimitiveRoot q p) (a b : F) :
    phase q (a+b) = phase q a * phase q b := by
  unfold phase
  rw [ZMod.val_add,← pow_add]
  have h := pow_mod_orderOf q (a.val+b.val)
  rw [← hq.eq_orderOf] at h
  exact h

def Representation (q : ℂ) (B : Form) (n : ℕ) :=
  ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℂ E) (_ : FiniteDimensional ℂ E)
    (T : V → Module.End ℂ E), finrank ℂ E = n ∧ (∀ x, IsUnit (T x)) ∧
    ∀ x y, T x * T y = phase q (B x y) • (T y * T x)

variable {B C : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p} {n : ℕ}

theorem remove_factor (hq : IsPrimitiveRoot q p) (u v : V) (pair : B u v = 1)
    (P : V →ₗ[F] V) (orth : ∀ x, B u (P x) = 0 ∧ B v (P x) = 0)
    (proj : ∀ x y, C x y = B (P x) (P y))
    (rep : Representation q B n) : ∃ m, n = p*m ∧ Representation q C m := by
  obtain ⟨E,ag,md,fd,T,dim,unit,rel⟩ := rep
  have hr := NeZero.pos p
  let : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  have eq : T u*T v = q • (T v*T u) := by simpa [pair,phase,ZMod.val_one] using rel u v
  obtain ⟨D,S,U,W,hd,hs,e,mu,_,_,_,_,_,_,hu,_⟩ := normalize_pair hq hr eq (unit u) (unit v)
  have st (x : V) : ∀ w ∈ D.eigenspace 1, T (P x) w ∈ D.eigenspace 1 := by
    apply preserve_fixed
    have a : Commute (T u) (T (P x)) := by
      simpa [Commute,SemiconjBy,(orth x).1,phase] using rel u (P x)
    have t := a.symm.mul_right (commute_poly (a.pow_left p) mu).symm.units_inv_right
    rwa [hu,mul_assoc,Units.mul_inv,mul_one] at t
  let J := LinearEquiv.ofBijective _ (clock_basis hq hr hd hs e)
  refine ⟨finrank ℂ (D.eigenspace 1),?_,D.eigenspace 1,inferInstance,inferInstance,inferInstance,
    fun x => (T (P x)).restrict (st x),rfl,fun x => restrict_unit _ (unit _),?_⟩
  · rw [← dim,← J.finrank_eq,Module.finrank_pi_fintype]; simp
  · intro x y
    rw [proj]
    exact LinearMap.ext fun w => Subtype.ext (DFunLike.congr_fun (rel _ _) w.val)

noncomputable def enlarge {E : Type} [AddCommGroup E] [Module ℂ E]
    (q : ℂ) (a b : F) (T : Module.End ℂ E) : Module.End ℂ (F → E) where
  toFun w i := phase q (a*i) • T (w (i-b))
  map_add' _ _ := by funext; simp [smul_add]
  map_smul' c w := by funext; simp [smul_comm c]

theorem add_factor (hq : IsPrimitiveRoot q p) (a b : V →ₗ[F] F)
    (split : ∀ x y, B x y = C x y + (a x*b y-a y*b x))
    (rep : Representation q C n) : Representation q B (p*n) := by
  obtain ⟨E,ag,md,fd,T,dim,unit,rel⟩ := rep
  refine ⟨F → E,inferInstance,inferInstance,inferInstance,
    fun x => enlarge q (a x) (b x) (T x),by simp [finrank_pi_fintype,ZMod.card,dim],?_,?_⟩
  · intro x
    apply (Module.End.isUnit_iff _).mpr
    suffices i : Function.Injective (enlarge q (a x) (b x) (T x)) from
      ⟨i,LinearMap.surjective_of_injective i⟩
    intro f g eq
    funext j
    have h := congrFun eq (j+b x)
    simp only [enlarge,LinearMap.coe_mk,AddHom.coe_mk,add_sub_cancel_right] at h
    exact ((Module.End.isUnit_iff _).mp (unit x)).1 (smul_right_injective E
      (pow_ne_zero _ (hq.ne_zero (NeZero.ne p))) h)
  · intro x y
    apply LinearMap.ext
    intro w
    funext j
    have t := DFunLike.congr_fun (rel x y) (w (j-b y-b x))
    simp only [mul_apply_eq_comp,LinearMap.smul_apply] at t
    simp only [mul_apply_eq_comp,enlarge,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,
      Pi.smul_apply,map_smul,sub_right_comm j (b x) (b y),t,smul_smul,← phase_add hq,split]
    ring_nf

theorem representation_iff [FiniteDimensional (ZMod p) V] (hq : IsPrimitiveRoot q p)
    (B : Form) (alt : ∀ x, B x x = 0) (n : ℕ) :
    Representation q B n ↔ p^(finrank F B.range / 2) ∣ n := by
  generalize dl : finrank F B.range = l
  induction l using Nat.strong_induction_on generalizing B n with
  | ind l ih =>
  subst l
  by_cases h : B = 0
  · subst B
    rw [LinearMap.range_zero,finrank_bot,Nat.zero_div,pow_zero]
    refine iff_of_true ?_ (one_dvd _)
    exact ⟨Fin n → ℂ,inferInstance,inferInstance,inferInstance,fun _ => 1,by simp,
      fun _ => isUnit_one,by simp [phase]⟩
  obtain ⟨u,v,z⟩ : ∃ u v, B u v ≠ 0 := by
    by_contra! bad
    exact h (LinearMap.ext fun x => LinearMap.ext fun y => bad x y)
  have pair : B u ((B u v)⁻¹ • v) = 1 := by simp [z]
  obtain ⟨C,P,a,b,ac,d,orth,proj,split⟩ := remove_plane B alt _ _ pair
  rw [← d,show (finrank F C.range + 2)/2 = finrank F C.range/2+1 by omega,pow_succ']
  constructor
  · intro rep
    obtain ⟨m,rfl,t⟩ := remove_factor hq _ _ pair P orth proj rep
    exact mul_dvd_mul_left _ ((ih _ (by omega : finrank F C.range < _) C ac m rfl).mp t)
  · rintro ⟨m,rfl⟩
    rw [mul_assoc]
    exact add_factor hq a b split ((ih _ (by omega : finrank F C.range < _) C ac _ rfl).mpr (dvd_mul_right _ _))

end QuantumPowers
