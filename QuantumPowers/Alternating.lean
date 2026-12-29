module
public import QuantumPowers.Blocks
@[expose] public section
namespace QuantumPowers
open Module Submodule
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
local notation "Form" => V →ₗ[F] V →ₗ[F] F

theorem remove_plane (B : Form) (alt : ∀ x, B x x = 0) (u v : V) (pair : B u v = 1) :
    ∃ (C : Form) (proj : V →ₗ[F] V) (a b : V →ₗ[F] F),
      (∀ x, C x x = 0) ∧ finrank F C.range + 2 = finrank F B.range ∧
      (∀ x, B u (proj x) = 0 ∧ B v (proj x) = 0) ∧
      (∀ x y, C x y = B (proj x) (proj y)) ∧
      ∀ x y, B x y = C x y + (a x*b y - a y*b x) := by
  have skew (x y : V) : B x y = -B y x := by
    have h := alt (x+y)
    simp only [map_add,LinearMap.add_apply,alt,zero_add,add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  let a : V →ₗ[F] F := - B v
  let b := B u
  let P := (LinearMap.id : V →ₗ[F] V) - a.smulRight u - b.smulRight v
  have pe (x : V) : P x = x + B v x • u - B u x • v := by simp [P,a,b]
  have uv : B v u = -1 := (skew v u).trans (by rw [pair])
  have orth (x : V) : B u (P x) = 0 ∧ B v (P x) = 0 := by simp [pe,alt,pair,uv]
  let C : Form := B.comp P
  have rel (x y : V) : C x y = B (P x) (P y) := by
    have l : B (P x) u = 0 := by rw [skew,(orth x).1,neg_zero]
    have t : B (P x) v = 0 := by rw [skew,(orth x).2,neg_zero]
    change B (P x) y = _
    rw [pe y,map_sub,map_add,map_smul,map_smul,l,t,smul_zero,smul_zero,add_zero,sub_zero]
  refine ⟨C,P,a,b,fun x => (rel x x).trans (alt _),?_,orth,rel,?_⟩
  · let L := a.prod b
    let T := L.domRestrict C.ker
    have sur : Function.Surjective T := by
      rintro ⟨c,d⟩
      have eq : P (c • u+d • v) = 0 := by
        rw [pe]
        simp [alt,uv,pair]
      have h : c • u+d • v ∈ C.ker := by rw [LinearMap.mem_ker]; simp [C,eq]
      refine ⟨⟨_,h⟩,?_⟩
      change (a (c • u+d • v),b (c • u+d • v)) = _
      simp [a,b,pair,uv,alt]
    have ker : T.ker.map C.ker.subtype = B.ker := by
      ext x
      constructor
      · rintro ⟨w,hw,rfl⟩
        have eq : (a w.val,b w.val) = (0,0) := hw
        have i : P w.val = w.val := by simp [P,show a w.val = 0 from congrArg Prod.fst eq,show b w.val = 0 from congrArg Prod.snd eq]
        have h : B (P w.val) = 0 := w.property
        rwa [i] at h
      · intro h
        have z (y : V) : B y x = 0 := by rw [skew,show B x = 0 from h]; simp
        have hx : x ∈ C.ker := by
          rw [LinearMap.mem_ker]
          change B (P x) = 0
          simpa [pe,z] using (show B x = 0 from h)
        exact ⟨⟨x,hx⟩,show (a x,b x) = (0,0) by simp [a,b,z],rfl⟩
    have h := T.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_prod,finrank_self,
        ← finrank_map_subtype_eq C.ker,ker] at h
    have := B.finrank_range_add_finrank_ker
    have := C.finrank_range_add_finrank_ker
    omega
  · intro x y
    change B x y = B (P x) y + _
    simp [pe,a,b]
    ring

theorem alternating_rank (B : Form) (alt : ∀ x, B x x = 0) :
    Even (finrank F B.range) := by
  by_cases h : B = 0
  · subst B; rw [LinearMap.range_zero,finrank_bot]; exact ⟨0,rfl⟩
  obtain ⟨u,v,n⟩ : ∃ u v, B u v ≠ 0 := by
    by_contra! z
    exact h (LinearMap.ext fun u => LinearMap.ext fun v => z u v)
  obtain ⟨C,_,_,_,a,d,_⟩ := remove_plane B alt u ((B u v)⁻¹ • v) (by simp [n])
  rw [← d]
  exact (alternating_rank C a).add (by decide)
termination_by finrank F B.range
decreasing_by omega
end QuantumPowers
