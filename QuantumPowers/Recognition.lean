module

public import QuantumPowers.Detection

@[expose] public section

/-! The intrinsic recognition criterion. -/
namespace QuantumPowers
open Submodule Module
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
variable {a b x y : A}

theorem bracket_expansion (u v w z : K) (a b : A) :
    (u • a + v • b)*(w • a + z • b) - (w • a + z • b)*(u • a + v • b) =
    (u*z-v*w) • (a*b-b*a) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  module

theorem transfer (hx : x ∈ plane K a b) (hy : y ∈ plane K a b)
    (hn : ¬ IsNilpotent (x*y-y*x)) : ¬ IsNilpotent (a*b-b*a) := by
  obtain ⟨u,v,rfl⟩ := mem_span_pair.mp hx
  obtain ⟨w,z,rfl⟩ := mem_span_pair.mp hy
  rw [bracket_expansion] at hn
  exact fun h => hn (h.smul _)

theorem same_plane (hx : x ∈ plane K a b) (hy : y ∈ plane K a b)
    (hn : ¬ IsNilpotent (x*y-y*x)) : plane K a b = plane K x y := by
  obtain ⟨u,v,rfl⟩ := mem_span_pair.mp hx
  obtain ⟨w,z,rfl⟩ := mem_span_pair.mp hy
  rw [bracket_expansion] at hn
  have h : u*z-v*w ≠ 0 := by
    intro e
    rw [e, zero_smul] at hn
    exact hn IsNilpotent.zero
  apply le_antisymm
  · apply span_le.mpr
    intro t ht
    apply (smul_mem_iff _ h).mp
    rcases Set.mem_insert_iff.mp ht with rfl|ht
    · exact mem_span_pair.mpr ⟨z,-v,by module⟩
    · obtain rfl := Set.mem_singleton_iff.mp ht
      exact mem_span_pair.mpr ⟨-w,u,by module⟩
  · apply span_le.mpr
    intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl|ht
    · exact hx
    · obtain rfl := Set.mem_singleton_iff.mp ht
      exact hy

theorem relation (eq : pure (plane K a b) 2 = plane K a b ^ 2) :
    ∃ u v w : K, a*b-b*a = u • a^2 + v • (a*b+b*a) + w • b^2 := by
  have ha : a ∈ plane K a b := subset_span (by simp)
  have hb : b ∈ plane K a b := subset_span (by simp)
  have h : a*b-b*a ∈ pure (plane K a b) 2 := by
    rw [eq, pow_two]
    exact sub_mem (mul_mem_mul ha hb) (mul_mem_mul hb ha)
  unfold pure at h
  generalize a*b-b*a = D at h ⊢
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨t,ht,rfl⟩ := hz
    obtain ⟨s,t,rfl⟩ := mem_span_pair.mp ht
    refine ⟨s^2,s*t,t^2,?_⟩
    simp only [pow_two, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    module
  | zero => exact ⟨0,0,0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,v,w,rfl⟩ := hx
    obtain ⟨u',v',w',rfl⟩ := hy
    exact ⟨u+u',v+v',w+w',by module⟩
  | smul c x _ hx =>
    obtain ⟨u,v,w,rfl⟩ := hx
    exact ⟨c*u,c*v,c*w,by module⟩

theorem nil_if_zero (h : x*y = 0) : IsNilpotent (x*y-y*x) := by
  refine ⟨2,?_⟩
  rw [h, zero_sub, neg_sq, pow_two, mul_assoc, ← mul_assoc x, h, zero_mul, mul_zero]

theorem not_nil_scale {c : K} (hc : c ≠ 0) (hn : ¬ IsNilpotent x) :
    ¬ IsNilpotent (c • x) := by
  intro h
  apply hn
  simpa only [inv_smul_smul₀ hc] using h.smul c⁻¹

variable [CharZero K] [FiniteDimensional K A]

theorem from_factors {c d : K} (hc : c ≠ 0) (hd : d ≠ 0)
    (hx : x ∈ plane K a b) (hy : y ∈ plane K a b) (hn : ¬ IsNilpotent (a*b-b*a))
    (hs : x*y+y*x = c • (a*b-b*a)) (ha : x*y-y*x = d • (a*b-b*a)) :
    ∃ x y : A, ∃ q : K, plane K a b = plane K x y ∧
      2 < orderOf q ∧ x*y = q • (y*x) := by
  have nt : ¬ IsNilpotent (x*y-y*x) := by rw [ha]; exact not_nil_scale hd hn
  have nxy : x*y ≠ 0 := fun h => nt (nil_if_zero h)
  have nyx : y*x ≠ 0 := by
    intro h
    apply nt
    rw [h, sub_zero]
    exact ⟨2, by rw [pow_two, mul_assoc, ← mul_assoc y, h, zero_mul, mul_zero]⟩
  have f : (c-d) • (x*y) = (c+d) • (y*x) := by
    have h : c • (x*y-y*x) = d • (x*y+y*x) := by rw [ha, hs]; module
    rw [← sub_eq_zero]
    calc
      _ = c • (x*y-y*x) - d • (x*y+y*x) := by module
      _ = 0 := sub_eq_zero.mpr h
  have cm : c-d ≠ 0 := by
    intro h
    rw [h, zero_smul] at f
    have p : c+d ≠ 0 := by rw [sub_eq_zero.mp h, ← two_mul]; exact mul_ne_zero two_ne_zero hd
    exact smul_ne_zero p nyx f.symm
  have cp : c+d ≠ 0 := by
    intro h
    rw [h, zero_smul] at f
    exact smul_ne_zero cm nxy f
  let q := (c+d)/(c-d)
  have e : x*y = q • (y*x) := by
    apply smul_right_injective A cm
    exact f.trans (by dsimp only [q]; rw [smul_smul, mul_div_cancel₀ _ cm])
  have nn : ¬ IsNilpotent (y*x) := by
    intro h
    apply nt
    rw [e, show q • (y*x)-y*x = (q-1) • (y*x) by module]
    exact h.smul _
  have pos := order_pos e nn (div_ne_zero cp cm)
  refine ⟨x,y,q,same_plane hx hy nt,?_,e⟩
  have root := IsPrimitiveRoot.orderOf q
  by_contra! bad
  rcases (show orderOf q = 1 ∨ orderOf q = 2 by omega) with h|h
  · have h1 := root.pow_eq_one
    rw [h, pow_one] at h1
    simp [h1] at e
    exact nt (by rw [e, sub_self]; exact IsNilpotent.zero)
  · rw [h] at root
    have h1 := root.eq_neg_one_of_two_right
    have z : x*y+y*x = 0 := by simp [e,h1]
    rw [hs] at z
    exact (not_nil_scale hc hn) (by rw [z]; exact IsNilpotent.zero)

theorem recognize (roots : ∀ c : K, ∃ s : K, s^2 = c)
    (hn : ¬ IsNilpotent (a*b-b*a))
    (eq : pure (plane K a b) 2 = plane K a b ^ 2) :
    ∃ x y : A, ∃ q : K, plane K a b = plane K x y ∧
      2 < orderOf q ∧ x*y = q • (y*x) := by
  obtain ⟨u,v,w,h⟩ := relation eq
  by_cases hu : u = 0
  · rw [hu, zero_smul, zero_add] at h
    by_cases hv : v = 0
    · rw [hv, zero_smul, zero_add] at h
      have hw : w ≠ 0 := by
        intro he
        rw [he, zero_smul] at h
        exact hn (by rw [h]; exact IsNilpotent.zero)
      have he : b*((-w⁻¹) • a) - ((-w⁻¹) • a)*b = b^2 := by
        calc
          _ = w⁻¹ • (a*b-b*a) := by rw [mul_smul_comm, smul_mul_assoc]; module
          _ = _ := by rw [h, inv_smul_smul₀ hw]
      exact (hn (by rw [h]; exact ((jordan_nil (K := K) he).pow_of_pos (by decide : 2 ≠ 0)).smul _)).elim
    · refine from_factors (x := b) (y := (2*v) • a + w • b)
        (two_ne_zero : (2:K) ≠ 0) (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hv))
        (subset_span (by simp)) (mem_span_pair.mpr ⟨_,_,rfl⟩) hn ?_ ?_
      · rw [h]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, pow_two]
        module
      · simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
        module
  obtain ⟨s,hs⟩ := roots (v^2-u*w)
  let x := u • a + (v+s) • b
  let y := u • a + (v-s) • b
  have symm : x*y+y*x = (2*u) • (a*b-b*a) := by
    calc
      _ = (2*u) • (a*b-b*a) + (2*(v^2-u*w-s^2)) • b^2 := by
        rw [h]
        simp only [x,y,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,pow_two]
        module
      _ = _ := by rw [hs, sub_self, mul_zero, zero_smul, add_zero]
  by_cases hz : s = 0
  · have he : x*b-b*x = u • (a*b-b*a) := by
      simp only [x,add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
      module
    have yx : y = x := by simp [x,y,hz]
    rw [yx, ← two_smul K, ← pow_two, mul_smul] at symm
    have he' : x*b-b*x = x^2 :=
      he.trans ((smul_right_injective A (two_ne_zero : (2:K) ≠ 0)) symm).symm
    apply False.elim
    apply not_nil_scale hu hn
    rw [← he, he']
    exact (jordan_nil (K := K) he').pow_of_pos (by decide)
  · refine from_factors (x := x) (y := y) (mul_ne_zero two_ne_zero hu)
      (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero hu) hz))
      (mem_span_pair.mpr ⟨_,_,rfl⟩) (mem_span_pair.mpr ⟨_,_,rfl⟩) hn symm ?_
    simp only [x,y,add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
    module

theorem criterion (roots : ∀ c : K, ∃ s : K, s^2 = c)
    (hn : ¬ IsNilpotent (a*b-b*a)) :
    pure (plane K a b) 2 = plane K a b ^ 2 ↔
    ∃ x y : A, ∃ q : K, plane K a b = plane K x y ∧
      2 < orderOf q ∧ x*y = q • (y*x) := by
  refine ⟨recognize roots hn, ?_⟩
  rintro ⟨x,y,q,he,hr,h⟩
  rw [he]
  exact below (IsPrimitiveRoot.orderOf q) h hr

end QuantumPowers
