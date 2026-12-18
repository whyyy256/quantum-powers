module

public import QuantumPowers.Recognition

@[expose] public section

/-! All quantum bases in a plane of order above two. -/
namespace QuantumPowers
open Module Submodule
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
variable {p q : K} {r : ℕ} {x y u v : A}

/-- The two generator lines are intrinsic, up to interchanging them. -/
theorem parameter_rigidity (hq : IsPrimitiveRoot q r) (hr : 2 < r)
    (e : x*y = q • (y*x)) (hn : ¬IsNilpotent (x*y-y*x))
    (h : plane K x y = plane K u v) (ep : u*v = p • (v*u)) :
    (p = q ∧ (K ∙ u) = (K ∙ x) ∧ (K ∙ v) = (K ∙ y)) ∨
    (p = q⁻¹ ∧ (K ∙ u) = (K ∙ y) ∧ (K ∙ v) = (K ∙ x)) := by
  have nn := transfer (a := u) (b := v) (K := K) (x := x) (y := y)
    (by rw [← h]; exact subset_span (by simp))
    (by rw [← h]; exact subset_span (by simp)) hn
  have ne : p ≠ 1 := by
    intro he
    rw [he,one_smul] at ep
    exact nn (by rw [ep,sub_self]; exact IsNilpotent.zero)
  have ny : ¬ IsNilpotent (y*x) := by
    intro bad
    apply hn
    rw [e,show q • (y*x)-y*x = (q-1) • (y*x) by module]
    exact bad.smul _
  have li := independent_words e ny 2 (fun i j hij =>
    Fin.ext (hq.pow_inj (by omega : i.val < r) (by omega : j.val < r) hij))
  have hu : u ∈ plane K x y := by rw [h]; exact subset_span (by simp)
  have hv : v ∈ plane K x y := by rw [h]; exact subset_span (by simp)
  obtain ⟨a,b,rfl⟩ := mem_span_pair.mp hu
  obtain ⟨c,d,rfl⟩ := mem_span_pair.mp hv
  have det : a*d-b*c ≠ 0 := by
    intro he
    rw [bracket_expansion,he,zero_smul] at nn
    exact nn IsNilpotent.zero
  let g : Fin 3 → K := ![(1-p)*(b*d), (q-p)*(a*d)+(1-p*q)*(b*c), (1-p)*(a*c)]
  have sum : ∑ i : Fin 3, g i • (y^(2-i.val)*x^i.val) = 0 := by
    rw [Fin.sum_univ_three]
    change ((1-p)*(b*d)) • (y^2*x^0) + ((q-p)*(a*d)+(1-p*q)*(b*c)) • (y^1*x^1) +
      ((1-p)*(a*c)) • (y^0*x^2) = 0
    rw [← sub_eq_zero] at ep
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,e] at ep
    simp only [pow_zero,pow_one,pow_two,mul_one,one_mul]
    exact Eq.trans (by module) ep
  have vanish := Fintype.linearIndependent_iff.mp li g sum
  have bd : b*d=0 := (mul_eq_zero.mp (show (1-p)*(b*d)=0 from vanish 0)).resolve_left
    (sub_ne_zero.mpr ne.symm)
  have ac : a*c=0 := (mul_eq_zero.mp (show (1-p)*(a*c)=0 from vanish 2)).resolve_left
    (sub_ne_zero.mpr ne.symm)
  have mid : (q-p)*(a*d)+(1-p*q)*(b*c)=0 := vanish 1
  have line (w : A) (s : K) (hs : s ≠ 0) : K ∙ (s • w) = K ∙ w := by
    apply le_antisymm
    · exact (span_singleton_le_iff_mem ..).mpr (smul_mem _ _ (mem_span_singleton_self _))
    · exact (span_singleton_le_iff_mem ..).mpr ((smul_mem_iff _ hs).mp (mem_span_singleton_self _))
  by_cases ha : a = 0
  · rw [ha,zero_mul,zero_sub,neg_ne_zero] at det
    have hb := left_ne_zero_of_mul det
    have hc := right_ne_zero_of_mul det
    have hd := (mul_eq_zero.mp bd).resolve_left hb
    rw [ha,zero_mul,mul_zero,zero_add] at mid
    have pq := sub_eq_zero.mp ((mul_eq_zero.mp mid).resolve_right det)
    right
    rw [ha,hd,zero_smul,zero_smul,zero_add,add_zero]
    exact ⟨(eq_inv_of_mul_eq_one_left pq.symm),line _ _ hb,line _ _ hc⟩
  · have hc := (mul_eq_zero.mp ac).resolve_left ha
    rw [hc,mul_zero,sub_zero] at det
    have hd := right_ne_zero_of_mul det
    have hb := (mul_eq_zero.mp bd).resolve_right hd
    rw [hc,mul_zero,mul_zero,add_zero] at mid
    left
    rw [hb,hc,zero_smul,zero_smul,add_zero,zero_add]
    exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp mid).resolve_right det)).symm,line _ _ ha,line _ _ hd⟩

end QuantumPowers

