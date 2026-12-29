module
public import QuantumPowers.Relation
public import QuantumPowers.Pairs
@[expose] public section
namespace QuantumPowers
open Matrix Module Submodule
namespace Boundary
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
noncomputable def x : M := !![2,0;0,1]
noncomputable def y : M := !![0,1;0,0]
noncomputable def V := plane ℂ x y

theorem products : x*y = (2:ℂ) • y ∧ y*x = y ∧ y*y = 0 := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [x,y,Matrix.mul_apply,Fin.sum_univ_two]

theorem boundaryA :
    x*y-y*x ≠ 0 ∧ (x*y-y*x)^2 = 0 ∧ pure V 2 = V^2 ∧
    ∀ u v : M, V = plane ℂ u v → ∀ q : ℂ, u*v=q • (v*u) → q=2 ∨ q=2⁻¹ := by
  obtain ⟨xy,yx,yy⟩ := products
  have e : x*y=(2:ℂ) • (y*x) := by rw [yx,xy]
  have eq : x*y-y*x = y := by rw [xy,yx]; module
  have ny : y ≠ 0 := fun h => by
    have t := congrArg (fun z : M => z 0 1) h
    simp [y] at t
  refine ⟨by rwa [eq],by rw [eq,pow_two,yy],?_,?_⟩
  · apply le_antisymm (pure_le _ _)
    have a : x ∈ V := subset_span (by simp)
    have b : y ∈ V := subset_span (by simp)
    have z : x^2 ∈ pure V 2 := subset_span ⟨x,a,rfl⟩
    have t : (x+y)^2 ∈ pure V 2 := subset_span ⟨_,V.add_mem a b,rfl⟩
    have l : y ∈ pure V 2 := by
      apply (smul_mem_iff _ (by norm_num : (3:ℂ) ≠ 0)).mp
      convert (pure V 2).sub_mem t z using 1
      rw [pow_two,add_mul,mul_add,mul_add,xy,yx,yy,pow_two]
      module
    unfold V
    rw [term_span (by norm_num : (2:ℂ) ≠ 0) e]
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> simp [pow_two,yy,yx] <;> first | exact l | simpa [pow_two,V] using z
  · intro u v h q t
    have au : u ∈ V := by rw [h]; exact subset_span (by simp)
    have bv : v ∈ V := by rw [h]; exact subset_span (by simp)
    have nz : u*v-v*u ≠ 0 := by
      intro zero
      have mem : x*y-y*x ∈ brackets V := subset_span
        ⟨x,subset_span (by simp),y,subset_span (by simp),rfl⟩
      rw [h] at mem
      have bad := bracket_line mem
      rw [zero,span_singleton_eq_bot.mpr rfl,mem_bot,eq] at bad
      exact ny bad
    have nq : q ≠ 1 := by rintro rfl; rw [one_smul] at t; exact nz (sub_eq_zero.mpr t)
    obtain ⟨a,b,rfl⟩ := mem_span_pair.mp au
    obtain ⟨c,d,rfl⟩ := mem_span_pair.mp bv
    rw [bracket_expansion] at nz
    have det : a*d-b*c ≠ 0 := fun h => nz (by rw [h,zero_smul])
    have diag := congrArg (fun z : M => z 1 1) t
    have off := congrArg (fun z : M => z 0 1) t
    simp [x,y,Matrix.mul_apply,Fin.sum_univ_two] at diag off
    have ac : a*c=0 := by
      apply (mul_eq_zero.mp (show (1-q)*(a*c)=0 by linear_combination diag)).resolve_left
      exact sub_ne_zero.mpr nq.symm
    rcases mul_eq_zero.mp ac with ha|hc
    · right
      rw [ha,zero_mul,zero_sub,neg_ne_zero] at det
      apply eq_inv_of_mul_eq_one_left
      apply mul_right_cancel₀ det
      rw [ha] at off
      linear_combination -off
    · left
      rw [hc,mul_zero,sub_zero] at det
      apply mul_right_cancel₀ det
      rw [hc] at off
      linear_combination -off

local notation "N" => Matrix (Fin 3) (Fin 3) ℂ
noncomputable def shift (a : ℂ) : N := !![0,1,0;0,0,a;0,0,0]
noncomputable def topRight : N := !![0,0,1;0,0,0;0,0,0]

theorem boundaryB (a q : ℂ) :
    let u := shift a
    let v := topRight
    u*v = q • (v*u) ∧ u^3=0 ∧ v^2=0 ∧
    plane ℂ u v ^ 2 = ℂ ∙ (a • v) ∧ pure (plane ℂ u v) 2 = ℂ ∙ (a • v) := by
  let u := shift a
  let v := topRight
  have prod : u*v=0 ∧ v*u=0 ∧ v*v=0 ∧ u*u=a • v := by
    refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [u,v,shift,topRight,Matrix.mul_apply,Fin.sum_univ_three]
  obtain ⟨x,y,z,w⟩ := prod
  have e : u*v=(1:ℂ) • (v*u) := by rw [x,y,smul_zero]
  have le : plane ℂ u v ^ 2 ≤ ℂ ∙ (a • v) := by
    rw [term_span one_ne_zero e]
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> simp [pow_two,z,y,w]
  have sub : ℂ ∙ (a • v) ≤ pure (plane ℂ u v) 2 := by
    rw [span_singleton_le_iff_mem]
    exact subset_span ⟨u,subset_span (by simp),by change u^2 = _; rw [pow_two,w]⟩
  have l := pure_le (plane ℂ u v) 2
  exact ⟨by change u*v=_; rw [x,y,smul_zero],
    show u^3=0 by rw [pow_succ,pow_two,w,smul_mul_assoc,y,smul_zero],
    show v^2=0 by rw [pow_two,z],le_antisymm le (sub.trans l),le_antisymm (l.trans le) sub⟩

local notation "Q" => Matrix (Fin 4) (Fin 4) ℂ
noncomputable def jordan (a : ℂ) : Q :=
  !![1,a,0,0;0,1,0,0;0,0,-1,-a;0,0,0,-1]
noncomputable def swap : Q := !![0,0,1,0;0,0,0,1;1,0,0,0;0,1,0,0]

theorem same_charpoly (a : ℂ) : (jordan a).charpoly = (jordan 0).charpoly := by
  have up (c : ℂ) : (jordan c).IsUpperTriangular := by
    intro i j lt
    fin_cases i <;> fin_cases j <;> first | exact absurd lt (by decide) | simp [jordan]
  rw [charpoly_of_isUpperTriangular _ (up a),charpoly_of_isUpperTriangular _ (up 0)]
  exact Finset.prod_congr rfl (fun i _ => by fin_cases i <;> simp [jordan])

theorem different_squares (a : ℂ) :
    let W := plane ℂ (jordan a) swap
    IsUnit (jordan a) ∧ IsUnit swap ∧ jordan a * swap = -(swap * jordan a) ∧
      finrank ℂ (pure W 2) = (if a = 0 then 1 else 2) ∧
      finrank ℂ ↥(W^2) = (if a = 0 then 2 else 3) := by
  have prod : jordan a * jordan (-a) = 1 ∧ swap * swap = 1 ∧
      jordan a * swap = -(swap * jordan a) := by
    refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [jordan,swap,Matrix.mul_apply,Fin.sum_univ_four]
  obtain ⟨x,y,e⟩ := prod
  have u := IsUnit.of_mul_eq_one _ x
  have v := IsUnit.of_mul_eq_one _ y
  refine ⟨u,v,e,?_⟩
  have eq : (v.unit⁻¹).val = swap := by
    apply v.mul_right_inj.mp
    exact (Units.mul_inv v.unit).trans y.symm
  have t := squares u.unit v.unit (IsPrimitiveRoot.neg_one 0 (by decide))
    (by rw [neg_one_smul]; exact e)
  dsimp only [IsUnit.unit_spec] at t ⊢
  rw [eq,pow_two swap,y,mul_one] at t
  by_cases h : a = 0
  · have sc : ∃ c : ℂ, jordan a ^ 2 = c • (1:Q) := by
      rw [h,neg_zero] at x
      exact ⟨1,by rw [h,pow_two,x,one_smul]⟩
    rw [ite_eq_left h,ite_eq_left h]
    exact (t.resolve_right fun z => z.1 sc).2
  · have no : ¬∃ c : ℂ, jordan a ^ 2 = c • (1:Q) := by
      rintro ⟨c,hc⟩
      have z := congrArg (fun z : Q => z 0 1) hc
      simp [pow_two,Matrix.mul_apply,Fin.sum_univ_four,jordan] at z
      exact h z
    rw [ite_eq_right h,ite_eq_right h]
    exact (t.resolve_left fun z => no z.1).2

end Boundary
end QuantumPowers
