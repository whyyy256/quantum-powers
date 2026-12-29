module
public import QuantumPowers.Grading
public import QuantumPowers.Stable
@[expose] public section
namespace QuantumPowers
open Module Submodule
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
variable {q : K} {x y : A}
noncomputable section
def derived (L : Submodule K A) : ℕ → Submodule K A
  | 0 => L
  | n+1 => commSpace (derived L n)

def SolvablePair (K : Type*) [Field K] [Algebra K A] (x y : A) :=
  ∃ L : Submodule K A, ClosedBrackets L ∧ x ∈ L ∧ y ∈ L ∧ ∃ n, derived L n = ⊥

theorem comm_mono {L M : Submodule K A} (h : L ≤ M) : commSpace L ≤ commSpace M :=
  span_mono (by rintro _ ⟨a,i,b,j,rfl⟩; exact ⟨a,h i,b,h j,rfl⟩)

theorem comm_le {L : Submodule K A} (cl : ClosedBrackets L) : commSpace L ≤ L := by
  apply span_le.mpr
  rintro _ ⟨a,i,b,j,rfl⟩
  exact cl a i b j

theorem derived_le {L : Submodule K A} (cl : ClosedBrackets L) (i : ℕ) :
    derived L i ≤ L := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact (comm_mono ih).trans (comm_le cl)

theorem all_products (e : x*y=q • (y*x)) (h0 : q ≠ 0) (hn : ¬IsNilpotent (y*x))
    (a b : ℕ) : ¬IsNilpotent (y^b*x^a) := by
  rintro ⟨n,h⟩
  have aux (i : ℕ) : ∃ c : K, c ≠ 0 ∧ (y^b*x^a)^i = c • (y^(b*i)*x^(a*i)) := by
    induction i with
    | zero => exact ⟨1,one_ne_zero,by simp⟩
    | succ i ih =>
      obtain ⟨c,hc,z⟩ := ih
      exact ⟨_,mul_ne_zero hc (pow_ne_zero (a*i*b) h0),by
        rw [pow_succ,z,smul_mul_assoc,normal_mul e,smul_smul,Nat.mul_succ,Nat.mul_succ]⟩
  obtain ⟨c,hc,z⟩ := aux n
  exact (smul_ne_zero hc (product_ne e hn _ _)) (z.symm.trans h)

theorem solvable_nil (e : x*y=q • (y*x)) (h0 : q ≠ 0) (h1 : q ≠ 1)
    (s : SolvablePair K x y) : IsNilpotent (x*y-y*x) := by
  obtain ⟨L,cl,hx,hy,n,hn⟩ := s
  by_contra bad
  have ny : ¬IsNilpotent (y*x) := fun h => bad (by
    rw [e,show q • (y*x)-y*x = (q-1) • (y*x) by module]; exact h.smul _)
  have aux (i : ℕ) : ∃ u ∈ derived L i, ∃ v ∈ derived L i, u*v=q • (v*u) ∧ ¬IsNilpotent (v*u) := by
    induction i with
    | zero => exact ⟨x,hx,y,hy,e,ny⟩
    | succ i ih =>
      obtain ⟨u,hu,v,hv,rel,nv⟩ := ih
      let D := derived L i
      have dc : commSpace D ≤ D := by
        clear hu hv
        unfold D
        clear hn
        induction i with
        | zero => exact comm_le cl
        | succ i ih => exact comm_mono ih
      have step (z : A) (hz : z ∈ D) (eq : u*z=q • (z*u)) : z*u ∈ commSpace D := by
        apply (smul_mem_iff _ (sub_ne_zero.mpr h1)).mp
        exact subset_span ⟨u,hu,z,hz,by rw [eq,sub_smul,one_smul]⟩
      have t := step v hv rel
      have l : u*(v*u) = q • (v*u*u) := by rw [← mul_assoc,rel,smul_mul_assoc]
      refine ⟨_,step _ (dc t) l,_,t,?_,?_⟩
      · rw [mul_assoc,l,mul_smul_comm,mul_assoc]
      · have z := all_products rel h0 nv 3 2
        have he : v*u*(v*u*u) = q • (v^2*u^3) := by
          rw [mul_assoc,← mul_assoc u,l,smul_mul_assoc,mul_smul_comm]
          simp [pow_succ,mul_assoc]
        rw [he]; exact not_nil_scale h0 z
  obtain ⟨u,hu,v,hv,_,nv⟩ := aux n
  rw [hn,mem_bot] at hu
  exact nv (by rw [hu,mul_zero]; exact IsNilpotent.zero)

variable {E : Type*} [AddCommGroup E] [Module K E] {X Y : Module.End K E}

theorem Flag.solvable (flag : Flag X Y ⊤) : SolvablePair K X Y := by
  let B := Algebra.adjoin K ({X,Y} : Set (Module.End K E))
  let L := B.toSubmodule
  have cl : ClosedBrackets L := fun a i b j => B.sub_mem (B.mul_mem i j) (B.mul_mem j i)
  have aux {U : Submodule K E} (f : Flag X Y U) :
      ∃ n : ℕ, ∀ a ∈ derived L (n+1), ∀ v ∈ U, a v = 0 := by
    induction f with
    | start => exact ⟨0,by simp⟩
    | @step U f v hv a b hx hy ih =>
      obtain ⟨n,kill⟩ := ih
      obtain ⟨sx,sy⟩ := f.stable
      have act (T : Module.End K E) (ht : T ∈ B) :
          U ≤ U.comap T ∧ ∃ c : K, T v - c • v ∈ U := by
        induction ht using Algebra.adjoin_induction with
        | mem z h =>
          rcases (show z = X ∨ z = Y by simpa using h) with rfl|rfl
          · exact ⟨sx,a,hx⟩
          · exact ⟨sy,b,hy⟩
        | algebraMap c =>
          rw [Algebra.algebraMap_eq_smul_one]
          exact ⟨fun _ h => U.smul_mem c h,c,by simp⟩
        | add S T _ _ i j =>
          obtain ⟨p,c,hc⟩ := i
          obtain ⟨t,d,hd⟩ := j
          refine ⟨fun _ h => U.add_mem (p h) (t h),c+d,?_⟩
          rw [LinearMap.add_apply,add_smul,add_sub_add_comm]
          exact U.add_mem hc hd
        | mul S T _ _ i j =>
          obtain ⟨p,c,hc⟩ := i
          obtain ⟨t,d,hd⟩ := j
          refine ⟨fun _ h => p (t h),d*c,?_⟩
          have h : S (T v - d • v) ∈ U := p hd
          simpa [map_sub,map_smul,smul_sub,smul_smul] using U.add_mem h (U.smul_mem d hc)
      have lower (T : Module.End K E) (ht : T ∈ derived L (n+1)) : T v ∈ U := by
        have h : T ∈ commSpace L := comm_mono (derived_le cl n) ht
        clear ht
        induction h using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨S,i,T,j,rfl⟩ := hz
          obtain ⟨p,c,hc⟩ := act S i
          obtain ⟨t,d,hd⟩ := act T j
          have s : S (T v - d • v) ∈ U := p hd
          have w : T (S v - c • v) ∈ U := t hc
          have h₁ : S (T v) - (d*c) • v ∈ U := by
            simpa [map_sub,map_smul,smul_sub,smul_smul] using U.add_mem s (U.smul_mem d hc)
          have h₂ : T (S v) - (c*d) • v ∈ U := by
            simpa [map_sub,map_smul,smul_sub,smul_smul] using U.add_mem w (U.smul_mem c hd)
          rw [mul_comm] at h₂
          simpa using U.sub_mem h₁ h₂
        | zero => simp
        | add _ _ _ _ i j => exact U.add_mem i j
        | smul c _ _ i => exact U.smul_mem c i
      refine ⟨n+1,?_⟩
      intro T ht w hw
      rw [derived] at ht
      induction ht using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨S,i,T,j,rfl⟩ := hz
        obtain ⟨u,hu,w,hw₂,rfl⟩ := mem_sup.mp hw
        obtain ⟨t,rfl⟩ := mem_span_singleton.mp hw₂
        simp only [LinearMap.sub_apply,mul_apply_eq_comp,map_add,map_smul,kill S i u hu,
          kill T j u hu,map_zero,kill S i _ (lower T j),kill T j _ (lower S i),smul_zero,
          add_zero,sub_self]
      | zero => simp
      | add _ _ _ _ i j => simp [i,j]
      | smul _ _ _ i => simp [i]
  obtain ⟨n,h⟩ := aux flag
  exact ⟨L,cl,Algebra.subset_adjoin (by simp),Algebra.subset_adjoin (by simp),n+1,
    le_bot_iff.mp (fun t ht => LinearMap.ext fun v => h t ht v trivial)⟩

theorem solvable_iff [FiniteDimensional K E] [IsAlgClosed K]
    (h0 : q ≠ 0) (h1 : q ≠ 1) (e : X*Y = q • (Y*X)) :
    SolvablePair K X Y ↔ IsNilpotent (X*Y-Y*X) :=
  ⟨solvable_nil e h0 h1,fun h => ((triangular_iff h0 h1 e).mpr h).solvable⟩

end
end QuantumPowers
