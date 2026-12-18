module

public import QuantumPowers.Detection

@[expose] public section

/-! Pure powers of a uniform quantum family, including singular elements. -/
namespace QuantumPowers
open Module Submodule
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
variable {q : K} {r : ℕ} {y : A} {U V W : Submodule K A}

theorem line_pow (y : A) (i : ℕ) : (K ∙ y)^i = K ∙ (y^i) := by
  induction i with
  | zero => rw [pow_zero, pow_zero, one_eq_span]
  | succ i ih => rw [pow_succ, ih, span_mul_span, Set.singleton_mul_singleton, pow_succ]

theorem line_mul_le (y : A) (i : ℕ) :
    (K ∙ y)^i * W ≤ U ↔ ∀ x ∈ W, y^i*x ∈ U := by
  rw [line_pow, Submodule.mul_le]
  constructor
  · exact fun h => h _ (subset_span (by simp))
  · intro h z hz x hx
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hz
    rw [smul_mul_assoc]
    exact U.smul_mem _ (h x hx)

theorem sup_expand {Y : Submodule K A} (hc : Commute Y W) (n : ℕ) :
    (Y ⊔ W)^n ≤ U ↔ ∀ i j : ℕ, i+j=n → Y^i*W^j ≤ U := by
  constructor
  · rintro h i j rfl
    refine le_trans ?_ h
    rw [pow_add]
    exact mul_le_mul' (pow_le_pow_left le_sup_left _) (pow_le_pow_left le_sup_right _)
  · induction n generalizing U with
    | zero =>
      intro h
      simpa using h 0 0 rfl
    | succ n ih =>
      intro h
      rw [pow_succ', Submodule.sup_mul]
      have aux (B : Submodule K A)
          (hh : ∀ i j : ℕ, i+j=n → B*(Y^i*W^j) ≤ U) : B*(Y ⊔ W)^n ≤ U := by
        rw [Submodule.mul_le]
        intro z hz
        have he : (Y ⊔ W)^n ≤ U.comap (LinearMap.mulLeft K z) := by
          apply ih
          exact fun i j hij x hx => Submodule.mul_le.mp (hh i j hij) _ hz _ hx
        exact fun _ hx => he hx
      apply sup_le
      · apply aux
        intro i j hij
        rw [← mul_assoc, ← pow_succ']
        exact h _ _ (by omega)
      · apply aux
        intro i j hij
        rw [← mul_assoc, (hc.pow_left i).symm.eq, mul_assoc, ← pow_succ']
        exact h _ _ (by omega)

theorem line_comm (hne : q ≠ 0) (e : ∀ x ∈ W, x*y = q • (y*x)) :
    Commute (K ∙ y) W := by
  change (K ∙ y)*W = W*(K ∙ y)
  apply le_antisymm
  · apply Submodule.mul_le.mpr
    intro u hu x hx
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hu
    rw [smul_mul_assoc]
    apply smul_mem
    apply (smul_mem_iff _ hne).mp
    rw [← e x hx]
    exact mul_mem_mul hx (subset_span (by simp))
  · apply Submodule.mul_le.mpr
    intro x hx u hu
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hu
    rw [mul_smul_comm, e x hx]
    exact smul_mem _ _ (smul_mem _ _ (mul_mem_mul (subset_span (by simp)) hx))

theorem pure_join [CharZero K] (hq : IsPrimitiveRoot q r) (hr : 0 < r)
    (e : ∀ x ∈ W, x*y = q • (y*x)) (a b : ℕ) (hb : b < r) :
    pure ((K ∙ y) ⊔ W) (r*a+b) ≤ U ↔
    ∀ i j k l : ℕ, i+j=a → k+l=b →
      (K ∙ y)^(r*i+k) * pure W (r*j+l) ≤ U := by
  have h0 := hq.ne_zero hr.ne'
  constructor
  · intro h i j k l hij hkl
    rw [line_mul_le]
    change pure W (r*j+l) ≤ U.comap (LinearMap.mulLeft K (y^(r*i+k)))
    apply span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change y^(r*i+k)*x^(r*j+l) ∈ U
    have sub : pure (plane K x y) (r*a+b) ≤ U := by
      refine le_trans (span_mono (Set.image_mono ?_)) h
      change plane K x y ≤ (K ∙ y) ⊔ W
      rw [plane, span_insert]
      exact sup_le (le_sup_of_le_right ((span_singleton_le_iff_mem ..).mpr hx)) le_sup_left
    rw [pure_span h0 (e x hx)] at sub
    have nz := (support_iff hq hr (r*a+b) (r*j+l)).mpr (by
      rw [Nat.mul_add_div hr, Nat.mul_add_div hr, Nat.mul_add_mod, Nat.mul_add_mod,
          Nat.div_eq_of_lt hb, Nat.div_eq_of_lt (by omega : l < r), Nat.mod_eq_of_lt hb,
          Nat.mod_eq_of_lt (by omega : l < r)]
      omega)
    have ht := sub (subset_span ⟨_,nz,rfl⟩)
    rw [term, show r*a+b-(r*j+l)=r*i+k by rw [← hij, ← hkl, Nat.mul_add]; omega] at ht
    exact (smul_mem_iff _ (inv_ne_zero (top h0 _))).mp ht
  · intro h
    apply span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨v,hv,x,hx,rfl⟩ := mem_sup.mp hz
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hv
    have sub : pure (plane K x y) (r*a+b) ≤ U := by
      rw [pure_span h0 (e x hx)]
      apply span_le.mpr
      rintro _ ⟨n,hn,rfl⟩
      have he := (support_iff hq hr _ _).mp hn
      rw [Nat.mul_add_div hr, Nat.div_eq_of_lt hb, Nat.add_zero, Nat.mul_add_mod,
          Nat.mod_eq_of_lt hb] at he
      have hh := h (a-n/r) (n/r) (b-n%r) (n%r) (by omega) (by omega)
      rw [line_mul_le, Nat.div_add_mod] at hh
      have eq : r*a+b-n=r*(a-n/r)+(b-n%r) := by
        rw [Nat.mul_sub]
        have := Nat.div_add_mod n r
        have := Nat.mul_le_mul_left r he.1
        omega
      rw [term,eq]
      exact smul_mem _ _ (hh _ (subset_span ⟨x,hx,rfl⟩))
    exact sub (subset_span ⟨_,mem_span_pair.mpr ⟨1,c,by rw [one_smul,add_comm]⟩,rfl⟩)

theorem expand_left {Y : Submodule K A} (hc : Commute Y W) (n : ℕ) :
    (Y ⊔ W)^n * V ≤ U ↔ ∀ i j : ℕ, i+j=n → Y^i*W^j*V ≤ U := by
  constructor
  · intro h i j hij
    exact le_trans (mul_le_mul' ((sup_expand hc n).mp le_rfl i j hij) le_rfl) h
  · intro h
    apply Submodule.mul_le.mpr
    intro z hz x hx
    have sub : (Y ⊔ W)^n ≤ U.comap (LinearMap.mulRight K x) := by
      apply (sup_expand hc n).mpr
      exact fun i j hij u hu => Submodule.mul_le.mp (h i j hij) u hu x hx
    exact sub hz

theorem expand_right {Y : Submodule K A} (hc : Commute Y W) (n : ℕ) :
    V * (Y ⊔ W)^n ≤ U ↔ ∀ i j : ℕ, i+j=n → V*(Y^i*W^j) ≤ U := by
  constructor
  · intro h i j hij
    exact le_trans (mul_le_mul' le_rfl ((sup_expand hc n).mp le_rfl i j hij)) h
  · intro h
    apply Submodule.mul_le.mpr
    intro z hz x hx
    have sub : (Y ⊔ W)^n ≤ U.comap (LinearMap.mulLeft K z) := by
      apply (sup_expand hc n).mpr
      exact fun i j hij u hu => Submodule.mul_le.mp (h i j hij) z hz u hu
    exact sub hx

noncomputable def gens (K : Type*) [Field K] [Algebra K A] : List A → Submodule K A
  | [] => ⊥
  | y::xs => (K ∙ y) ⊔ gens K xs

def family (q : K) (xs : List A) := xs.Pairwise (fun y x => x*y = q • (y*x))

theorem gen_rel {xs : List A} (e : ∀ x ∈ xs, x*y = q • (y*x)) :
    ∀ x ∈ gens K xs, x*y = q • (y*x) := by
  induction xs with
  | nil => simp [gens]
  | cons z xs ih =>
    intro x hx
    rw [gens] at hx
    obtain ⟨v,hv,u,hu,rfl⟩ := mem_sup.mp hx
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hv
    rw [add_mul,smul_mul_assoc,e z (by simp),ih (fun a ha => e a (by simp [ha])) u hu,
      mul_add,mul_smul_comm,smul_add,smul_comm c q]

theorem centers_le (xs : List A) (r : ℕ) :
    gens K (xs.map (·^r)) ≤ gens K xs ^ r := by
  induction xs with
  | nil => simp [gens]
  | cons y xs ih =>
    rw [List.map_cons,gens,gens]
    apply sup_le
    · rw [span_singleton_le_iff_mem]
      exact pow_mem_pow _ (mem_sup_left (subset_span (by simp))) _
    · exact ih.trans (pow_le_pow_left le_sup_right _)

theorem pure_many [CharZero K] (hq : IsPrimitiveRoot q r) (hr : 0 < r)
    {xs : List A} (hx : family q xs) (a b : ℕ) (hb : b < r) :
    pure (gens K xs) (r*a+b) = gens K (xs.map (·^r)) ^ a * gens K xs ^ b := by
  induction xs generalizing a b with
  | nil =>
    simp only [gens, List.map_nil]
    by_cases ha : a = 0
    · subst a
      simp only [mul_zero,zero_add,pow_zero,one_mul]
      apply le_antisymm (pure_le _ _)
      cases b with
      | zero =>
        rw [pow_zero, Submodule.one_le]
        exact subset_span ⟨0,zero_mem _,pow_zero _⟩
      | succ b => simp [pow_succ]
    · have ne : r*a+b ≠ 0 := Nat.ne_of_gt (Nat.add_pos_left (Nat.mul_pos hr (Nat.pos_of_ne_zero ha)) _)
      apply le_antisymm
      · refine (pure_le _ _).trans ?_
        obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero ne
        rw [hn,pow_succ]
        simp
      · cases a with
        | zero => contradiction
        | succ n => simp [pow_succ]
  | cons y xs ih =>
    obtain ⟨he,hxs⟩ := List.pairwise_cons.mp hx
    have hc := line_comm (hq.ne_zero hr.ne') (gen_rel he)
    have hd : Commute (K ∙ y) (gens K (xs.map (·^r))) := by
      apply line_comm (q := (1:K)) one_ne_zero
      apply gen_rel
      intro z hz
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      rw [across (he x hx), hq.pow_eq_one]
    rw [gens, List.map_cons, gens, ← line_pow]
    apply le_antisymm
    · rw [pure_join hq hr (gen_rel he) a b hb]
      intro i j k l hij hkl
      rw [ih hxs j l (by omega), pow_add, pow_mul, mul_assoc, ← mul_assoc _ (_^j),
        (hd.pow_left k |>.pow_right j).eq, mul_assoc, ← mul_assoc]
      exact mul_le_mul' ((sup_expand (hd.pow_left r) a).mp le_rfl i j hij)
        ((sup_expand hc b).mp le_rfl k l hkl)
    · rw [expand_left (hd.pow_left r)]
      intro i j hij
      rw [expand_right hc]
      intro k l hkl
      have h := (pure_join hq hr (gen_rel he) a b hb).mp le_rfl i j k l hij hkl
      rw [ih hxs j l (by omega), pow_add, pow_mul, mul_assoc, ← mul_assoc _ (_^j),
        (hd.pow_left k |>.pow_right j).eq, mul_assoc, ← mul_assoc] at h
      exact h
end QuantumPowers
