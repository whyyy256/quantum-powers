module

public import QuantumPowers.Ranks

@[expose] public section

/-! Boundary columns in singular representations. -/
namespace QuantumPowers
open Module Submodule
variable {K A B : Type*} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]
variable {q : K} {r : ℕ}

theorem reverse_term (h0 : q ≠ 0) {x s : B} (e : s*x = q⁻¹ • (x*s))
    (m i : ℕ) (hi : i ≤ m) :
    ∃ c : Kˣ, term q x (x*s) m i = c.val • (x^m*s^(m-i)) := by
  have ex : (x*s)*x = q⁻¹ • (x*(x*s)) := by rw [mul_assoc,e,mul_smul_comm]
  have h := normalized (inv_ne_zero h0) e m (m-i) (by omega)
  rw [term,Nat.sub_sub_self hi] at h
  have nz := top (inv_ne_zero h0) (m-i)
  have eq := congrArg (fun v => (factors q⁻¹ (m-i)).coeff (m-i) • v) h
  rw [smul_inv_smul₀ nz] at eq
  refine ⟨Units.mk0 (((factors q i).coeff i)⁻¹ * ((q⁻¹)^(m-i))^i *
      (factors q⁻¹ (m-i)).coeff (m-i))
    (mul_ne_zero (mul_ne_zero (inv_ne_zero (top h0 i))
      (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero h0)))) nz), ?_⟩
  rw [term,through (across ex (m-i)) i,eq,smul_smul,smul_smul]
  rfl

theorem map_rank {P : Submodule K A} (f : A →ₗ[K] B) (hf : Function.Injective f) :
    finrank K (P.map f) = finrank K P := by
  have h := LinearMap.finrank_range_of_inj (f := f.comp P.subtype) (hf.comp P.subtype_injective)
  rwa [LinearMap.range_comp, P.range_subtype] at h

theorem boundary_rank [FiniteDimensional K A] [FiniteDimensional K B]
    (P : Submodule K A) {ι : Type*} [Fintype ι] (v : ι → A × B)
    (hi : LinearIndependent K ((LinearMap.snd K A B) ∘ v)) :
    finrank K ↥(P.map (LinearMap.inl K A B) ⊔ span K (Set.range v)) =
    finrank K P + Fintype.card ι := by
  let F := LinearMap.snd K A B
  let G := LinearMap.inl K A B
  have dis : Disjoint (P.map G) (span K (Set.range v)) := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨a,ha,rfl⟩ hv
    obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun K).mp hv
    have h : ∑ i, c i • (F ∘ v) i = 0 := by
      rw [show (∑ i, c i • (F ∘ v) i) = F (∑ i, c i • v i) by simp, hc]
      rfl
    have z := Fintype.linearIndependent_iff.mp hi c h
    rw [← hc]
    simp [z]
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (P.map G) (span K (Set.range v))
  rw [dis.eq_bot,finrank_bot,add_zero,finrank_span_eq_card (LinearIndependent.of_comp F hi),
      map_rank G LinearMap.inl_injective] at eq
  exact eq

theorem reflected (hr : 0 < r) {m i : ℕ} (hi : i ≤ m) (hs : i%r ≤ m%r) :
    (m-i)%r ≤ m%r := by
  have eq : m-i = r*(m/r-i/r)+(m%r-i%r) := by
    rw [Nat.mul_sub]
    have := Nat.div_add_mod i r
    have := Nat.div_add_mod m r
    have := Nat.mul_le_mul_left r (Nat.div_le_div_right (c := r) hi)
    omega
  rw [eq,Nat.mul_add_mod,Nat.mod_eq_of_lt (by have := Nat.mod_lt m hr; omega)]
  omega

theorem count_ends (hr : 0 < r) {m s : ℕ} (hs : s = r ∨ s = m%r+1) (v : ℕ) :
    slots r s (m+1-v) + slots r s (min (m+1) v) = slots r s (m+1) := by
  have le : s ≤ r := by have := Nat.mod_lt m hr; omega
  have rev (i : ℕ) (h : i ≤ m) (hi : i%r < s) : (m-i)%r < s := by
    rcases hs with rfl|rfl
    · exact Nat.mod_lt _ hr
    · exact Nat.lt_succ_of_le (reflected hr h (Nat.le_of_lt_succ hi))
  let S := (Finset.range (m+1)).filter (fun i => i%r<s)
  have left : (S.filter (fun i => i < m+1-v)) =
      (Finset.range (m+1-v)).filter (fun i => i%r<s) := by ext i; simp [S]; omega
  have right : (S.filter (fun i => ¬ i < m+1-v)).card =
      ((Finset.range (min (m+1) v)).filter (fun i => i%r<s)).card := by
    apply Finset.card_bij (fun i _ => m-i)
    · intro i hi
      simp [S] at hi ⊢
      have := rev i (by omega) (by omega)
      omega
    · intro i hi j hj h
      simp [S] at hi hj
      omega
    · intro i hi
      simp at hi
      refine ⟨m-i,?_,by omega⟩
      simp [S]
      have := rev i (by omega) (by omega)
      omega
  rw [← count_slots hr le,← count_slots hr le,← count_slots hr le,← left,← right]
  exact Finset.card_filter_add_card_filter_not _

theorem count_cut (hr : 0 < r) {m s : ℕ} (hs : s = r ∨ s = m%r+1) (d v : ℕ) :
    slots r s (min (m+1-v) d) + slots r s (min (m+1) v) =
      min (slots r s (m+1)) (slots r s d + slots r s v) := by
  have h := count_ends hr hs v
  have mono : Monotone (slots r s) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [slots_succ hr (show s ≤ r by have := Nat.mod_lt m hr; omega)]
    exact Nat.le_add_right _ _
  rw [mono.map_min,mono.map_min]
  rw [mono.map_min] at h
  omega

variable [FiniteDimensional K A] [FiniteDimensional K B]
variable {y t : A} {x z : B}

theorem filtered_blocks (hy : IsUnit y) (hx : IsUnit x) (hq : IsPrimitiveRoot q r)
    (hr : 0 < r) (e : t*y=q • (y*t)) (e' : z*x=q⁻¹ • (x*z)) (nil : z^deg K z = 0)
    (m s : ℕ) (hs : s=r ∨ s=m%r+1) :
    finrank K (span K {u | ∃ i, (i ≤ m ∧ i%r<s) ∧ term q (y*t,x) (y,x*z) m i = u}) =
      min (slots r s (m+1)) (slots r s (deg K t) + slots r s (deg K z)) := by
  classical
  have h0 := hq.ne_zero hr.ne'
  have le : s ≤ r := by have := Nat.mod_lt m hr; omega
  let v := deg K z
  let d := deg K t
  let n := m+1-v
  let S := (Finset.range (m+1)).filter fun i => i%r<s
  let R := S.filter fun i => ¬ i<n
  let P := span K {u | ∃ i, (i < n ∧ i%r<s) ∧ y^m*t^i = u}
  let w := term q (y*t,x) (y,x*z) m
  let b : R → A × B := fun i => w i.val
  have on_left (i : ℕ) (hi : i < n) : w i = (y^m*t^i,0) := by
    apply Prod.ext
    · exact normalized h0 e m i (by omega)
    · change term q x (x*z) m i = 0
      obtain ⟨a,ha⟩ := reverse_term h0 e' m i (by omega)
      rw [ha,pow_eq_zero_of_le (show deg K z ≤ m-i by change v ≤ m-i; omega) nil,
        mul_zero,smul_zero]
  have right (i : R) : i.val ≤ m ∧ m-i.val < v := by
    have hi := i.property
    simp [R,S,n] at hi
    omega
  have ind : LinearIndependent K (LinearMap.snd K A B ∘ b) := by
    let f : R → Fin (deg K z) := fun i => ⟨m-i.val,(right i).2⟩
    have inj : Function.Injective f := by
      intro i j eq
      have h : m-i.val = m-j.val := congrArg Fin.val eq
      have := right i
      have := right j
      exact Subtype.ext (by omega)
    have li := ((linearIndependent_pow (K := K) z).comp f inj).map' (LinearMap.mulLeft K (x^m))
      (LinearMap.ker_eq_bot.mpr fun _ _ h => (hx.pow m).mul_right_inj.mp h)
    choose c hc using fun i : R => reverse_term h0 e' m i.val (right i).1
    have eq : (LinearMap.snd K A B ∘ b) = c •
        ((LinearMap.mulLeft K (x^m)) ∘ ((fun i : Fin (deg K z) => z^i.val) ∘ f)) := by
      funext i
      exact hc i
    rw [eq]
    exact li.units_smul c
  have eq : {u | ∃ i, (i ≤ m ∧ i%r<s) ∧ w i = u} =
      (LinearMap.inl K A B '' {u | ∃ i, (i<n ∧ i%r<s) ∧ y^m*t^i=u}) ∪ Set.range b := by
    ext u
    constructor
    · rintro ⟨i,⟨hi,hs'⟩,rfl⟩
      by_cases h : i<n
      · exact Or.inl ⟨_,⟨i,⟨h,hs'⟩,rfl⟩,(on_left i h).symm⟩
      · exact Or.inr ⟨⟨i,by simp [R,S]; omega⟩,rfl⟩
    · rintro (⟨_,⟨i,⟨h,hi⟩,rfl⟩,rfl⟩ | ⟨i,rfl⟩)
      · exact ⟨i,⟨by omega,hi⟩,on_left i h⟩
      · exact ⟨i.val,⟨(right i).1,(Finset.mem_filter.mp
          (Finset.mem_filter.mp i.property).1).2⟩,rfl⟩
  have rp : finrank K P = slots r s (min n d) := by
    unfold P
    rw [rank_filter (IsIntegral.of_finite K t) hy hq hr e m
      (fun i => i<n ∧ i%r<s) (by intros; omega),← count_slots hr le]
    congr 1
    ext i
    simp [d]
    omega
  have rc : R.card = slots r s (min (m+1) v) := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (fun i => i<n)
    have left : (S.filter (fun i => i<n)) = (Finset.range n).filter (fun i => i%r<s) := by
      ext i
      simp [S,n]
      omega
    have all : S.card = slots r s (m+1) := count_slots hr le _
    rw [left,count_slots hr le,all] at h
    exact Nat.add_left_cancel (h.trans (count_ends hr hs v).symm)
  rw [eq,span_union,← Submodule.map_span,boundary_rank P b ind,rp,Fintype.card_coe,rc]
  exact count_cut hr hs d v

theorem nil_degree (K : Type*) [Field K] [Algebra K B] [FiniteDimensional K B]
    (h : IsNilpotent z) : z^deg K z = 0 := by
  obtain ⟨n,hn⟩ := h
  have dv := minpoly.dvd K z (p := Polynomial.X^n) (by simp [hn])
  obtain ⟨i,_,assoc⟩ := (dvd_prime_pow Polynomial.prime_X n).mp dv
  have eq := Polynomial.eq_of_monic_of_associated
    (minpoly.monic (IsIntegral.of_finite K z)) (Polynomial.monic_X_pow i) assoc
  have he := minpoly.aeval K z
  rw [deg,eq,Polynomial.natDegree_X_pow]
  simpa [eq] using he

theorem slots_all (hr : 0 < r) (n : ℕ) : slots r r n = n := by
  rw [slots,min_eq_right (Nat.mod_lt n hr).le,mul_comm,Nat.div_add_mod]

theorem split_formula [CharZero K] (hy : IsUnit y) (hx : IsUnit x) (hq : IsPrimitiveRoot q r)
    (hr : 0 < r) (e : t*y=q • (y*t)) (e' : z*x=q⁻¹ • (x*z)) (nil : IsNilpotent z)
    (m : ℕ) :
    let V := plane K (y*t,x) (y,x*z)
    let d := deg K t
    let v := deg K z
    finrank K ↥(V^m) = min (m+1) (d+v) ∧
    finrank K (pure V m) =
      min ((m%r+1)*(m/r+1)) (slots r (m%r+1) d + slots r (m%r+1) v) := by
  have h0 := hq.ne_zero hr.ne'
  have rel : (y*t,x)*(y,x*z) = q • ((y,x*z)*(y*t,x)) := by
    apply Prod.ext
    · change y*t*y = q • (y*(y*t))
      rw [mul_assoc,e,mul_smul_comm]
    · change x*(x*z) = q • (x*z*x)
      rw [mul_assoc x z,e',mul_smul_comm,smul_inv_smul₀ h0]
  have f := filtered_blocks hy hx hq hr e e' (nil_degree K nil) m
  dsimp only
  constructor
  · have w := f r (Or.inl rfl)
    have eq : {u | ∃ i, (i ≤ m ∧ i%r<r) ∧ term q (y*t,x) (y,x*z) m i = u} =
        {u | ∃ i ≤ m, term q (y*t,x) (y,x*z) m i = u} := by
      ext a
      exact exists_congr fun i => and_congr (and_iff_left (Nat.mod_lt i hr)) Iff.rfl
    rw [eq,slots_all hr,slots_all hr,slots_all hr] at w
    rw [word_span h0 rel]
    exact w
  · have p := f (m%r+1) (Or.inr rfl)
    have last : slots r (m%r+1) (m+1) = (m%r+1)*(m/r+1) := by
      rw [slots_succ hr (s := m%r+1) (Nat.mod_lt m hr),ite_eq_left (by omega),
        slots,min_eq_right (by omega : m%r ≤ m%r+1)]
      ring
    rw [last] at p
    rw [pure_span h0 rel]
    have supp (i : ℕ) : (factors q m).coeff i ≠ 0 ↔ i≤m ∧ i%r<m%r+1 := by
      constructor
      · intro hi
        exact ⟨le_of_not_gt fun h => hi (beyond h),
          Nat.lt_succ_of_le ((support_iff hq hr m i).mp hi).2⟩
      · rintro ⟨hi,hi'⟩
        exact (support_iff hq hr m i).mpr ⟨Nat.div_le_div_right hi,Nat.le_of_lt_succ hi'⟩
    have eq : {u | ∃ i, (factors q m).coeff i ≠ 0 ∧ term q (y*t,x) (y,x*z) m i = u} =
        {u | ∃ i, (i≤m ∧ i%r<m%r+1) ∧ term q (y*t,x) (y,x*z) m i = u} := by
      ext a
      exact exists_congr fun i => and_congr (supp i) Iff.rfl
    rw [eq]
    exact p

theorem all_powers_rank (t : A) :
    finrank K (span K (Set.range fun i : ℕ => t^i)) = deg K t := by
  have eq : span K (Set.range fun i : ℕ => t^i) =
      span K (Set.range fun i : Fin (deg K t) => t^i.val) := by
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact (IsIntegral.of_finite K t).mem_span_pow ⟨Polynomial.X^i,by simp⟩
    · apply span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨i.val,rfl⟩
  rw [eq,finrank_span_eq_card (linearIndependent_pow (K := K) t),Fintype.card_fin]

theorem degree_split (K : Type*) [Field K] [Algebra K A] [Algebra K B]
    [FiniteDimensional K A] [FiniteDimensional K B] (ht : IsUnit t) (hn : IsNilpotent z) :
    deg K (t,z) = deg K t + deg K z := by
  let u := deg K z
  let L := LinearMap.mulLeft K (t^u)
  let P := span K (Set.range fun i : ℕ => t^i)
  let v := fun i : Fin u => (t,z)^i.val
  have hi : LinearIndependent K (LinearMap.snd K A B ∘ v) := linearIndependent_pow z
  have eq : Set.range (fun i : ℕ => (t,z)^i) =
      LinearMap.inl K A B '' (L '' Set.range (fun i : ℕ => t^i)) ∪ Set.range v := by
    ext w
    constructor
    · rintro ⟨i,rfl⟩
      by_cases h : i < u
      · exact Or.inr ⟨⟨i,h⟩,rfl⟩
      · apply Or.inl
        refine ⟨_,⟨_,⟨i-u,rfl⟩,rfl⟩,?_⟩
        change (t^u*t^(i-u),0)=(t^i,z^i)
        rw [← pow_add,Nat.add_sub_of_le (by omega : u ≤ i),
          pow_eq_zero_of_le (show u ≤ i by omega) (nil_degree K hn)]
    · rintro (⟨_,⟨_,⟨i,rfl⟩,rfl⟩,rfl⟩|⟨i,rfl⟩)
      · refine ⟨u+i,?_⟩
        change (t^(u+i),z^(u+i))=(t^u*t^i,0)
        rw [pow_add,pow_eq_zero_of_le (show u ≤ u+i by omega) (nil_degree K hn)]
      · exact ⟨i.val,rfl⟩
  rw [← all_powers_rank (K := K) (t,z),eq,span_union,← Submodule.map_span,
      ← Submodule.map_span,boundary_rank (P.map L) v hi,
      map_rank L (fun _ _ h => (ht.pow u).mul_right_inj.mp h), Fintype.card_fin]
  exact congrArg (· + u) (all_powers_rank (K := K) t)

end QuantumPowers
