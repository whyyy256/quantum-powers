module

public import QuantumPowers.Reduction

@[expose] public section

/-! Separation by distinct weights without any invertibility assumption. -/
namespace QuantumPowers
open Submodule Module
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
variable {q : K} {x y : A}

/-- Shifted eigenvector test. The next layer can be different from the current one. -/
theorem separate {ι : Type*} (w : ℕ → ι → A) (μ : ι → K)
    (inj : Function.Injective μ) (nz : ∀ n i, w n i ≠ 0)
    (L R : ℕ → A →ₗ[K] A)
    (l : ∀ n i, L n (w n i) = μ i • w (n+1) i)
    (r : ∀ n i, R n (w n i) = w (n+1) i) :
    LinearIndependent K (w 0) := by
  classical
  have aux : ∀ (s : Finset ι) (n : ℕ) (c : ι → K), ∑ i ∈ s, c i • w n i = 0 →
      ∀ i ∈ s, c i = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      intro n c h
      have e := congrArg (fun a => L n a - μ j • R n a) h
      simp only [map_sum, map_smul, l, r, Finset.smul_sum, smul_smul,
        ← Finset.sum_sub_distrib, ← sub_smul, map_zero, smul_zero, sub_zero] at e
      rw [Finset.sum_insert hj, mul_comm (c j), sub_self, zero_smul, zero_add] at e
      have kill : ∀ i ∈ s, c i = 0 := by
        intro i hi
        have z := ih (n+1) (fun k => c k * μ k - μ j * c k) e i hi
        rw [mul_comm (μ j), ← mul_sub] at z
        exact (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr (fun eq => hj (inj eq ▸ hi)))
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hh
      · rw [Finset.sum_insert hj, Finset.sum_eq_zero (fun k hk => by rw [kill k hk, zero_smul]),
          add_zero] at h
        exact Classical.byContradiction fun hne => smul_ne_zero hne (nz _ _) h
      · exact kill _ hh
  exact linearIndependent_iff'.mpr fun s g => aux s 0 g

theorem product_ne (e : x*y = q • (y*x)) (hn : ¬ IsNilpotent (y*x)) (a b : ℕ) :
    y^a*x^b ≠ 0 := by
  intro h
  have aux (n : ℕ) : ∃ c : K, (y*x)^n = c • (y^n*x^n) := by
    induction n with
    | zero => exact ⟨1, by simp⟩
    | succ n ih =>
      obtain ⟨c,hc⟩ := ih
      refine ⟨c*q^n,?_⟩
      rw [pow_succ, hc, smul_mul_assoc, mul_assoc, ← mul_assoc (x^n), across e,
        smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc y, ← mul_assoc, ← pow_succ,
        ← pow_succ]
  obtain ⟨c,hc⟩ := aux (a+b)
  apply hn
  refine ⟨a+b,?_⟩
  rw [hc, Nat.add_comm, pow_add, pow_add, mul_assoc, ← mul_assoc (y^a), h, zero_mul,
    mul_zero, smul_zero]

theorem independent_prefix (e : x*y = q • (y*x)) (hn : ¬ IsNilpotent (y*x)) (m k : ℕ)
    (inj : Function.Injective (fun i : Fin k => q^i.val)) :
    LinearIndependent K (fun i : Fin k => y^(m-i.val)*x^i.val) := by
  let w := fun n (i : Fin k) => y^(n+(m-i.val))*x^i.val
  have hi := separate w _ inj (fun _ _ => product_ne e hn _ _)
    (fun _ => LinearMap.mulRight K y) (fun _ => LinearMap.mulLeft K y)
    (by
      intro n i
      simp only [w, LinearMap.mulRight_apply]
      rw [mul_assoc, across e, mul_smul_comm, ← mul_assoc, ← pow_succ,
        show n+(m-i.val)+1=n+1+(m-i.val) by omega])
    (by
      intro n i
      simp only [w, LinearMap.mulLeft_apply]
      rw [← mul_assoc, ← pow_succ', show n+(m-i.val)+1=n+1+(m-i.val) by omega])
  simpa [w] using hi

theorem independent_words (e : x*y = q • (y*x)) (hn : ¬ IsNilpotent (y*x)) (m : ℕ)
    (inj : Function.Injective (fun i : Fin (m+1) => q^i.val)) :
    LinearIndependent K (fun i : Fin (m+1) => y^(m-i.val)*x^i.val) := by
  exact independent_prefix e hn m (m+1) inj

theorem order_pos [FiniteDimensional K A] (e : x*y = q • (y*x))
    (hn : ¬ IsNilpotent (y*x)) (hq : q ≠ 0) : 0 < orderOf q := by
  by_contra! bad
  have no : ¬ IsOfFinOrder q := orderOf_eq_zero_iff.mp (by omega)
  have aux (a b : ℕ) (lt : a < b) (eq : q^a = q^b) : False := by
    apply no
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨b-a, by omega, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero a hq)
    rw [← pow_add, Nat.add_sub_of_le lt.le, mul_one, eq]
  have hi := independent_words e hn (finrank K A) (by
    intro i j eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (aux _ _ h eq).elim
    · exact h
    · exact (aux _ _ h eq.symm).elim)
  simpa using hi.fintype_card_le_finrank

theorem jordan_nil [CharZero K] [FiniteDimensional K A] (e : x*y-y*x = x^2) :
    IsNilpotent x := by
  by_contra hn
  have deriv (i : ℕ) : x^i*y - y*x^i = (i:K) • x^(i+1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        _ = x^i*(x*y-y*x) + (x^i*y-y*x^i)*x := by rw [pow_succ]; noncomm_ring
        _ = _ := by
          rw [e, ih, smul_mul_assoc, ← pow_add, ← pow_succ, Nat.cast_succ, add_smul,
            one_smul, add_comm]
  let w := fun n (i : Fin (finrank K A + 1)) => x^(n+i.val)
  have hi := separate w (fun i => (i.val : K)) (Nat.cast_injective.comp Fin.val_injective)
    (fun n i h => hn ⟨n+i.val,h⟩)
    (fun n => LinearMap.mulRight K y - LinearMap.mulLeft K y - (n:K) • LinearMap.mulRight K x)
    (fun _ => LinearMap.mulRight K x)
    (by
      intro n i
      simp only [w, LinearMap.sub_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
        LinearMap.smul_apply]
      rw [deriv, ← pow_succ, Nat.cast_add, add_smul, add_sub_cancel_left,
        show n+i.val+1=n+1+i.val by omega])
    (by
      intro n i
      simp only [w, LinearMap.mulRight_apply]
      rw [← pow_succ, show n+i.val+1=n+1+i.val by omega])
  simpa using hi.fintype_card_le_finrank

end QuantumPowers
