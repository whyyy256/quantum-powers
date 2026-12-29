module
public import QuantumPowers.Stopping
@[expose] public section
namespace QuantumPowers
open Module
variable {r k N d : ℕ} {c : ℕ → ℕ}

theorem convolution_tail (hr : 0 < r) (hc : ∀ i ≥ N, c i = d) (k m : ℕ)
    (hm : r*N + (k+1)*(r-1) ≤ m) :
    convolution r c (k+1) m = r^k*d := by
  rw [convolution, min_eq_right (by nlinarith : r-1 ≤ m),Nat.sub_add_cancel hr]
  induction k generalizing m with
  | zero =>
    simp only [convolution,pow_zero,one_mul]
    rw [Finset.sum_eq_single_of_mem (m%r) (Finset.mem_range.mpr (Nat.mod_lt _ hr))]
    · have e : m-m%r = m/r*r := by have := Nat.div_add_mod m r; rw [mul_comm]; omega
      rw [e,Nat.mul_mod_left,ite_eq_left rfl,Nat.mul_div_cancel _ hr,hc]
      exact (Nat.le_div_iff_mul_le hr).mpr (by rw [mul_comm]; omega)
    · intro i hi ne
      have lt := Finset.mem_range.mp hi
      have le : i ≤ m := by simp at hm; omega
      apply ite_eq_right
      intro h
      apply ne
      calc
        i = ((m-i)%r+i%r)%r := by rw [h,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt lt]
        _ = m%r := by rw [← Nat.add_mod,Nat.sub_add_cancel le]
  | succ k ih =>
    have eq (i : ℕ) (hi : i ∈ Finset.range r) : convolution r c (k+1) (m-i) = r^k*d := by
      have := Finset.mem_range.mp hi
      rw [Nat.succ_mul] at hm
      rw [convolution,min_eq_right (by have b : r-1 ≤ (k+1)*(r-1) := Nat.le_mul_of_pos_left _ (by omega); omega : r-1 ≤ m-i),Nat.sub_add_cancel hr]
      exact ih _ (by omega)
    rw [Finset.sum_congr rfl eq,Finset.sum_const,Finset.card_range,smul_eq_mul,pow_succ',mul_assoc]

def EventualPeriod (f : ℕ → ℕ) (p : ℕ) := ∃ n, ∀ m ≥ n, f (m+p) = f m

theorem exact_period (hr : 0 < r) (hk : 0 < k) (hd : 0 < d) (hc : ∀ i ≥ N, c i = d)
    (p : ℕ) : EventualPeriod (fun m => (m%r+k).choose k * c (m/r)) p ↔ r ∣ p := by
  have e (m : ℕ) (hm : r*N ≤ m) : c (m/r) = d :=
    hc _ ((Nat.le_div_iff_mul_le hr).mpr (by rwa [mul_comm]))
  constructor
  · rintro ⟨n,h⟩
    let m := r*(n+N)
    have le : n ≤ m := by unfold m; nlinarith
    have le' : r*N ≤ m := by unfold m; nlinarith
    have he := h m le
    dsimp only at he
    rw [e _ (by omega),e _ le',Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_mod,
      zero_add,Nat.choose_self,one_mul] at he
    by_contra hn
    have pos := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hn)
    have gt : 1 < (p%r+k).choose k := by
      have b := Nat.choose_le_choose k (show k+1 ≤ p%r+k by omega)
      rw [Nat.choose_succ_self_right] at b
      omega
    nlinarith
  · rintro ⟨t,rfl⟩
    refine ⟨r*N,fun m hm => ?_⟩
    dsimp only
    rw [e _ (by omega),e _ hm,Nat.add_mul_mod_self_left]

theorem many_tail {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    {q : K} {xs : List A} (hq : IsPrimitiveRoot q r) (hr : 0 < r) (hk : 0 < k)
    (hx : family q xs) (hu : ∀ x ∈ xs, IsUnit x) (len : xs.length = k+1)
    (hd : 0 < d) (hc : ∀ i ≥ N, centerDims K xs r i = d) :
    (∀ m ≥ r*N+(k+1)*(r-1), finrank K ↥(gens K xs ^ m) = r^k*d) ∧
    ∀ p, EventualPeriod (fun m => finrank K (pure (gens K xs) m)) p ↔ r ∣ p := by
  have f := propositionC hq hr hx hu len
  refine ⟨fun m hm => (f m).1.trans (convolution_tail hr hc k m hm),?_⟩
  rw [funext (fun m => (f m).2)]
  exact exact_period hr hk hd hc

end QuantumPowers
