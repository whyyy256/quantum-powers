module

public import Std

@[expose] public section

/-! Consequences of the dimension laws. No linear-algebra assumptions here. -/
namespace QuantumPowers

def words (r h m : Nat) := min (m + 1) (r * h)
def powers (r h m : Nat) := (m % r + 1) * min (m / r + 1) h

theorem firstDrop {r h : Nat} (hr : 2 ≤ r) (hh : 1 ≤ h) :
    powers r h r < r + 1 ∧ ∀ m < r, powers r h m = m + 1 := by
  constructor
  · simp only [powers, Nat.mod_self, Nat.div_self (show 0 < r by omega), Nat.zero_add,
      Nat.one_mul]
    omega
  · intro m hm
    simp [powers, Nat.mod_eq_of_lt hm, Nat.div_eq_of_lt hm, Nat.min_eq_left hh]

theorem firstGap {r h : Nat} (hr : 2 ≤ r) (hh : 1 ≤ h) :
    powers r h r < words r h r ∧ ∀ m < r, powers r h m = words r h m := by
  have he : r ≤ r * h := Nat.le_mul_of_pos_right r hh
  constructor
  · simp only [powers, words, Nat.mod_self, Nat.div_self (show 0 < r by omega),
      Nat.zero_add, Nat.one_mul]
    by_cases h1 : h = 1
    · omega
    have : r * 2 ≤ r * h := Nat.mul_le_mul_left r (by omega)
    omega
  · intro m hm
    rw [(firstDrop hr hh).2 m hm, words, Nat.min_eq_left (by omega)]

theorem tail {r h m : Nat} (hr : 2 ≤ r) (hm : r*h ≤ m) :
    words r h m = r*h ∧ powers r h m = (m % r + 1)*h := by
  have le := (Nat.le_div_iff_mul_le (show 0 < r by omega)).mpr
    (show h*r ≤ m by rwa [Nat.mul_comm])
  simp [words, powers, Nat.min_eq_right (show h ≤ m / r + 1 by omega),
    Nat.min_eq_right (show r*h ≤ m+1 by omega)]

theorem recoverHeight {r h : Nat} (hr : 2 ≤ r) (t : Nat) :
    powers r h (r*t) = min (t+1) h := by
  simp [powers, Nat.mul_div_cancel_left _ (show 0 < r by omega)]

end QuantumPowers
