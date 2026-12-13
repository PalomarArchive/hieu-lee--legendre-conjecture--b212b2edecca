module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.WLOG

/-! The arithmetic of proper powers in a square interval, independent of the analytic filters. -/

public section

namespace LegendreConjecture

private theorem le_next_power_of_lt {n a k : ℕ} (hk : 2 ≤ k) (ha : n ^ 2 < a ^ k) :
    (n + 1) ^ 2 ≤ (a + 1) ^ k := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hap : 0 < a := by
    by_contra! hz
    simp [show a = 0 by omega, pow_add] at ha
  have hpow : a ^ (2 + l) ≤ (a ^ (l + 1)) ^ 2 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hap (by omega)
  have hroot : n ≤ a ^ (l + 1) := by
    by_contra! h
    exact (ha.trans_le hpow).not_ge (Nat.pow_le_pow_left h.le 2)
  have hstep : a ^ l * (a + 1) ^ 2 ≤ (a + 1) ^ (2 + l) := by
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) l)
  rw [pow_add] at ha
  rw [pow_succ] at hroot
  nlinarith [one_le_pow₀ (show 1 ≤ a by omega) (n := l)]

/-- There is at most one distinct `k`-th power in a square interval for any `k ≥ 2`. -/
theorem eq_of_pow_mem_square_interval {n a b k : ℕ} (hk : 2 ≤ k)
    (ha : a ^ k ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2))
    (hb : b ^ k ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2)) : a = b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha (by omega)).symm
  by_contra! hne
  exact hb.2.not_ge ((le_next_power_of_lt hk ha.1).trans (Nat.pow_le_pow_left (by omega) k))

namespace PrimePowerFilter

/-- Proper prime powers strictly between n² and (n + 1)². -/
@[expose] def properPrimePowers (n : ℕ) : Finset ℕ :=
  (Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter (fun m ↦ ¬ m.Prime ∧ IsPrimePow m)

end PrimePowerFilter
end LegendreConjecture
