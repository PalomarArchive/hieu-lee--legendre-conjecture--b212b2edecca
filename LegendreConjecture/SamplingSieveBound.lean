module

public import LegendreConjecture.SievedSampling
import all LegendreConjecture.IntervalUpperSieve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A local upper bound for the number of samples that survive the sieve. -/

public section

namespace LegendreConjecture.IntegerSampling

/-- In a window of radius `h`, the local sieve leaves at most `32h / log (2h)` samples. -/
theorem sieve_survivors_bound {m R h : ℕ} (S : Finset ℕ) (hh : 2 ≤ h) (hhR : h ≤ R)
    (hm : h + 2 ≤ m) (hlog : 16 ≤ Real.log h) :
    (((sieveSurvivors S m R).filter (fun k ↦ Nat.dist k m ≤ h)).card : ℝ) *
      Real.log (2 * (h : ℝ)) ≤ 32 * h := by
  let T := (sieveSurvivors S m R).filter (fun k ↦ Nat.dist k m ≤ h)
  let G := squarefreeHarmonic h.sqrt
  have hT : T ⊆ Finset.Ioc (m - h - 1) ((m - h - 1) + (2 * h + 1)) := by
    intro k hk
    have hdist := (Finset.mem_filter.mp hk).2
    unfold Nat.dist at hdist
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hmin (k : ℕ) (hk : k ∈ T) : h.sqrt < k.minFac := by
    have hleft := (Finset.mem_Ioc.mp (hT hk)).1
    have hp := Nat.minFac_prime (show k ≠ 1 by omega)
    have hsurvivor := (Finset.mem_filter.mp hk).1
    have hnoDivisor := (Finset.mem_filter.mp hsurvivor).2
    apply ((Nat.sqrt_le_self h).trans hhR).trans_lt
    exact lt_of_not_ge fun hle ↦ hnoDivisor k.minFac
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩) (Nat.minFac_dvd k)
  have hsqrt : 1 ≤ h.sqrt := Nat.le_sqrt'.mpr (by simpa only [one_pow] using (by omega : 1 ≤ h))
  have hsieve := card_mul_squarefreeHarmonic_sq_le hsqrt hT hmin
  change (T.card : ℝ) * G ^ 2 ≤ ((2 * h + 1 : ℕ) : ℝ) * G + (2 * (h.sqrt : ℝ)) ^ 2 at hsieve
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hsieve
  have hsquare : (h.sqrt : ℝ) ^ 2 ≤ h := by exact_mod_cast Nat.sqrt_le' h
  have hG : Real.log h ≤ 4 * G := four_mul_squarefreeHarmonic_sqrt h
  have hG4 : 4 ≤ G := by linarith only [hlog, hG]
  have hG0 : 0 < G := by linarith only [hG4]
  have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hcount : (T.card : ℝ) * G ≤ 4 * h := by
    apply (mul_le_mul_iff_left₀ hG0).mp
    calc
      (T.card : ℝ) * G * G = (T.card : ℝ) * G ^ 2 := by ring
      _ ≤ (2 * (h : ℝ) + 1) * G + (2 * (h.sqrt : ℝ)) ^ 2 := hsieve
      _ ≤ (3 * (h : ℝ)) * G + h * G := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (by linarith only [hh']) hG0.le
        · calc
            _ ≤ 4 * (h : ℝ) := by nlinarith only [hsquare]
            _ = h * 4 := mul_comm _ _
            _ ≤ h * G := mul_le_mul_of_nonneg_left hG4 (Nat.cast_nonneg h)
      _ = 4 * (h : ℝ) * G := by ring
  have hh0 : (0 : ℝ) < h := zero_lt_two.trans_le hh'
  have hlog2 : Real.log 2 ≤ Real.log h := Real.log_le_log zero_lt_two hh'
  have hlog8 : Real.log (2 * (h : ℝ)) ≤ 8 * G := by
    rw [Real.log_mul two_ne_zero hh0.ne']
    linarith only [hlog2, hG]
  calc
    (T.card : ℝ) * Real.log (2 * (h : ℝ)) ≤ (T.card : ℝ) * (8 * G) :=
      mul_le_mul_of_nonneg_left hlog8 (Nat.cast_nonneg _)
    _ = 8 * ((T.card : ℝ) * G) := by ring
    _ ≤ 8 * (4 * (h : ℝ)) := mul_le_mul_of_nonneg_left hcount (by norm_num)
    _ = 32 * h := by ring

end LegendreConjecture.IntegerSampling

/-- info: 'LegendreConjecture.IntegerSampling.sieve_survivors_bound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.IntegerSampling.sieve_survivors_bound
