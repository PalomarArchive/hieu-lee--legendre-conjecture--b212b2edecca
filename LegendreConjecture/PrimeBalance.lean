module

public import LegendreConjecture.ScaledAverage
public import LegendreConjecture.IntervalPowers
import LegendreConjecture.KernelMass
import LegendreConjecture.PowerBins
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scaled zero average and its signed, prime-only counterpart differ by O(1). -/

public section

namespace LegendreConjecture.OneSidedZeros

open PrimePowerFilter Filter Real Finset

@[expose] noncomputable def primeBalance (η : ℝ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) / (2 * log ((n : ℝ) + 1)) *
    ∑ m ∈ (primeTerms n).filter Nat.Prime, primeWeight η n m * fullKernel (logOffset n m)

/-- The proper-power count is needed in neighboring intervals as well as the
central one, because the kernel has a signed tail. -/
theorem scaled_average_balance (rh : RiemannHypothesis)
    (hc : ∀ᶠ k : ℕ in atTop, (properPrimePowers k).card ≤ 2)
    {η : ℝ → ℝ} (hη : SmoothBump η) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, |scaledAverage n - primeBalance η n| ≤ K := by
  obtain ⟨A,ha,herr⟩ := kernel_sum_error rh hη
  refine ⟨10000 + π * A, by positivity, ?_⟩
  filter_upwards [power_bin_mass hc, eventually_ge_atTop (4 : ℕ)] with n hbin hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : 0 < (n : ℝ) := by linarith
  have hl := log_pos hn1
  have hlog := log_le_log hn0 (show (n : ℝ) ≤ n + 1 by linarith)
  have hs := hl.trans_le hlog
  let b := primeWeight η n
  let u := logOffset n
  let S := (primeTerms n).filter (fun m ↦ ¬ m.Prime)
  have hpow := kernel_mass S b u (B := 1000 * log n / n) (by positivity)
    (fun m _ ↦ hη.toBumpBounds.weight_nonneg n m)
    (fun U hU ↦ hbin η hη.toBumpBounds U (hU.trans (filter_subset _ _))
      (fun m hm ↦ (mem_filter.mp (hU hm)).2))
  have he := herr n hn
  rw [← sum_filter_add_sum_filter_not (primeTerms n) Nat.Prime] at he
  let P := ∑ m ∈ (primeTerms n).filter Nat.Prime, b m * fullKernel (u m)
  have hb : |1 - P - 2 * cutoffAverage n| ≤
      2 * π * (A * log n / n) + 20 * (1000 * log n / n) := by
    unfold P
    unfold S b u at *
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp he).1, (abs_le.mp hpow).1],
      by linarith only [(abs_le.mp he).2, (abs_le.mp hpow).2]⟩
  rw [show scaledAverage n - primeBalance η n =
      n / (2 * log ((n : ℝ) + 1)) * (1 - P - 2 * cutoffAverage n) by
    unfold scaledAverage primeBalance P b u
    ring, abs_mul, abs_of_pos (by positivity : 0 < (n : ℝ) / (2 * log ((n : ℝ) + 1)))]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  field_simp
  linarith only [hlog, mul_le_mul_of_nonneg_left hlog (show 0 ≤ π * A by positivity)]

theorem scaled_average_iff_balance (rh : RiemannHypothesis)
    (hc : ∀ᶠ k : ℕ in atTop, (properPrimePowers k).card ≤ 2)
    {η : ℝ → ℝ} (hη : SmoothBump η) :
    Tendsto scaledAverage atTop atTop ↔ Tendsto (primeBalance η) atTop atTop := by
  obtain ⟨K,_,h⟩ := scaled_average_balance rh hc hη
  constructor <;> intro ht <;> apply tendsto_atTop.2 <;> intro b
  · filter_upwards [h, tendsto_atTop.1 ht (b + K)] with n hn h'
    linarith only [(abs_le.mp hn).2,h']
  · filter_upwards [h, tendsto_atTop.1 ht (b + K)] with n hn h'
    linarith only [(abs_le.mp hn).1,h']

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.scaled_average_balance' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.scaled_average_balance

/-- info: 'LegendreConjecture.OneSidedZeros.scaled_average_iff_balance' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.scaled_average_iff_balance
