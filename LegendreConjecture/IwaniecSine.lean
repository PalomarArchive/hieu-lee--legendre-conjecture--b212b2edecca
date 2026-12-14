module

public import LegendreConjecture.IwaniecLogBins
public import LegendreConjecture.SineTransfer
import all LegendreConjecture.SineTransfer
import LegendreConjecture.ExceptionalTransfer
import LegendreConjecture.Frontier.SquarePsi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sine-probe bound under Iwaniec's short-interval estimate. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter Finset MeasureTheory Real

/-- Under the short-interval input the exterior coefficient improves to `36 / 11`. -/
theorem iwaniec_exterior_le (hi : IwaniecShortIntervals)
    {η : ℝ → ℝ} (hη : SmoothBump η) {f : ℝ → ℝ} (hf : Integrable f)
    (hl : ∀ u v : ℝ, |f u - f v| ≤ 4 * |u - v|)
    (ht : ∀ u : ℝ, 2 ≤ |u| → |f u| ≤ 2 / |u| ^ 2)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∑ m ∈ primeTerms n with 1 < |logOffset n m|,
      primeWeight η n m * f (logOffset n m)) ≤
      (36 / 11) * (∫ x : ℝ in {x : ℝ | 1 < |x|}, max (f x) 0) + ε :=
  probe_exterior_le_of_bin_mass hη (by norm_num) (iwaniec_log_bin_mass hi hη) hf hl ht he

/-- Under RH and the short-interval input, the probe and the prime mass pay
for the pole contribution after the improved exterior allowance. -/
theorem iwaniec_sineProbe_prime_mass (rh : RiemannHypothesis) (hi : IwaniecShortIntervals)
    {β ε : ℝ} (hβ : 0 < β) (hu : β < π) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      sin β * (1 - (36 / 11) * (1 - β / π)) ≤ 2 * sineProbe β n +
        (∑ p ∈ primesBetweenSquares n, log p) / n + ε := by
  obtain ⟨η, hη⟩ := exists_smoothBump
  have herror : 0 < ε / 3 := by positivity
  have houter := iwaniec_exterior_le hi hη (probeKernel_integrable hβ hu)
    (probeKernel_lipschitz hβ hu) (fun _ hx ↦ probeKernel_tail hβ hu hx) herror
  rw [probeKernel_leakage hβ hu] at houter
  filter_upwards [sineProbe_formula rh hη hβ hu herror, houter,
    squarePrimePowerBudget_isLittleO.def herror, eventually_ge_atTop (1 : ℕ)]
    with n hformula houter hpower hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.norm_of_nonneg hnR.le] at hpower
  have hbudget : squarePrimePowerBudget n / n ≤ ε / 3 :=
    (div_le_iff₀ hnR).mpr ((le_abs_self _).trans hpower)
  have hcentral := central_sum_le_prime_mass hη.toBumpBounds
    (fun u ↦ (le_abs_self _).trans (probeKernel_abs_le hβ hu u)) hn
  rw [← sum_filter_add_sum_filter_not (primeTerms n) (fun m ↦ |logOffset n m| ≤ 1)] at hformula
  simp only [not_le] at hformula
  calc
    _ = sin β - (36 / 11) * ((1 - β / π) * sin β) := by ring
    _ ≤ _ := by linarith only [(le_abs_self _).trans hformula, hcentral, houter, hbudget]

/-- At bandwidth `5 * π / 6`, empty square intervals force a probe value of
at least `5 / 44`, up to any prescribed positive error. -/
theorem iwaniec_sineProbe_five_pi_div_six_lower_of_empty (rh : RiemannHypothesis)
    (hi : IwaniecShortIntervals) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, emptyInterval n → 5 / 44 - ε ≤ sineProbe (5 * π / 6) n := by
  have hsin : sin (5 * π / 6) = 1 / 2 := by
    rw [show 5 * π / 6 = π - π / 6 by ring, sin_pi_sub, sin_pi_div_six]
  have hmain : sin (5 * π / 6) * (1 - (36 / 11) * (1 - (5 * π / 6) / π)) = 5 / 22 := by
    rw [hsin, mul_div_right_comm (5 : ℝ) π 6, mul_div_cancel_right₀ _ pi_ne_zero]
    norm_num
  filter_upwards [iwaniec_sineProbe_prime_mass rh hi (by positivity : 0 < 5 * π / 6)
    (by linarith only [pi_pos]) (show 0 < 2 * ε by positivity)] with n hmass hempty
  rw [hmain, hempty.primes_eq_empty, sum_empty, zero_div, add_zero] at hmass
  linarith only [hmass]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.iwaniec_exterior_le' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.iwaniec_exterior_le

/-- info: 'LegendreConjecture.OneSidedZeros.iwaniec_sineProbe_five_pi_div_six_lower_of_empty'
    depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.iwaniec_sineProbe_five_pi_div_six_lower_of_empty
