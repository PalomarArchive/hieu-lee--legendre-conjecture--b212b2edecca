module

public import LegendreConjecture.LowCutoffCost
public import LegendreConjecture.SquareExplicitFormula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Under RH, the one-sided cutoff test needs only a bound on the exceptional measure. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter MeasureTheory Real
open scoped Topology

theorem eventually_anchorEstimates_of_rh (rh : RiemannHypothesis)
    {η : ℝ → ℝ} (hη : SmoothBump η) :
    ∀ᶠ n : ℕ in atTop, AnchorEstimates η (10000 * 2000 ^ 2) n := by
  filter_upwards [eventually_fixed_estimates hη,
    eventually_lowCutoffCost_le hη (show (0 : ℝ) < 1 / 4000 by norm_num),
    eventually_ge_atTop (4 : ℕ)] with n hfixed hlow hn
  obtain ⟨hsharp, hmoment⟩ := hfixed (fun t ht ↦ by
    have hwin : t ∈ Set.Icc 0 (2 * π) := ⟨by linarith only [ht.1], ht.2⟩
    rw [smoothResidual_eq_zero hη (localExplicitFormula_of_rh rh hη hn) hwin, abs_zero]
    norm_num)
  exact ⟨hmoment, fun t ht ↦ by linarith only [(abs_le.mp (hsharp t ht)).2], hlow⟩

/-- The explicit lower threshold for the exceptional measure, evaluated with the
uniform moment bound proved by the window estimates. -/
theorem rational_le_measureBound :
    (1 : ℝ) / 510000000 ^ 2 ≤ measureBound (10000 * 2000 ^ 2) := by
  unfold measureBound
  rw [show (10000 : ℝ) * 2000 ^ 2 = 200000 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have h : 2 / π * 200000 ≤ (510000000 / 4000 - 1 : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos]
    norm_num
    linarith only [pi_gt_d20]
  have hden : 4000 * (1 + 2 / π * 200000) ≤ (510000000 : ℝ) := by linarith only [h]
  have hb : (1 : ℝ) / 510000000 ≤ 1 / (4000 * (1 + 2 / π * 200000)) :=
    one_div_le_one_div_of_le (by positivity) hden
  simpa only [div_pow, one_pow] using pow_le_pow_left₀ (by positivity) hb 2

/-- An empty square at a sufficiently large anchor forces a fixed positive exceptional
measure. The numerical bound is absolute and the anchor is an integer. -/
theorem eventually_empty_forces_exceptional_measure_of_rh (rh : RiemannHypothesis) :
    ∀ᶠ n : ℕ in atTop, emptyInterval n →
      (1 : ℝ) / 510000000 ^ 2 < volume.real (exceptional (zeroSignal n)) := by
  obtain ⟨η, hη⟩ := exists_smoothBump
  filter_upwards [eventually_anchorEstimates_of_rh rh hη, eventually_properPowerBound_small,
    eventually_ge_atTop (1 : ℕ)] with n h hp hn
  intro he
  exact rational_le_measureBound.trans_lt
    (empty_forces_exceptional_cutoffs hη.nonneg hη.le_one hn h hp he)

/-- Under RH, an eventual uniform constant bound on the exceptional measure suffices. -/
theorem eventually_legendre_of_rh_exceptional_measure (rh : RiemannHypothesis)
    (hsmall : ∀ᶠ n : ℕ in atTop,
      volume.real (exceptional (zeroSignal n)) ≤ (1 : ℝ) / 510000000 ^ 2) :
    EventuallyLegendre := by
  filter_upwards [eventually_empty_forces_exceptional_measure_of_rh rh, hsmall] with n h hm
  by_contra he
  exact (h he).not_ge hm

theorem eventually_legendre_of_rh_exceptional_measure_tendsto (rh : RiemannHypothesis)
    (hsmall : Tendsto (fun n ↦ volume.real (exceptional (zeroSignal n))) atTop (𝓝 0)) :
    EventuallyLegendre :=
  eventually_legendre_of_rh_exceptional_measure rh
    ((tendsto_order.mp hsmall).2 _ (by positivity) |>.mono fun _ h ↦ h.le)

/-- A verified finite prefix can be joined to the uniform cutoff estimate once the
onset of the analytic bounds has been covered. -/
theorem legendre_of_rh_exceptional_measure_after_prefix (rh : RiemannHypothesis) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → LegendreThrough N →
      (∀ n, N < n → volume.real (exceptional (zeroSignal n)) ≤ (1 : ℝ) / 510000000 ^ 2) →
      LegendreConjecture := by
  obtain ⟨N₀, h⟩ := eventually_atTop.mp (eventually_empty_forces_exceptional_measure_of_rh rh)
  refine ⟨N₀, fun N hN hp hm ↦ legendre_of_prefix_and_tail hp ?_⟩
  intro n hn
  by_contra he
  exact (h n (hN.trans hn.le) he).not_ge (hm n hn)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_empty_forces_exceptional_measure_of_rh' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_empty_forces_exceptional_measure_of_rh

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_legendre_of_rh_exceptional_measure_tendsto' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_legendre_of_rh_exceptional_measure_tendsto

/-- info: 'LegendreConjecture.OneSidedZeros.legendre_of_rh_exceptional_measure_after_prefix' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.legendre_of_rh_exceptional_measure_after_prefix
