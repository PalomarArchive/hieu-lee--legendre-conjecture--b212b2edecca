module

public import LegendreConjecture.SineProbe
public import LegendreConjecture.SineResidual
public import LegendreConjecture.ZeroBands
import all LegendreConjecture.OneSidedZeros
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sine-weighted explicit formula for the finite zeta-zero sum. -/

@[expose] public section

noncomputable section

namespace LegendreConjecture.OneSidedZeros

open Real Finset Filter MeasureTheory Set
open scoped Topology

/-- The normalized sine-weighted sum over positive ordinates, with analytic multiplicity. -/
def sineProbe (β : ℝ) (n : ℕ) : ℝ :=
  (∑ z ∈ positiveZeros (β * height n),
    zeroMass z * sin (β - z.im / height n) * cos (z.im * log (squareCenter n))) / height n

private theorem continuous_cos_weight (β : ℝ) : Continuous (fun t ↦ cos (β - t)) :=
  continuous_cos.comp (continuous_const.sub continuous_id)

private theorem integral_cos_weight (β a b : ℝ) :
    (∫ t in a..b, cos (β - t)) = sin (β - a) - sin (β - b) := by
  rw [intervalIntegral.integral_comp_sub_left cos β, integral_cos]

/-- Integrating each zero's cutoff indicator gives its sine taper, including weight zero
at the terminal ordinate. -/
theorem sineProbe_eq_integral {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    IntervalIntegrable (fun t ↦ cos (β - t) * zeroSignalThrough n β t) volume 0 β ∧
      (∫ t in (0 : ℝ)..β, cos (β - t) * zeroSignalThrough n β t) = sineProbe β n := by
  let a (z : ℂ) := zeroMass z * cos (z.im * log (squareCenter n)) / height n
  let S (z : ℂ) := {r : ℝ | z.im ≤ r * height n}
  have hT : 0 < height n := by unfold height; positivity
  have hsum : (fun t ↦ cos (β - t) * zeroSignalThrough n β t) =
      fun t ↦ ∑ z ∈ zerosThroughWindow n β, (S z).indicator (fun r ↦ cos (β - r) * a z) t := by
    funext t
    rw [zeroSignalThrough, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦
      (Set.indicator_mul_right (i := t) (S z) (fun r ↦ cos (β - r)) (fun _ ↦ a z)).symm
  rw [hsum, intervalIntegrable_iff_integrableOn_Ioc_of_le hβ, intervalIntegral.integral_of_le hβ]
  have hi (z : ℂ) :
      IntegrableOn ((S z).indicator (fun t ↦ cos (β - t) * a z)) (Ioc 0 β) := by
    exact (((continuous_cos_weight β).mul_const (a z)).intervalIntegrable
      (μ := volume) 0 β).1.indicator (measurable_cutoff n z)
  refine ⟨integrable_finsetSum _ (fun z _ ↦ hi z), ?_⟩
  rw [integral_finsetSum _ (fun z _ ↦ hi z), sineProbe, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z hz
  change z ∈ positiveZeros (β * height n) at hz
  obtain ⟨_, hz0, hz1⟩ := mem_positiveZeros.mp hz
  have h0 := div_pos hz0 hT
  have h1 := (div_le_iff₀ hT).mpr hz1
  have he : Ioc 0 β ∩ S z = Icc (z.im / height n) β := by
    ext t
    change (0 < t ∧ t ≤ β) ∧ z.im ≤ t * height n ↔ z.im / height n ≤ t ∧ t ≤ β
    rw [← div_le_iff₀ hT]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h0.trans_le h.1, h.2⟩, h.1⟩⟩
  change (∫ t in Ioc 0 β, (S z).indicator (fun r ↦ cos (β - r) * a z) t) =
    zeroMass z * sin (β - z.im / height n) * cos (z.im * log (squareCenter n)) / height n
  rw [setIntegral_indicator (show MeasurableSet (S z) from measurable_cutoff n z), he,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h1,
    intervalIntegral.integral_mul_const, integral_cos_weight, sub_self, sin_zero, sub_zero]
  unfold a
  ring

private theorem integral_primeSignal {β : ℝ} (η : ℝ → ℝ) (n : ℕ) :
    (∫ t in (0 : ℝ)..β, cos (β - t) * primeSignal η n t) =
      ∑ m ∈ primeTerms n, primeWeight η n m * probeKernel β (logOffset n m) := by
  simp only [primeSignal, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro m _
    simp_rw [mul_left_comm (cos (β - _)) (primeWeight η n m),
      intervalIntegral.integral_const_mul, probeKernel_box]
  · intro m _
    exact ((continuous_cos_weight β).mul
      ((continuous_kernel _).const_mul _)).intervalIntegrable _ _

private theorem sineResidual_integral_eq {β : ℝ} (hβ : 0 ≤ β)
    (η : ℝ → ℝ) (n : ℕ) :
    (∫ t in (0 : ℝ)..β, cos (β - t) *
      (1 - primeSignal η n t - 2 * zeroSignalThrough n β t)) =
      sin β - 2 * sineProbe β n -
        ∑ m ∈ primeTerms n, primeWeight η n m * probeKernel β (logOffset n m) := by
  obtain ⟨hi, hz⟩ := sineProbe_eq_integral hβ n
  have hc := continuous_cos_weight β
  have hp : IntervalIntegrable (fun t ↦ cos (β - t) * primeSignal η n t) volume 0 β :=
    (hc.mul (continuous_primeSignal η n)).intervalIntegrable _ _
  have hc' := hc.intervalIntegrable (μ := volume) 0 β
  calc
    _ = ∫ t in (0 : ℝ)..β, cos (β - t) - cos (β - t) * primeSignal η n t -
        2 * (cos (β - t) * zeroSignalThrough n β t) := by
      apply intervalIntegral.integral_congr
      intro t _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub (hc'.sub hp) (hi.const_mul 2),
        intervalIntegral.integral_sub hc' hp, intervalIntegral.integral_const_mul,
        integral_cos_weight, sub_zero, sub_self, sin_zero, sub_zero, hz,
        integral_primeSignal]
      ring

/-- Under RH, the sine probe and the finite arithmetic sum recover the pole mass
with arbitrarily small eventual error. -/
theorem sineProbe_formula (rh : RiemannHypothesis) {η : ℝ → ℝ} (hη : SmoothBump η)
    {β : ℝ} (hβ : 0 < β) (hu : β < π) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |sin β - 2 * sineProbe β n -
      ∑ m ∈ primeTerms n, primeWeight η n m * probeKernel β (logOffset n m)| ≤ ε := by
  have hlim := sineResidual_integral_tendsto rh hη hβ (by linarith only [hu, pi_pos])
  simp_rw [sineResidual_integral_eq hβ.le] at hlim
  filter_upwards [Metric.tendsto_nhds.mp hlim ε he] with n hn
  simpa only [Real.dist_eq, sub_zero] using hn.le

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.sineProbe_formula' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.sineProbe_formula
