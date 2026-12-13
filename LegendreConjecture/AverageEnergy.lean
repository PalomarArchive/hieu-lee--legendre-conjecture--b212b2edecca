module

public import LegendreConjecture.FullCutoff
public import LegendreConjecture.CutoffNormalization
import all LegendreConjecture.FullCutoff
import all LegendreConjecture.OneSidedZeros
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The full cutoff average bounds the energy of the raw cosine sum from below. -/

public section

namespace LegendreConjecture.OneSidedZeros

open ExactCosineCriterion MeasureTheory Real intervalIntegral

private theorem signal_sq_integrable (n : ℕ) (right : ℝ) (hright : 0 ≤ right) :
    IntervalIntegrable (fun t ↦ zeroSignalThrough n right t ^ 2) volume 0 right := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) right)
  have hsignal : MemLp (zeroSignalThrough n right) 2 μ := by
    unfold zeroSignalThrough
    apply memLp_finsetSum
    intro z _
    exact (memLp_const _).indicator (by
      solve_by_elim only [measurable_cutoff n z,
        (measurable_cutoff n z).nullMeasurableSet (μ := μ)])
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hright).2 hsignal.integrable_sq

/-- The squared raw cosine sum is integrable on each bounded positive cutoff interval. -/
theorem raw_sq_integrable (n : ℕ) (H : ℝ) (hH : 0 ≤ H) :
    IntervalIntegrable (fun v ↦ C n v ^ 2) volume 0 H := by
  have hheight : 0 < height n := by unfold height; positivity
  have hscaled := ((signal_sq_integrable n (H / height n)
    (div_nonneg hH hheight.le)).comp_mul_right (c := (height n)⁻¹)).mul_const (height n ^ 2)
  rw [zero_div, div_inv_eq_mul, div_mul_cancel₀ _ hheight.ne'] at hscaled
  apply (intervalIntegrable_congr ?_).mp hscaled
  rw [Set.uIoc_of_le hH]
  intro v hv
  have hcutoff : v / height n ≤ H / height n :=
    div_le_div_of_nonneg_right hv.2 hheight.le
  dsimp only
  rw [← div_eq_mul_inv, zeroSignalThrough_eq_raw n hcutoff, div_mul_cancel₀ _ hheight.ne',
    div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hheight.ne')]

private theorem cutoffAverage_sq_le (n : ℕ) :
    cutoffAverage n ^ 2 ≤ ∫ t in (0 : ℝ)..2 * π, zeroSignal n t ^ 2 := by
  have hπ : (0 : ℝ) ≤ 2 * π := by positivity
  have hsq : IntervalIntegrable (fun t ↦ zeroSignal n t ^ 2) volume 0 (2 * π) :=
    signal_sq_integrable n (2 * π) hπ
  have hπone : (1 : ℝ) ≤ π := by linarith only [pi_gt_three]
  have hw := (continuous_weight.intervalIntegrable (μ := volume) 0 (2 * π)).const_mul
    (cutoffAverage n ^ 2)
  have hbound : (∫ t in (0 : ℝ)..2 * π, (2 * cutoffAverage n) * (weight t * zeroSignal n t)) ≤
      ∫ t in (0 : ℝ)..2 * π, zeroSignal n t ^ 2 + cutoffAverage n ^ 2 * weight t := by
    apply integral_mono_on hπ ((weighted_integrable n).const_mul _) (hsq.add hw)
    intro t _
    have hwle : weight t ≤ 1 := (weight_le t).trans ((div_le_one pi_pos).2 hπone)
    have hnonneg :=
      mul_nonneg (weight_nonnegative t) (sq_nonneg (zeroSignal n t - cutoffAverage n))
    nlinarith only [hnonneg, mul_le_mul_of_nonneg_right hwle (sq_nonneg (zeroSignal n t))]
  rw [intervalIntegral.integral_const_mul, ← cutoffAverage, intervalIntegral.integral_add hsq hw,
    intervalIntegral.integral_const_mul, weight_mass, mul_one] at hbound
  nlinarith only [hbound]

/-- The squared full cutoff average forces raw cosine energy on the dyadic height range. -/
theorem average_energy {N n : ℕ} (hN : 1 ≤ N) (hn : n ∈ Finset.Ico N (2 * N)) :
    (N : ℝ) ^ 3 * cutoffAverage n ^ 2 ≤ ∫ v in (0 : ℝ)..32 * N, C n v ^ 2 := by
  obtain ⟨hnLower, hnUpper⟩ := Finset.mem_Ico.mp hn
  have hheight : 0 < height n := by unfold height; positivity
  have hNReal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hnLowerReal : (N : ℝ) ≤ n := by exact_mod_cast hnLower
  have hnUpperReal : (n : ℝ) < 2 * (N : ℝ) := by exact_mod_cast hnUpper
  have hheightLower : (N : ℝ) ≤ height n := by unfold height; linarith only [hnLowerReal]
  have hheightUpper : height n ≤ 4 * (N : ℝ) := by
    unfold height
    linarith only [hnUpperReal, hNReal]
  have hπ : (0 : ℝ) ≤ 2 * π := by positivity
  have hcutoff : 2 * π * height n ≤ 32 * (N : ℝ) := by
    calc
      _ ≤ 8 * height n :=
        mul_le_mul_of_nonneg_right (by linarith only [pi_lt_four]) hheight.le
      _ ≤ _ := by linarith only [hheightUpper]
  have hchange : (∫ t in (0 : ℝ)..2 * π, zeroSignal n t ^ 2) =
      (∫ v in (0 : ℝ)..2 * π * height n, C n v ^ 2) / height n ^ 3 := by
    calc
      _ = ∫ t in (0 : ℝ)..2 * π, C n (t * height n) ^ 2 / height n ^ 2 := by
        apply integral_congr
        rw [Set.uIcc_of_le hπ]
        intro t ht
        change zeroSignalThrough n (2 * π) t ^ 2 = _
        rw [zeroSignalThrough_eq_raw n ht.2, div_pow]
      _ = _ := by
        rw [intervalIntegral.integral_div,
          integral_comp_mul_right (fun v ↦ C n v ^ 2) hheight.ne', zero_mul, smul_eq_mul]
        ring
  calc
    _ ≤ height n ^ 3 * cutoffAverage n ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hheightLower 3) (sq_nonneg _)
    _ ≤ ∫ v in (0 : ℝ)..2 * π * height n, C n v ^ 2 := by
      have havg := cutoffAverage_sq_le n
      rw [hchange] at havg
      exact (mul_comm _ _).trans_le ((le_div_iff₀ (pow_pos hheight _)).mp havg)
    _ ≤ _ := integral_mono_interval le_rfl (mul_nonneg hπ hheight.le) hcutoff
      (ae_of_all _ fun _ ↦ sq_nonneg _) (raw_sq_integrable n _ (by positivity))

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.raw_sq_integrable' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.raw_sq_integrable

/-- info: 'LegendreConjecture.OneSidedZeros.average_energy' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.average_energy
