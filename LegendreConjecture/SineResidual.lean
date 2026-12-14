module

public import LegendreConjecture.SquareExplicitFormula
import all LegendreConjecture.OneSidedZeros
import LegendreConjecture.SchwartzDensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Convergence of the integrated sharp residual, including cutoffs near zero. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Real Filter MeasureTheory Set ExactCosineCriterion
open scoped ContDiff Topology

private theorem pole_uniform_bound {η : ℝ → ℝ} (hη : SmoothBump η) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (n : ℕ) (t : ℝ), 0 ≤ t →
      |poleContribution (poleProfile η) n t| ≤ M := by
  have hf : ContDiff ℝ ∞ (poleProfile η) := hη.smooth.mul (by fun_prop)
  have hs (v : ℝ) (hv : 1 ≤ |v|) : poleProfile η v = 0 := by
    simp [poleProfile, hη.support v hv]
  have h0 : poleProfile η 0 = 1 := by simp [poleProfile, hη.center]
  obtain ⟨hφ, _, _⟩ := cosine_density_moments hf hs h0
  let φ := cosineDensity (poleProfile η)
  have hφ' : Integrable φ := hφ
  refine ⟨∫ v, |φ v|, integral_nonneg fun _ ↦ abs_nonneg _, fun n t ht ↦ ?_⟩
  have hT : 0 < height n := by unfold height; positivity
  have hscale : sqrt (squareCenter n) / height n ≤ 1 := by
    apply (div_le_one hT).mpr
    refine sqrt_le_iff.mpr ⟨hT.le, ?_⟩
    unfold squareCenter height
    nlinarith only [Nat.cast_nonneg (α := ℝ) n]
  have hpole : poleContribution (poleProfile η) n t =
      (sqrt (squareCenter n) / height n) * softIndicator φ (t * height n) 0 := by
    unfold φ poleContribution
    rw [softIndicator_cosineDensity hf.continuous n ht]
    simp only [zero_mul, cos_zero, mul_one, ← mul_assoc, div_mul_cancel₀ _ hT.ne']
  rw [hpole, abs_mul, abs_of_nonneg (div_nonneg (sqrt_nonneg _) hT.le)]
  calc
    _ ≤ |softIndicator φ (t * height n) 0| :=
      mul_le_of_le_one_left (abs_nonneg _) hscale
    _ ≤ ∫ v in Icc (0 - t * height n) (0 + t * height n), |φ v| :=
      abs_integral_le_integral_abs
    _ ≤ _ := setIntegral_le_integral hφ'.abs (ae_of_all _ fun v ↦ abs_nonneg (φ v))

private theorem sharpResidual_uniform_bound (rh : RiemannHypothesis)
    {η : ℝ → ℝ} (hη : SmoothBump η) :
    ∃ K : ℝ, ∀ (n : ℕ), 4 ≤ n → ∀ t ∈ Icc (0 : ℝ) (2 * π),
      |sharpResidual η n t| ≤ K := by
  obtain ⟨M, _, hp⟩ := pole_uniform_bound hη
  obtain ⟨A, hA, ha⟩ := hη.soft_bound
  refine ⟨M + 2 + 20 * A, ?_⟩
  intro n hn t ht
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hT : 0 < height n := by unfold height; positivity
  let V := t * height n
  have hV : 0 ≤ V := mul_nonneg ht.1 hT.le
  have ht8 : t ≤ 8 := by linarith only [ht.2, pi_lt_four]
  have hlog : log (V + 10) ≤ 10 * height n := by
    have hV8 : V ≤ 8 * height n := mul_le_mul_of_nonneg_right ht8 hT.le
    have hT6 : 6 ≤ height n := by unfold height; linarith only [hn4]
    exact (log_le_sub_one_of_pos (by positivity : 0 < V + 10)).trans
      (by linarith only [hV8, hT6])
  have he : |trivialContribution η n t| ≤ 1 := by
    refine (trivialContribution_bound (fun v ↦ ?_) hn ht.1).trans ?_
    · rw [abs_of_nonneg (hη.nonneg v)]
      exact hη.le_one v
    · apply (div_le_one (by positivity)).mpr
      nlinarith only [ht8, sq_nonneg ((n : ℝ) - 4), hn4]
  let Z := softC (cosineDensity η) n V - C n V
  have hz : |2 * Z / height n| ≤ 20 * A := by
    rw [abs_div, abs_mul, abs_of_pos hT, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    apply (div_le_iff₀ hT).mpr
    calc
      _ ≤ 2 * (A * log (V + 10)) :=
        mul_le_mul_of_nonneg_left (ha n V hV).2 (by norm_num)
      _ ≤ 2 * (A * (10 * height n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hA.le) (by norm_num)
      _ = _ := by ring
  have hzero := smoothResidual_eq_zero hη (localExplicitFormula_of_rh rh hη hn) ht
  have heq : sharpResidual η n t =
      (1 - poleContribution (poleProfile η) n t) +
        (trivialContribution η n t + 2 * Z / height n) := by
    rw [← sub_zero (sharpResidual η n t), ← hzero]
    unfold sharpResidual smoothResidual Z V
    ring
  rw [heq]
  have hfirst : |1 - poleContribution (poleProfile η) n t| ≤ 1 + M := by
    refine (abs_sub _ _).trans ?_
    rw [abs_one]
    exact add_le_add_right (hp n t ht.1) _
  calc
    _ ≤ (1 + M) + (1 + 20 * A) :=
      (abs_add_le _ _).trans (add_le_add hfirst ((abs_add_le _ _).trans (add_le_add he hz)))
    _ = _ := by ring

/-- The cosine-weighted residual tends to zero on any fixed positive initial cutoff window. -/
theorem sineResidual_integral_tendsto (rh : RiemannHypothesis) {η : ℝ → ℝ} (hη : SmoothBump η)
    {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 2 * π) :
    Tendsto (fun n : ℕ ↦ ∫ t in (0 : ℝ)..β,
      cos (β - t) * (1 - primeSignal η n t - 2 * zeroSignalThrough n β t)) atTop (𝓝 0) := by
  let F (n : ℕ) (t : ℝ) :=
    cos (β - t) * (1 - primeSignal η n t - 2 * zeroSignalThrough n β t)
  have hcos : Continuous (fun t ↦ cos (β - t)) :=
    continuous_cos.comp (continuous_const.sub continuous_id)
  have hF n t (ht : t ≤ β) : F n t = cos (β - t) * sharpResidual η n t := by
    unfold F
    rw [zeroSignalThrough_eq_raw n ht, sharpResidual]
  have hnorm n t (ht : t ≤ β) : ‖F n t‖ ≤ |sharpResidual η n t| := by
    rw [hF n t ht, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
  obtain ⟨K, hK⟩ := sharpResidual_uniform_bound rh hη
  simp_rw [intervalIntegral.integral_of_le hβ.le]
  have hFmeas (n : ℕ) : Measurable (F n) := hcos.measurable.mul
    ((measurable_const.sub (continuous_primeSignal η n).measurable).sub
      (measurable_const.mul (measurable_zeroSignalThrough n β)))
  have hlim : Tendsto (fun n ↦ ∫ t in Ioc 0 β, F n t) atTop
      (𝓝 (∫ _ : ℝ in Ioc 0 β, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ K)
      (Eventually.of_forall fun n ↦ (hFmeas n).aestronglyMeasurable) ?_ (integrable_const K) ?_
    · filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (hnorm n t ht.2).trans (hK n hn t ⟨ht.1.le, ht.2.trans hβmax⟩)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hwin : t ∈ Icc 0 (2 * π) := ⟨ht.1.le, ht.2.trans hβmax⟩
      let w := min 1 (2 * t)
      have hw : 0 < w := lt_min zero_lt_one (by linarith only [ht.1])
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      filter_upwards [eventually_ge_atTop (4 : ℕ),
        eventually_sharp_smooth_error hη (show 0 < w * (ε / 2) by positivity)] with n hn hnerr
      have herr := hnerr t hwin w hw.le (min_le_left _ _) (min_le_right _ _)
      rw [smoothResidual_eq_zero hη (localExplicitFormula_of_rh rh hη hn) hwin, sub_zero] at herr
      rw [dist_zero_right]
      exact (hnorm n t ht.2).trans_lt
        ((le_of_mul_le_mul_left herr hw).trans_lt (by linarith only [hε]))
  simpa only [integral_zero] using hlim

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.sineResidual_integral_tendsto' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.sineResidual_integral_tendsto
