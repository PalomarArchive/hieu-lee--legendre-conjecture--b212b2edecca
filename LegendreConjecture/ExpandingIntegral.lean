module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Dominated convergence on expanding symmetric intervals. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter MeasureTheory Set
open scoped Topology

/-- A common integrable decay bound allows the limit to pass through the expanding integrals. -/
theorem expanding_integral {f : ℕ → ℝ → ℂ} {g : ℝ → ℂ} {R : ℕ → ℝ}
    (hr : Tendsto R atTop atTop)
    (hi : ∀ᶠ j in atTop, IntervalIntegrable (f j) volume (-(R j / 2)) (R j / 2))
    (hl : ∀ u : ℝ, Tendsto (fun j ↦ f j u) atTop (𝓝 (g u))) {C : ℝ} (hC : 0 < C)
    (hb : ∀ᶠ j in atTop, ∀ u : ℝ, |u| ≤ R j / 2 → ‖f j u‖ ≤ C / (1 + |u|) ^ 2) :
    Tendsto (fun j ↦ ∫ u in -(R j / 2)..R j / 2, f j u) atTop (𝓝 (∫ u, g u)) := by
  let F (j : ℕ) := (Ioc (-(R j / 2)) (R j / 2)).indicator (f j)
  have hweight : Integrable (fun u : ℝ ↦ C / (1 + |u|) ^ 2) volume := by
    have hpow : Integrable (fun u : ℝ ↦ (1 + ‖u‖) ^ (-(2 : ℝ))) volume :=
      integrable_one_add_norm (by norm_num [Module.finrank_self])
    refine (hpow.const_mul C).congr (ae_of_all _ fun u ↦ ?_)
    have hu : 0 ≤ 1 + ‖u‖ := by positivity
    change C * (1 + ‖u‖) ^ (-(2 : ℝ)) = C / (1 + |u|) ^ 2
    rw [Real.rpow_neg hu, Real.rpow_two, Real.norm_eq_abs, div_eq_mul_inv]
  have hlimit : Tendsto (fun j ↦ ∫ u, F j u) atTop (𝓝 (∫ u, g u)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hweight ?_
    · filter_upwards [hi] with j hj
      exact (hj.1.integrable_indicator measurableSet_Ioc).aestronglyMeasurable
    · filter_upwards [hb] with j hj
      refine ae_of_all _ fun u ↦ ?_
      change ‖(Ioc (-(R j / 2)) (R j / 2)).indicator (f j) u‖ ≤ C / (1 + |u|) ^ 2
      by_cases hu : u ∈ Ioc (-(R j / 2)) (R j / 2)
      · rw [indicator_of_mem hu]
        exact hj u (abs_le.mpr ⟨hu.1.le, hu.2⟩)
      · rw [indicator_of_notMem hu, norm_zero]
        exact div_nonneg hC.le (sq_nonneg _)
    · refine ae_of_all _ fun u ↦ (hl u).congr' ?_
      filter_upwards [hr.eventually (eventually_gt_atTop (2 * |u|))] with j hj
      have hu := abs_lt.mp (show |u| < R j / 2 by linarith)
      exact (indicator_of_mem (show u ∈ Ioc (-(R j / 2)) (R j / 2) from ⟨hu.1, hu.2.le⟩)
        (f j)).symm
  refine hlimit.congr' ?_
  filter_upwards [hr.eventually (eventually_ge_atTop (0 : ℝ))] with j hj
  change (∫ u, (Ioc (-(R j / 2)) (R j / 2)).indicator (f j) u) =
    ∫ u in -(R j / 2)..R j / 2, f j u
  rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le (by linarith)]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.expanding_integral' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.expanding_integral
