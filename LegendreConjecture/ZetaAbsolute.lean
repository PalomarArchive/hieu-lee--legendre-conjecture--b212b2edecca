module

public import Mathlib.NumberTheory.LSeries.Dirichlet

/-! Uniform bounds for the Riemann zeta function and its logarithmic derivative. -/

public section

namespace LegendreConjecture.OneSidedZeros

open ArithmeticFunction
open scoped LSeries.notation

/-- The zeta function and its negative logarithmic derivative are bounded on `5 / 4 ≤ re s`. -/
theorem zeta_absolute : ∃ K : ℝ, 1 ≤ K ∧ ∀ s : ℂ, 5 / 4 ≤ s.re →
    ‖riemannZeta s‖ ≤ K ∧ ‖-deriv riemannZeta s / riemannZeta s‖ ≤ K := by
  let σ : ℂ := ((5 / 4 : ℝ) : ℂ)
  have hσ : σ.re = 5 / 4 := Complex.ofReal_re _
  have hσ₁ : 1 < σ.re := by rw [hσ]; norm_num
  let majorant (f : ℕ → ℂ) : ℝ := ∑' n, ‖LSeries.term f σ n‖
  have hmajorant (f : ℕ → ℂ) (hf : LSeriesSummable f σ) {s : ℂ} (hs : σ.re ≤ s.re) :
      ‖LSeries f s‖ ≤ majorant f := by
    change Summable (LSeries.term f σ) at hf
    exact tsum_of_norm_bounded hf.norm.hasSum (LSeries.norm_term_le_of_re_le_re f hs)
  let bound := max (majorant 1) (majorant (↗Λ))
  refine ⟨max 1 bound, le_max_left 1 bound, ?_⟩
  intro s hs
  have hsσ : σ.re ≤ s.re := hσ.le.trans hs
  have hs₁ : 1 < s.re := hσ₁.trans_le hsσ
  rw [← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs₁, ← LSeries_one_eq_riemannZeta hs₁]
  have h₁ : majorant 1 ≤ bound := le_max_left _ _
  have hΛ : majorant (↗Λ) ≤ bound := le_max_right _ _
  exact ⟨(hmajorant 1 (LSeriesSummable_one_iff.mpr hσ₁) hsσ).trans
      (h₁.trans (le_max_right 1 bound)),
    (hmajorant (↗Λ) (LSeriesSummable_vonMangoldt hσ₁) hsσ).trans
      (hΛ.trans (le_max_right 1 bound))⟩

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.zeta_absolute' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.zeta_absolute
