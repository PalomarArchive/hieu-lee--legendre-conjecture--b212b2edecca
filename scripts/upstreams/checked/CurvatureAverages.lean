module

public import GRH
public import LegendreConjecture.CurvatureTransfer

/-! Curvature bounds using the kernel-checked Riemann hypothesis. -/

public section

namespace LegendreConjecture.Checked

open OneSidedZeros Filter Real

theorem eventually_bend_of_empty {c : ℝ} (hc : c < 1 / (4 * gridConstant)) :
    ∀ᶠ n : ℕ in atTop, emptyInterval n → ∀ a : ℝ, 0 < a →
      (log (height n)) ^ 4 ≤ a * height n → c < squareBend n a / (4 * a * height n) :=
  OneSidedZeros.eventually_bend_of_empty rh hc

theorem eventually_legendre_of_bend {c : ℝ} (hc : c < 1 / (4 * gridConstant))
    (hb : ∀ᶠ n : ℕ in atTop, 1 / 4 ≤ cutoffAverage n → ∃ a : ℝ, 0 < a ∧
      (log (height n)) ^ 4 ≤ a * height n ∧ squareBend n a / (4 * a * height n) ≤ c) :
    EventuallyLegendre :=
  OneSidedZeros.eventually_legendre_of_bend rh hc hb

end LegendreConjecture.Checked

/-- info: 'LegendreConjecture.Checked.eventually_bend_of_empty' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.eventually_bend_of_empty

/-- info: 'LegendreConjecture.Checked.eventually_legendre_of_bend' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.eventually_legendre_of_bend
