module

public import LegendreConjecture.FullKernelCentral
public import LegendreConjecture.FullKernelMass
import Mathlib.Tactic.Linarith

/-! The numerical bound for the full kernel's exterior negative mass. -/

public section

namespace LegendreConjecture.OneSidedZeros

open MeasureTheory intervalIntegral

theorem fullKernel_exterior_numeric :
    (∫ x : ℝ in {x : ℝ | 1 < |x|}, max (-fullKernel x) 0) ≤
      (99162 / 1000000 : ℝ) * 2 * (11 / 36) := by
  rw [fullKernel_exterior_eq]
  linarith only [fullKernel_central_numeric]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.fullKernel_exterior_numeric' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.fullKernel_exterior_numeric
