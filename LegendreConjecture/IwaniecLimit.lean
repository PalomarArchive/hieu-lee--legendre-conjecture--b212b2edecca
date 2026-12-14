module

public import LegendreConjecture.IwaniecExterior
public import LegendreConjecture.FullKernelIntegral
import Mathlib.Tactic.Linarith

/-! The numerical consequence of the limiting exterior bound. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter

/-- Under RH and Iwaniec's short-interval estimate, the limsup is at most `0.599162`. -/
theorem limsup_pointwise_average_iwaniec_numeric (rh : RiemannHypothesis)
    (hi : IwaniecShortIntervals) :
    limsup (fun n : ℕ ↦ cutoffAverage n + centralPrimeMass n) atTop ≤ 599162 / 1000000 := by
  have h := fullKernel_exterior_numeric
  rw [fullKernel_exterior_eq_twice_mass] at h
  exact (limsup_pointwise_average_iwaniec rh hi).trans (by linarith only [h])

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.limsup_pointwise_average_iwaniec_numeric'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.limsup_pointwise_average_iwaniec_numeric
