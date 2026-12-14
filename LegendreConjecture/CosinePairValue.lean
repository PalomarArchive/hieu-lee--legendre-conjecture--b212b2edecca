module

public import LegendreConjecture.CosineRankTransfer
public import LegendreConjecture.CosineVertical
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! The positive-ordinate residue in terms of the normalized cosine profile. -/

@[expose] public section

noncomputable section

namespace LegendreConjecture.ExactCosineCriterion

open MeasureTheory OneSidedZeros Real

theorem pairedCosineResidue_eq_profile (rh : RiemannHypothesis) (n : ℕ) {z : ℂ}
    (hz : riemannZeta z = 0) (hpos : 0 < z.im) :
    pairedCosineResidue n 1 z = 4 * windowRadius n * (analyticOrderNatAt riemannZeta z : ℝ) *
      cos (z.im * log (squareCenter n)) *
        ∫ t in (0 : ℝ)..1, verticalProfile n t * sinc t * cos (windowRadius n * z.im * t) := by
  let w := windowRadius n
  let L := log (squareCenter n)
  let γ := z.im
  let F (y : ℝ) := cosineAxisTest n 1 y * cos (γ * y)
  let G (t : ℝ) := verticalProfile n t * sinc t
  let f (t : ℝ) := G t * cos (γ * (L + w * t))
  have hscaled (t : ℝ) : F (L + w * t) = f t := by
    dsimp only [F, f, L]
    rw [cosineAxisTest_one]
    have ht : w * t / windowRadius n = t :=
      mul_div_cancel_left₀ t (windowRadius_pos n).ne'
    simp only [P, ht, G, verticalProfile, w]
    ring
  have hchange : (∫ y in L - w..L + w, F y) = w * ∫ t in (-1 : ℝ)..1, f t := by
    simpa only [hscaled, mul_neg, mul_one, ← sub_eq_add_neg, smul_eq_mul] using
      (intervalIntegral.smul_integral_comp_add_mul (a := (-1 : ℝ)) (b := 1) F w L).symm
  have hG : Continuous G := (verticalProfile_continuous n).mul continuous_sinc
  have hf : Continuous f := by
    unfold f
    exact hG.mul (by fun_prop)
  have hfold : (∫ t in (-1 : ℝ)..1, f t) = ∫ t in (0 : ℝ)..1, f (-t) + f t := by
    have hreflect : IntervalIntegrable (fun t ↦ f (-t)) volume 0 1 :=
      (hf.comp continuous_neg).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-1) 0)
      (hf.intervalIntegrable 0 1),
      intervalIntegral.integral_add hreflect (hf.intervalIntegrable 0 1),
      intervalIntegral.integral_comp_neg, neg_zero]
  have hG_even : G.Even := by
    intro t
    simp only [G, verticalProfile_even n t, sinc_neg]
  have hcos (t : ℝ) : f (-t) + f t = (2 * cos (γ * L)) * (G t * cos (w * γ * t)) := by
    have hneg : γ * (L + w * -t) = γ * L - w * γ * t := by ring
    have hadd : γ * (L + w * t) = γ * L + w * γ * t := by ring
    simp only [f, hG_even t, hneg, hadd, cos_sub, cos_add]
    ring
  rw [pairedCosineResidue_eq_integral rh n 1 hz hpos]
  change 2 * (analyticOrderNatAt riemannZeta z : ℝ) * (∫ y in L - w..L + w, F y) =
    4 * w * (analyticOrderNatAt riemannZeta z : ℝ) * cos (γ * L) *
      ∫ t in (0 : ℝ)..1, G t * cos (w * γ * t)
  rw [hchange, hfold]
  simp_rw [hcos]
  rw [intervalIntegral.integral_const_mul]
  ring

end LegendreConjecture.ExactCosineCriterion

/-- info: 'LegendreConjecture.ExactCosineCriterion.pairedCosineResidue_eq_profile' depends on
    axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.ExactCosineCriterion.pairedCosineResidue_eq_profile
