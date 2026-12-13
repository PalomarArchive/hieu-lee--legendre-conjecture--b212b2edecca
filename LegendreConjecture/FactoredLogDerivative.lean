module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! A bound for the logarithmic derivative after extracting finitely many factors. -/

public section

namespace LegendreConjecture.OneSidedZeros

/-- The extracted factors contribute at most their total multiplicity times the reciprocal
distance bound to the norm of the logarithmic derivative. -/
theorem factored_log_derivative (f g : ℂ → ℂ) (S : Finset ℂ) (m : ℂ → ℕ)
    (he : ∀ z, f z = (∏ p ∈ S, (z - p) ^ (m p)) * g z)
    {z : ℂ} (hg : AnalyticAt ℂ g z) (hn : g z ≠ 0) {D : ℝ} (hd : 0 < D)
    (hs : ∀ p ∈ S, 1 / D ≤ ‖z - p‖) :
    ‖logDeriv f z‖ ≤ ‖logDeriv g z‖ + D * ∑ p ∈ S, (m p : ℝ) := by
  let factors (p w : ℂ) := (w - p) ^ (m p)
  have hshift (p : ℂ) : DifferentiableAt ℂ (fun w : ℂ ↦ w - p) z :=
    differentiableAt_id.sub_const p
  have hne : ∀ p ∈ S, factors p z ≠ 0 := fun p hp ↦
    pow_ne_zero _ (norm_pos_iff.mp ((one_div_pos.mpr hd).trans_le (hs p hp)))
  have hdiff : ∀ p ∈ S, DifferentiableAt ℂ (factors p) z := fun p _ ↦ (hshift p).pow _
  have hprod_ne : (∏ p ∈ S, factors p) z ≠ 0 := by
    rw [Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr hne
  have hf : f = (∏ p ∈ S, factors p) * g := by
    funext w
    simpa only [Pi.mul_apply, Finset.prod_apply, factors] using he w
  rw [hf, logDeriv_mul z hprod_ne hn (.finsetProd hdiff) hg.differentiableAt,
    logDeriv_prod hne hdiff, add_comm (∑ p ∈ S, logDeriv (factors p) z)]
  refine (norm_add_le _ _).trans (add_le_add_right ((norm_sum_le S _).trans ?_) _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hlog : logDeriv (fun w : ℂ ↦ w - p) z = 1 / (z - p) := by
    simp [logDeriv_apply]
  change ‖logDeriv (fun w : ℂ ↦ (w - p) ^ (m p)) z‖ ≤ D * (m p : ℝ)
  rw [logDeriv_fun_pow (hshift p), hlog, norm_mul, Complex.norm_natCast, one_div, norm_inv,
    mul_comm D]
  exact mul_le_mul_of_nonneg_left (inv_le_of_inv_le₀ hd (by simpa only [one_div] using hs p hp))
    (Nat.cast_nonneg _)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.factored_log_derivative' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.factored_log_derivative
