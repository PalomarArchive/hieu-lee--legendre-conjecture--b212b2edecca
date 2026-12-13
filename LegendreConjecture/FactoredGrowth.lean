module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! Logarithmic growth after factoring out finitely many zeros. -/

public section

namespace LegendreConjecture.OneSidedZeros

open scoped BigOperators

/-- The growth of the remaining factor is controlled by the outer sphere bound and the
sum of the multiplicities of the removed factors. -/
theorem factored_growth (f g : ℂ → ℂ) (S : Finset ℂ) (m : ℂ → ℕ)
    (he : ∀ z, f z = (∏ p ∈ S, (z - p) ^ (m p)) * g z)
    (ha : ∀ z, AnalyticAt ℂ g z) {c : ℂ} {r M : ℝ} (hr : 1 ≤ r)
    (hS : ∀ p ∈ S, ‖p - c‖ ≤ 4 * r) (hc : f c ≠ 0)
    (hb : ∀ z ∈ Metric.sphere c (5 * r), ‖f z‖ ≤ Real.exp M)
    {z : ℂ} (hz : z ∈ Metric.ball c (4 * r)) (hn : g z ≠ 0) :
    Real.log ‖g z‖ - Real.log ‖g c‖ ≤ M - Real.log ‖f c‖ + (4 * r) * ∑ p ∈ S, (m p : ℝ) := by
  let P (w : ℂ) : ℝ := ∏ p ∈ S, ‖w - p‖ ^ (m p)
  have hfactor (w : ℂ) : ‖f w‖ = P w * ‖g w‖ := by
    simp only [he w, Complex.norm_mul, Complex.norm_prod, Complex.norm_pow, P]
  have hsphere (w : ℂ) (hw : w ∈ Metric.sphere c (5 * r)) : ‖g w‖ ≤ Real.exp M := by
    have hdist := mem_sphere_iff_norm.mp hw
    have hP : 1 ≤ P w := by
      refine Finset.one_le_prod₀ fun p hp ↦ one_le_pow₀ ?_
      have htriangle := norm_sub_le_norm_sub_add_norm_sub w p c
      linarith only [hr, hdist, hS p hp, htriangle]
    calc
      ‖g w‖ ≤ P w * ‖g w‖ := le_mul_of_one_le_left (norm_nonneg _) hP
      _ = ‖f w‖ := (hfactor w).symm
      _ ≤ Real.exp M := hb w hw
  have hd : Differentiable ℂ g := fun w ↦ (ha w).differentiableAt
  have hbound : ‖g z‖ ≤ Real.exp M :=
    Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd.diffContOnCl
      (fun w hw ↦ hsphere w (Metric.frontier_ball_subset_sphere hw))
      (subset_closure (Metric.ball_subset_ball (by linarith only [hr]) hz))
  have hlogz : Real.log ‖g z‖ ≤ M := by
    simpa only [Real.log_exp] using Real.log_le_log (norm_pos_iff.mpr hn) hbound
  have hne : P c ≠ 0 ∧ ‖g c‖ ≠ 0 := by
    simpa only [hfactor c, mul_ne_zero_iff] using (norm_ne_zero_iff.mpr hc)
  have hlogc : Real.log ‖f c‖ = Real.log (P c) + Real.log ‖g c‖ := by
    rw [hfactor c, Real.log_mul hne.1 hne.2]
  have hP : P c ≤ (4 * r) ^ ∑ p ∈ S, m p := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun p _ ↦ pow_nonneg (norm_nonneg _) _) fun p hp ↦
      pow_le_pow_left₀ (norm_nonneg _) (by simpa only [norm_sub_rev c p] using hS p hp) _
  have hPpos : 0 < P c :=
    lt_of_le_of_ne (Finset.prod_nonneg fun p _ ↦ pow_nonneg (norm_nonneg _) _) hne.1.symm
  have hlogP : Real.log (P c) ≤ (4 * r) * ∑ p ∈ S, (m p : ℝ) := by
    calc
      Real.log (P c) ≤ Real.log ((4 * r) ^ ∑ p ∈ S, m p) := Real.log_le_log hPpos hP
      _ = (∑ p ∈ S, (m p : ℝ)) * Real.log (4 * r) := by rw [Real.log_pow, Nat.cast_sum]
      _ ≤ (4 * r) * ∑ p ∈ S, (m p : ℝ) := by
        rw [mul_comm (4 * r)]
        exact mul_le_mul_of_nonneg_left (Real.log_le_self (by linarith only [hr]))
          (Finset.sum_nonneg fun p _ ↦ Nat.cast_nonneg (m p))
  linarith only [hlogz, hlogc, hlogP]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.factored_growth' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.factored_growth
