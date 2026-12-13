module

public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! Jensen's bound for zeta multiplicities inherited by an analytic function. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter MeromorphicOn Metric

/-- Bound the total zeta multiplicity on a finite subset of the inner disk using the
outer boundary bound for an analytic function that locally contains the zeta factor. -/
theorem jensen_zeta_count {f g : ℂ → ℂ} {c : ℂ} {r R M : ℝ} (S : Finset ℂ)
    (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hfc : f c ≠ 0)
    (hb : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) (hS : ∀ z ∈ S, z ∈ closedBall c r)
    (hz : ∀ z ∈ S, z ≠ 1) (hg : ∀ z ∈ S, AnalyticAt ℂ g z)
    (he : ∀ z ∈ S, f =ᶠ[nhds z] (fun w ↦ g w * riemannZeta w)) :
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ)) ≤
      Real.log (M / ‖f c‖) / Real.log (R / r) := by
  classical
  have hR := hr.trans hrR
  have hc : c ∈ closedBall c r := mem_closedBall_self hr.le
  have hfInner : AnalyticOnNhd ℂ f (closedBall c r) := hf.mono (closedBall_subset_closedBall hrR.le)
  let D := MeromorphicOn.divisor f (closedBall c r)
  have hD := D.finiteSupport (isCompact_closedBall c r)
  have hD_nonneg (z : ℂ) : 0 ≤ D z := hfInner.divisor_nonneg z
  have hpoint (z : ℂ) (hzS : z ∈ S) : analyticOrderNatAt riemannZeta z ≤ D z := by
    have hzr := hS z hzS
    have hfinite := hfInner.analyticOrderAt_ne_top_of_isPreconnected
      (convex_closedBall c r).isPreconnected hc hzr
      (by simp [(hfInner c hc).analyticOrderAt_eq_zero.mpr hfc])
    have hza := analyticOn_riemannZeta z (by simpa using hz z hzS)
    have horder : analyticOrderAt f z = analyticOrderAt g z + analyticOrderAt riemannZeta z :=
      (analyticOrderAt_congr (he z hzS)).trans (analyticOrderAt_fun_mul (hg z hzS) hza)
    have hnat : analyticOrderNatAt riemannZeta z ≤ analyticOrderNatAt f z := by
      apply ENat.toNat_le_toNat _ hfinite
      rw [horder]
      exact le_add_of_nonneg_left zero_le
    have hDz : D z = (analyticOrderNatAt f z : ℤ) := by
      change MeromorphicOn.divisor f (closedBall c r) z = _
      rw [hfInner.divisor_apply hzr, ← Nat.cast_analyticOrderNatAt hfinite]
      simp
    rw [hDz]
    exact_mod_cast hnat
  calc
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ)) ≤ ∑ z ∈ S, (D z : ℝ) :=
      Finset.sum_le_sum fun z hzS ↦ by exact_mod_cast hpoint z hzS
    _ ≤ (↑(∑ᶠ z, D z) : ℝ) := by
      have hsum : (∑ z ∈ S, D z) ≤ ∑ᶠ z, D z := by
        rw [finsum_eq_sum_of_support_subset (s := S ∪ hD.toFinset) _
          (fun z hzD ↦ Finset.mem_union_right S (hD.mem_toFinset.mpr hzD))]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun z _ _ ↦ hD_nonneg z
      rw [← Int.cast_sum]
      exact Int.cast_le.mpr hsum
    _ ≤ Real.log (M / ‖f c‖) / Real.log (R / r) := by
      have hJ := AnalyticOnNhd.sum_divisor_le (R := R) (abs_pos.mpr hr.ne')
        (by simpa only [abs_of_pos hr, abs_of_pos hR] using hrR) hM
        (by simpa only [abs_of_pos hR] using hf) hfc
        (by simpa only [abs_of_pos hR] using hb)
      rw [abs_of_pos hr] at hJ
      exact hJ

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.jensen_zeta_count' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.jensen_zeta_count
