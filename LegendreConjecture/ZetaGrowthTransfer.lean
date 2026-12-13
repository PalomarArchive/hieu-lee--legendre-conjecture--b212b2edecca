module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! Transfer bounds for the Riemann zeta function via its functional equation. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Complex

private theorem norm_cos_le_exp_norm (z : ℂ) : ‖cos z‖ ≤ Real.exp ‖z‖ := by
  have hpos : ‖exp (z * I)‖ ≤ Real.exp ‖z‖ := by
    simpa only [norm_mul, norm_I, mul_one] using norm_exp_le_exp_norm (z * I)
  have hneg : ‖exp (-z * I)‖ ≤ Real.exp ‖z‖ := by
    simpa only [norm_mul, norm_I, norm_neg, mul_one] using norm_exp_le_exp_norm (-z * I)
  rw [Complex.cos, norm_div, Complex.norm_two, div_le_iff₀ (by norm_num)]
  linarith [norm_add_le (exp (z * I)) (exp (-z * I))]

/-- Strip, absolute-convergence, and Gamma bounds imply quadratic exponential growth for
the zeta function multiplied by its pole factor. -/
theorem zeta_growth_transfer {K A : ℝ} (hK : 1 ≤ K) (hA : 1 ≤ A)
    (hstrip : ∀ s : ℂ, -(1 / 4 : ℝ) ≤ s.re → s.re ≤ 1 / 2 →
      ‖riemannZeta s‖ ≤ K * (1 + ‖s‖) ^ 2)
    (habs : ∀ s : ℂ, 5 / 4 ≤ s.re → ‖riemannZeta s‖ ≤ K)
    (hgamma : ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re →
      ‖Gamma s‖ ≤ Real.exp (A * (1 + ‖s‖) ^ 2)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℂ, s ≠ 1 →
      ‖(s - 1) * riemannZeta s‖ ≤ Real.exp (C * (1 + ‖s‖) ^ 2) := by
  let base : ℂ := 2 * (Real.pi : ℂ)
  let halfPi : ℂ := (Real.pi : ℂ) / 2
  let C := 1 + ‖log base‖ + 9 * A + ‖halfPi‖ + 4 * K
  have hK_nonneg : 0 ≤ K := zero_le_one.trans hK
  have hA_nonneg : 0 ≤ A := zero_le_one.trans hA
  have hC : 1 + 4 * K ≤ C := by
    dsimp [C]
    linarith [norm_nonneg (log base), norm_nonneg halfPi]
  refine ⟨C, by linarith, ?_⟩
  intro s hs
  let r := 1 + ‖s‖
  have hr : 1 ≤ r := le_add_of_nonneg_right (norm_nonneg s)
  have hr₂ : r ≤ r ^ 2 := by nlinarith only [hr, sq_nonneg (r - 1)]
  have htwo : (2 : ℝ) ≤ Real.exp (r ^ 2) := by linarith [Real.add_one_le_exp (r ^ 2)]
  have hzeta (z : ℂ) (hz : (-(1 / 4 : ℝ) ≤ z.re ∧ z.re ≤ 1 / 2) ∨ 5 / 4 ≤ z.re)
      (hnorm : 1 + ‖z‖ ≤ 2 * r) : ‖riemannZeta z‖ ≤ Real.exp (4 * K * r ^ 2) := by
    have hp : 1 ≤ (1 + ‖z‖) ^ 2 := by nlinarith [norm_nonneg z, sq_nonneg ‖z‖]
    have hbound : ‖riemannZeta z‖ ≤ K * (1 + ‖z‖) ^ 2 := by
      rcases hz with ⟨hlo, hhi⟩ | habsolute
      · exact hstrip z hlo hhi
      · exact (habs z habsolute).trans (le_mul_of_one_le_right hK_nonneg hp)
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖z‖) hnorm 2
    calc
      ‖riemannZeta z‖ ≤ K * (1 + ‖z‖) ^ 2 := hbound
      _ ≤ K * (2 * r) ^ 2 := mul_le_mul_of_nonneg_left hsq hK_nonneg
      _ = 4 * K * r ^ 2 := by ring
      _ ≤ Real.exp (4 * K * r ^ 2) := by linarith [Real.add_one_le_exp (4 * K * r ^ 2)]
  have hnorm : ‖s - 1‖ ≤ r := by simpa [r, add_comm] using norm_sub_le s 1
  change ‖(s - 1) * riemannZeta s‖ ≤ Real.exp (C * r ^ 2)
  by_cases hcovered : (-(1 / 4 : ℝ) ≤ s.re ∧ s.re ≤ 1 / 2) ∨ 5 / 4 ≤ s.re
  · have hpole : ‖s - 1‖ ≤ Real.exp (r ^ 2) := by
      linarith [Real.add_one_le_exp (r ^ 2)]
    calc
      ‖(s - 1) * riemannZeta s‖ = ‖s - 1‖ * ‖riemannZeta s‖ := norm_mul _ _
      _ ≤ Real.exp (r ^ 2) * Real.exp (4 * K * r ^ 2) := by
        gcongr
        exact hzeta s hcovered (by change r ≤ 2 * r; linarith)
      _ ≤ Real.exp (C * r ^ 2) := by
        rw [← Real.exp_add, Real.exp_le_exp, ← one_add_mul]
        exact mul_le_mul_of_nonneg_right hC (sq_nonneg r)
  · let w := 1 - s
    have hwre : w.re = 1 - s.re := by simp [w, sub_re]
    have hs_hi : s.re < 5 / 4 := lt_of_not_ge (fun h ↦ hcovered (Or.inr h))
    have hw_lo : -(1 / 4 : ℝ) < w.re := by rw [hwre]; linarith
    have hw_covered : (-(1 / 4 : ℝ) ≤ w.re ∧ w.re ≤ 1 / 2) ∨ 5 / 4 ≤ w.re := by
      by_cases hs_lo : -(1 / 4 : ℝ) ≤ s.re
      · have hs_mid : 1 / 2 < s.re := lt_of_not_ge (fun h ↦ hcovered (Or.inl ⟨hs_lo, h⟩))
        exact Or.inl ⟨hw_lo.le, by rw [hwre]; linarith⟩
      · exact Or.inr (by rw [hwre]; linarith [lt_of_not_ge hs_lo])
    have hw0 : w ≠ 0 := sub_ne_zero.mpr hs.symm
    have hw_poles (n : ℕ) : w ≠ -(n : ℂ) := by
      cases n with
      | zero => simpa using hw0
      | succ n =>
        intro heq
        have hre := congrArg Complex.re heq
        rw [neg_re, natCast_re, Nat.cast_succ] at hre
        linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw1 : w ≠ 1 := by
      intro heq
      have hre := congrArg Complex.re heq
      simp only [hwre, one_re] at hre
      have hs_zero : s.re = 0 := by linarith
      exact hcovered (Or.inl (by norm_num [hs_zero]))
    have hsw : s - 1 = -w := by dsimp [w]; ring
    have hwnorm : ‖w‖ ≤ r := by rw [← norm_neg w, ← hsw]; exact hnorm
    have hgamma_bound : ‖Gamma (w + 1)‖ ≤ Real.exp (9 * A * r ^ 2) := by
      have hre : (1 / 2 : ℝ) ≤ (w + 1).re := by rw [add_re, one_re]; linarith
      have hnorm_add : ‖w + 1‖ ≤ ‖w‖ + 1 := by simpa using norm_add_le w 1
      have hwr : 1 + ‖w + 1‖ ≤ 3 * r := by linarith
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖w + 1‖) hwr 2
      refine (hgamma _ hre).trans (Real.exp_le_exp.mpr ?_)
      calc
        A * (1 + ‖w + 1‖) ^ 2 ≤ A * (3 * r) ^ 2 := mul_le_mul_of_nonneg_left hsq hA_nonneg
        _ = 9 * A * r ^ 2 := by ring
    have hbase : base ≠ 0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hpow : ‖base ^ (-w)‖ ≤ Real.exp (‖log base‖ * r ^ 2) := by
      rw [cpow_def_of_ne_zero hbase]
      refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_left (hwnorm.trans hr₂) (norm_nonneg _)
    have hcos : ‖cos ((Real.pi : ℂ) * w / 2)‖ ≤ Real.exp (‖halfPi‖ * r ^ 2) := by
      rw [show (Real.pi : ℂ) * w / 2 = halfPi * w by dsimp [halfPi]; ring]
      refine (norm_cos_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hwnorm.trans hr₂) (norm_nonneg _)
    have hfe := riemannZeta_one_sub hw_poles hw1
    change riemannZeta (1 - w) =
      2 * base ^ (-w) * Gamma w * cos ((Real.pi : ℂ) * w / 2) * riemannZeta w at hfe
    rw [show 1 - w = s by dsimp [w]; ring] at hfe
    calc
      ‖(s - 1) * riemannZeta s‖ =
          2 * ‖base ^ (-w)‖ * ‖Gamma (w + 1)‖ *
            ‖cos ((Real.pi : ℂ) * w / 2)‖ * ‖riemannZeta w‖ := by
        rw [hfe, hsw, Gamma_add_one w hw0]
        simp only [norm_mul, norm_neg, Complex.norm_two]
        ring
      _ ≤ Real.exp (r ^ 2) * Real.exp (‖log base‖ * r ^ 2) * Real.exp (9 * A * r ^ 2) *
          Real.exp (‖halfPi‖ * r ^ 2) * Real.exp (4 * K * r ^ 2) := by
        gcongr
        exact hzeta w hw_covered (by linarith)
      _ = Real.exp (C * r ^ 2) := by
        simp only [← Real.exp_add]
        congr 1
        dsimp [C]
        ring

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.zeta_growth_transfer' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.zeta_growth_transfer
