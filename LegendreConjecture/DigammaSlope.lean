module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Horizontal derivatives of the log norms of Gamma and its Euler approximants. -/

@[expose] public section

namespace ZetaPrimeTrap

open Complex Filter
open scoped Topology

private theorem log_norm_slope {f : ℂ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' (x : ℂ)) (h₀ : f (x : ℂ) ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ Real.log ‖f (u : ℂ)‖) (f' / f (x : ℂ)).re x := by
  -- Normalization puts the value at 1, where the principal complex logarithm is holomorphic.
  have hnorm := hf.div_const (f (x : ℂ))
  have hone : f (x : ℂ) / f (x : ℂ) = 1 := div_self h₀
  have hslit : f (x : ℂ) / f (x : ℂ) ∈ slitPlane := hone.symm ▸ one_mem_slitPlane
  have hlog := (hnorm.clog hslit).real_of_complex.add_const (Real.log ‖f (x : ℂ)‖)
  simp only [hone, div_one, Complex.log_re] at hlog
  refine hlog.congr_of_eventuallyEq ?_
  filter_upwards [hf.comp_ofReal.continuousAt.eventually_ne h₀] with u hu
  change Real.log ‖f (u : ℂ)‖ =
    Real.log ‖f (u : ℂ) / f (x : ℂ)‖ + Real.log ‖f (x : ℂ)‖
  rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr h₀),
    sub_add_cancel]

theorem gammaSeq_log_slope {x y : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n) :
    HasDerivAt (fun u : ℝ ↦ Real.log ‖Complex.GammaSeq ((u : ℂ) + (y : ℂ) * I) n‖)
      (Real.log n - ∑ j ∈ Finset.range (n + 1), (x + j) / ((x + j)^2 + y^2)) x := by
  have hfactor {u : ℝ} (hu : 0 < u) (j : ℕ) :
      (u : ℂ) + (y : ℂ) * I + j ≠ 0 := by
    intro h
    have hre : u + (j : ℝ) = 0 := by
      simpa [Complex.mul_I_re] using congrArg Complex.re h
    exact (add_pos_of_pos_of_nonneg hu (Nat.cast_nonneg j)).ne' hre
  have hsum : HasDerivAt
      (fun u : ℝ ↦ ∑ j ∈ Finset.range (n + 1), Real.log ‖(u : ℂ) + (y : ℂ) * I + j‖)
      (∑ j ∈ Finset.range (n + 1), (x + j) / ((x + j)^2 + y^2)) x := by
    apply HasDerivAt.fun_sum
    intro j _
    have hj := log_norm_slope (((hasDerivAt_id' (x : ℂ)).add_const ((y : ℂ) * I)).add_const
      (j : ℂ)) (hfactor hx j)
    simpa [one_div, Complex.inv_re, Complex.normSq_apply, Complex.mul_I_re, Complex.mul_I_im,
      pow_two] using hj
  have hlinear := ((hasDerivAt_id' x).mul_const (Real.log n)).add_const
    (Real.log (n.factorial : ℝ))
  have hd := hlinear.sub hsum
  simp only [one_mul] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx] with u hu
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow := (Complex.norm_natCast_cpow_pos_of_pos hn ((u : ℂ) + (y : ℂ) * I)).ne'
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hterms (j : ℕ) : ‖(u : ℂ) + (y : ℂ) * I + j‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (hfactor hu j)
  have hprod : (∏ j ∈ Finset.range (n + 1), ‖(u : ℂ) + (y : ℂ) * I + j‖) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hterms j
  change Real.log ‖Complex.GammaSeq ((u : ℂ) + (y : ℂ) * I) n‖ =
    u * Real.log n + Real.log (n.factorial : ℝ) -
      ∑ j ∈ Finset.range (n + 1), Real.log ‖(u : ℂ) + (y : ℂ) * I + j‖
  rw [GammaSeq, norm_div, norm_mul, Complex.norm_natCast, norm_prod,
    Real.log_div (mul_ne_zero hpow hfac) hprod, Real.log_mul hpow hfac,
    Real.log_prod (fun j _ ↦ hterms j), Complex.norm_natCast_cpow_of_pos hn,
    Real.log_rpow hnR]
  simp

theorem gamma_log_slope {x y : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u : ℝ ↦ Real.log ‖Complex.Gamma ((u : ℂ) + (y : ℂ) * I)‖)
      (Complex.digamma ((x : ℂ) + (y : ℂ) * I)).re x := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hz : 0 < z.re := by simpa [z, Complex.mul_I_re] using hx
  have hΓ := (Complex.hasDerivAt_Gamma_of_re_pos hz).differentiableAt.hasDerivAt
  have hshift : HasDerivAt (fun w : ℂ ↦ Complex.Gamma (w + (y : ℂ) * I))
      (deriv Complex.Gamma z) (x : ℂ) := by
    simpa only [Function.comp_def, mul_one] using
      hΓ.comp (x : ℂ) ((hasDerivAt_id' (x : ℂ)).add_const ((y : ℂ) * I))
  simpa only [Complex.digamma_def, logDeriv_apply] using
    log_norm_slope hshift (Complex.Gamma_ne_zero_of_re_pos hz)

end ZetaPrimeTrap

/-- info: 'ZetaPrimeTrap.gammaSeq_log_slope' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZetaPrimeTrap.gammaSeq_log_slope

/-- info: 'ZetaPrimeTrap.gamma_log_slope' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZetaPrimeTrap.gamma_log_slope
