module

public import LegendreConjecture.GuinandWeil
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positive-axis mollification for tests with absolutely summable zeta transforms. -/

@[expose] public section

noncomputable section

namespace LegendreConjecture.OneSidedZeros

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff Convolution Topology

open scoped Classical in
/-- Absolute spectral weight of the log transform, with the order of each zero. -/
def logResidueNorm (F : ℝ → ℝ) (z : ℂ) : ℝ :=
  if z = 1 then ‖logTransform F z‖ else if riemannZeta z = 0 then
    (analyticOrderNatAt riemannZeta z : ℝ) * ‖logTransform F z‖ else 0

private def mollifier (i : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨(1 / ((i : ℝ) + 1)) / 2, 1 / ((i : ℝ) + 1), by positivity, by
    have h : 0 < (1 : ℝ) / ((i : ℝ) + 1) := by positivity
    linarith⟩

private def shiftMollifier (i : ℕ) (t : ℝ) : ℝ :=
  (mollifier i).normed volume (t - (mollifier i).rOut)

private def smoothLogTest (F : ℝ → ℝ) (i : ℕ) : ℝ → ℝ :=
  (shiftMollifier i ⋆[lsmul ℝ ℝ] F)

private theorem radius_tendsto : Tendsto (fun i ↦ (mollifier i).rOut) atTop (𝓝 0) := by
  exact tendsto_one_div_add_atTop_nhds_zero_nat

private theorem shifted_support (i : ℕ) :
    Function.support (shiftMollifier i) ⊆ Ioo 0 2 := by
  intro t ht
  have hs : t - (mollifier i).rOut ∈ Function.support ((mollifier i).normed volume) := ht
  rw [ContDiffBump.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hs
  have hr : (mollifier i).rOut ≤ 1 := by
    dsimp [mollifier]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by positivity)
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

private theorem compact_shiftMollifier (i : ℕ) : HasCompactSupport (shiftMollifier i) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((shifted_support i).trans Ioo_subset_Icc_self)

private theorem smooth_shiftMollifier (i : ℕ) : ContDiff ℝ ∞ (shiftMollifier i) :=
  (mollifier i).contDiff_normed.comp (contDiff_id.sub contDiff_const)

private theorem smoothLogTest_support {F : ℝ → ℝ} {a A : ℝ}
    (hF : Function.support F ⊆ Ioo a A) (i : ℕ) :
    Function.support (smoothLogTest F i) ⊆ Ioo a (A + 2) := by
  intro t ht
  obtain ⟨x, hx, y, hy, rfl⟩ :=
    MeasureTheory.support_convolution_subset (L := lsmul ℝ ℝ) (μ := volume) ht
  exact ⟨by linarith [(shifted_support i hx).1, (hF hy).1],
    by linarith [(shifted_support i hx).2, (hF hy).2]⟩

private theorem smoothLogTest_apply (F : ℝ → ℝ) (i : ℕ) (x : ℝ) :
    smoothLogTest F i x = ((mollifier i).normed volume ⋆[lsmul ℝ ℝ] F)
      (x - (mollifier i).rOut) := by
  rw [smoothLogTest, convolution_lsmul, convolution_lsmul]
  let r := (mollifier i).rOut
  let f (t : ℝ) := (mollifier i).normed volume t • F ((x - r) - t)
  rw [← integral_sub_right_eq_self f r]
  apply integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  change _ • F (x - t) = _ • F ((x - r) - (t - r))
  rw [show (x - r) - (t - r) = x - t by ring]
  rfl

private theorem tendsto_smoothLogTest {F : ℝ → ℝ} (hF : Continuous F) (x : ℝ) :
    Tendsto (fun i ↦ smoothLogTest F i x) atTop (𝓝 (F x)) := by
  simp_rw [smoothLogTest_apply]
  exact ContDiffBump.convolution_tendsto_right radius_tendsto
    (.of_forall fun _ ↦ hF.aestronglyMeasurable)
    ((hF.tendsto x).comp tendsto_snd) (by simpa using tendsto_const_nhds.sub radius_tendsto)

private def weightedLogTest (z : ℂ) (F : ℝ → ℝ) (x : ℝ) : ℂ :=
  Complex.exp ((z - 1 / 2) * x) * F x

private theorem integrable_weightedLogTest {F : ℝ → ℝ} (hF : Continuous F)
    (hc : HasCompactSupport F) (z : ℂ) : Integrable (weightedLogTest z F) := by
  have hc' : Continuous (weightedLogTest z F) := by
    unfold weightedLogTest
    fun_prop
  exact hc'.integrable_of_hasCompactSupport ((hc.comp_left Complex.ofReal_zero).mul_left)

private theorem logTransform_convolution {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (z : ℂ) :
    logTransform (f ⋆[lsmul ℝ ℝ] g) z = logTransform f z * logTransform g z := by
  change (∫ x, weightedLogTest z (f ⋆[lsmul ℝ ℝ] g) x) = _
  rw [show weightedLogTest z (f ⋆[lsmul ℝ ℝ] g) =
    (weightedLogTest z f ⋆[mul ℝ ℂ] weightedLogTest z g) by
      funext x
      rw [weightedLogTest, convolution_lsmul, convolution_def, ← integral_complex_ofReal,
        ← integral_const_mul]
      apply integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp only [weightedLogTest, smul_eq_mul, Complex.ofReal_mul]
      change _ = ((Complex.exp ((z - 1 / 2) * t)) * (f t : ℂ)) *
        (Complex.exp ((z - 1 / 2) * ((x - t : ℝ) : ℂ)) * (g (x - t) : ℂ))
      rw [mul_mul_mul_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring]
  exact integral_convolution (mul ℝ ℂ) (integrable_weightedLogTest hf hfc z)
    (integrable_weightedLogTest hg hgc z)

private theorem logTransform_shiftMollifier_bound (i : ℕ) {z : ℂ} (hz : z.re ≤ 1) :
    ‖logTransform (shiftMollifier i) z‖ ≤ Real.exp 1 := by
  have hφ (x : ℝ) : 0 ≤ shiftMollifier i x :=
    (mollifier i).nonneg_normed (x - (mollifier i).rOut)
  have hi : Integrable (shiftMollifier i) :=
    (smooth_shiftMollifier i).continuous.integrable_of_hasCompactSupport (compact_shiftMollifier i)
  have hnorm : ∫ x, shiftMollifier i x = 1 := by
    change (∫ x, (mollifier i).normed volume (x - (mollifier i).rOut)) = 1
    rw [integral_sub_right_eq_self]
    exact (mollifier i).integral_normed
  calc
    _ ≤ ∫ x, Real.exp 1 * shiftMollifier i x := by
      refine norm_integral_le_of_norm_le (hi.const_mul _) (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ Function.support (shiftMollifier i)
      · obtain ⟨hx₀, hx₂⟩ := shifted_support i hx
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hφ x), Complex.norm_exp]
        apply mul_le_mul_of_nonneg_right _ (hφ x)
        apply Real.exp_le_exp.mpr
        have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
        simp only [hhalf, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
        exact (mul_le_mul_of_nonneg_right (by linarith : z.re - 1 / 2 ≤ 1 / 2) hx₀.le).trans
          (by linarith)
      · simp [Function.notMem_support.mp hx]
    _ = _ := by rw [integral_const_mul, hnorm, mul_one]

private theorem tendsto_logTransform_shiftMollifier (z : ℂ) :
    Tendsto (fun i ↦ logTransform (shiftMollifier i) z) atTop (𝓝 1) := by
  let a : ℂ := z - 1 / 2
  let f (x : ℝ) := Complex.exp (-a * x)
  have hf : Continuous f := by unfold f; fun_prop
  have hconv := ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := (volume : Measure ℝ)) radius_tendsto hf 0
  have hconv' : Tendsto (fun i ↦ ((mollifier i).normed volume ⋆[lsmul ℝ ℝ] f) 0)
      atTop (𝓝 1) := by
    simpa [f] using hconv
  have hexp : Tendsto (fun i ↦ Complex.exp (a * ((mollifier i).rOut : ℂ))) atTop (𝓝 1) := by
    have hc : Continuous (fun x : ℝ ↦ Complex.exp (a * x)) := by fun_prop
    have h := (hc.tendsto 0).comp radius_tendsto
    change Tendsto (fun i ↦ Complex.exp (a * ((mollifier i).rOut : ℂ))) atTop
      (𝓝 (Complex.exp (a * ((0 : ℝ) : ℂ)))) at h
    simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] using h
  convert hexp.mul hconv' using 1
  · funext i
    rw [logTransform, convolution_lsmul, ← integral_const_mul]
    let r := (mollifier i).rOut
    let g (t : ℝ) := Complex.exp (a * r) * ((mollifier i).normed volume t • f (0 - t))
    rw [← integral_sub_right_eq_self g r]
    apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [shiftMollifier, g, f, r, zero_sub, Complex.real_smul, Complex.ofReal_neg,
      Complex.ofReal_sub]
    rw [mul_comm (↑((mollifier i).normed volume (x - (mollifier i).rOut)) : ℂ),
      ← mul_assoc, ← Complex.exp_add]
    congr 2
    unfold a
    ring
  · simp

/-- The positive-log-axis formula extends to a continuous compact test once its
complex transforms, weighted by zeta multiplicity, are absolutely summable. -/
theorem guinand_weil_of_summable_logResidueNorm {F : ℝ → ℝ} (hF : Continuous F)
    {a A : ℝ} (ha : 0 < a) (hs : Function.support F ⊆ Ioo a A)
    (hR : Summable (logResidueNorm F)) :
    HasSum (realResidue (logTransform F))
      (∑' m : ℕ, ArithmeticFunction.vonMangoldt m / Real.sqrt m * F (Real.log m)) := by
  classical
  have hc : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (hs.trans Ioo_subset_Icc_self)
  let G := smoothLogTest F
  have hG (i : ℕ) := smoothLogTest_support hs i
  have hGc (i : ℕ) : HasCompactSupport (G i) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((hG i).trans Ioo_subset_Icc_self)
  have hGs (i : ℕ) : ContDiff ℝ ∞ (G i) :=
    (compact_shiftMollifier i).contDiff_convolution_left (lsmul ℝ ℝ) (smooth_shiftMollifier i)
      (hF.integrable_of_hasCompactSupport hc).locallyIntegrable
  have ht (i : ℕ) (z : ℂ) :
      logTransform (G i) z = logTransform (shiftMollifier i) z * logTransform F z :=
    logTransform_convolution (smooth_shiftMollifier i).continuous hF (compact_shiftMollifier i) hc z
  have hpos (i : ℕ) (x : ℝ) (hx : x ≤ 0) : G i x = 0 :=
    Function.notMem_support.mp (fun h ↦ (not_lt_of_ge (hx.trans ha.le)) (hG i h).1)
  let residue (H : ℝ → ℝ) := realResidue (logTransform H)
  have hr (i : ℕ) : HasSum (residue (G i))
      (∑' m : ℕ, ArithmeticFunction.vonMangoldt m / Real.sqrt m * G i (Real.log m)) :=
    guinand_weil (hGs i) (hGc i) (hpos i)
  have hRbound (i : ℕ) (z : ℂ) : ‖residue (G i) z‖ ≤ Real.exp 1 * logResidueNorm F z := by
    have hbound (hz : z.re ≤ 1) :
        ‖(logTransform (G i) z).re‖ ≤ Real.exp 1 * ‖logTransform F z‖ := by
      apply (Complex.abs_re_le_norm _).trans
      rw [ht, norm_mul]
      exact mul_le_mul_of_nonneg_right (logTransform_shiftMollifier_bound i hz) (norm_nonneg _)
    by_cases h₁ : z = 1
    · subst z
      simpa [residue, realResidue, logResidueNorm] using hbound (by simp)
    · by_cases hz : riemannZeta z = 0
      · simp only [residue, realResidue, logResidueNorm, ite_eq_right h₁, ite_eq_left hz, norm_mul,
          norm_neg, Real.norm_natCast]
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hbound (le_of_not_gt (fun h ↦
          riemannZeta_ne_zero_of_one_lt_re h hz))) (Nat.cast_nonneg _)
      · simp [residue, realResidue, logResidueNorm, h₁, hz]
  have hRlim (z : ℂ) : Tendsto (fun i ↦ residue (G i) z) atTop (𝓝 (residue F z)) := by
    have h := (Complex.continuous_re.tendsto _).comp
      ((tendsto_logTransform_shiftMollifier z).mul
        (tendsto_const_nhds (x := logTransform F z)))
    simp only [one_mul, Function.comp_def, ← ht] at h
    by_cases h₁ : z = 1
    · simpa [residue, realResidue, h₁] using h
    · by_cases hz : riemannZeta z = 0
      · simpa [residue, realResidue, h₁, hz] using
          h.const_mul (-(analyticOrderNatAt riemannZeta z : ℝ))
      · simp [residue, realResidue, h₁, hz]
  have hlim := tendsto_tsum_of_dominated_convergence (hR.mul_left (Real.exp 1))
    hRlim (.of_forall hRbound)
  have hsum : Summable (residue F) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_ hR
    intro z
    by_cases h₁ : z = 1
    · simpa [residue, realResidue, logResidueNorm, h₁] using
        Complex.abs_re_le_norm (logTransform F z)
    · by_cases hz : riemannZeta z = 0
      · simp only [residue, realResidue, logResidueNorm, ite_eq_right h₁, ite_eq_left hz, norm_mul,
          norm_neg, Real.norm_natCast]
        exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Nat.cast_nonneg _)
      · simp [residue, realResidue, logResidueNorm, h₁, hz]
  let N := ⌈Real.exp (A + 2)⌉₊
  let weight (H : ℝ → ℝ) (m : ℕ) := ArithmeticFunction.vonMangoldt m / Real.sqrt m * H (Real.log m)
  have hfin {H : ℝ → ℝ} (hH : Function.support H ⊆ Ioo a (A + 2)) :
      ∑' m, weight H m = ∑ m ∈ Finset.range N, weight H m := by
    refine tsum_eq_sum fun m hm ↦ ?_
    by_cases h0 : m = 0
    · simp [weight, h0]
    have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hmN : N ≤ m := Nat.le_of_not_gt (fun h ↦ hm (Finset.mem_range.mpr h))
    have hlog : A + 2 ≤ Real.log (m : ℝ) := by
      apply (Real.le_log_iff_exp_le hmR).mpr
      exact (Nat.le_ceil _).trans (by exact_mod_cast hmN)
    have hz : H (Real.log m) = 0 :=
      Function.notMem_support.mp (fun h ↦ (not_lt_of_ge hlog) (hH h).2)
    simp [weight, hz]
  have hlim' : Tendsto (fun i ↦ ∑ m ∈ Finset.range N, weight (G i) m) atTop
      (𝓝 (∑ m ∈ Finset.range N, weight F m)) :=
    tendsto_finsetSum _ fun m _ ↦ (tendsto_smoothLogTest hF (Real.log m)).const_mul _
  have he : ∑' z, residue F z = ∑ m ∈ Finset.range N, weight F m :=
    tendsto_nhds_unique hlim (hlim'.congr fun i ↦ (hfin (hG i)).symm.trans (hr i).tsum_eq.symm)
  rw [hfin (hs.trans (Ioo_subset_Ioo_right (le_add_of_nonneg_right (by norm_num))))]
  exact hsum.hasSum_iff.mpr he

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.guinand_weil_of_summable_logResidueNorm' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.guinand_weil_of_summable_logResidueNorm
