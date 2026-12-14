module

public import LegendreConjecture.CosineExplicit
public import LegendreConjecture.CosineResidues
import LegendreConjecture.ReflectedZeros
import LegendreConjecture.ZetaHalfValue
import LegendreConjecture.TrivialMultiplicity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Guinand–Weil samples for the exact sinc rank criterion. -/

@[expose] public section

noncomputable section

namespace LegendreConjecture.ExactCosineCriterion

open MeasureTheory OneSidedZeros PrimePowerFilter Real

/-- Signed spectral sample, including the pole and the trivial zeros. -/
def cosineResidueSample (n : ℕ) (b : ℝ) : ℝ :=
  ∑' z : ℂ, realResidue (logTransform (cosineAxisTest n b)) z

theorem cosineResidueSample_odd (n : ℕ) : Function.Odd (cosineResidueSample n) := by
  intro b
  rw [cosineResidueSample, cosineResidueSample, ← tsum_neg]
  apply tsum_congr
  intro z
  have h : logTransform (cosineAxisTest n (-b)) z = -logTransform (cosineAxisTest n b) z := by
    simp only [logTransform, cosineAxisTest_neg, Complex.ofReal_neg, mul_neg, integral_neg]
  classical
  by_cases h₁ : z = 1
  · subst z
    simp [realResidue, h]
  · by_cases hz : riemannZeta z = 0 <;> simp [realResidue, h₁, hz, h]

/-- Guinand–Weil applied to the actual compact sinc-notch test at parameter b. -/
theorem hasSum_cosineResidue {n : ℕ} (hn : 2 ≤ n) {b : ℝ}
    (hs : Summable (logResidueNorm (cosineAxisTest n b))) :
    HasSum (realResidue (logTransform (cosineAxisTest n b)))
      (∑ i, cosineSampleWeight n i * (b * sinc (b * cosineSampleOffset n i))) := by
  rw [← cosineAxisTest_prime_samples hn]
  exact guinand_weil_of_summable_logResidueNorm (cosineAxisTest_continuous n b)
    (cosineAxisTest_lower_edge_pos hn) (cosineAxisTest_support n b) hs

/-- Absolute convergence at the first 4n − 1 samples supplies the exact prime count. -/
theorem rank_cosineResidueSample {n : ℕ} (hn : 2 ≤ n)
    (hs : ∀ b : ℤ, 1 ≤ b → b ≤ 4 * (n : ℤ) - 1 →
      Summable (logResidueNorm (cosineAxisTest n (b : ℝ)))) :
    (sampleMatrix n (cosineResidueSample n)).rank = (primesBetweenSquares n).card := by
  apply rank_sampleMatrix hn (cosineResidueSample_odd n)
  intro b hb hb'
  exact (hasSum_cosineResidue hn (hs b hb hb')).tsum_eq

private theorem hasSum_cosineResidue_one {n : ℕ} (hn : 2 ≤ n)
    (hs : Summable (logResidueNorm (cosineAxisTest n 1))) :
    HasSum (realResidue (logTransform (cosineAxisTest n 1)))
      (∑ m ∈ Finset.Ioo (n ^ 2) ((n + 1) ^ 2), arithmeticWeight n m *
        ArithmeticFunction.vonMangoldt m * notch n m) := by
  rw [← cosineAxisTest_prime_one hn]
  exact guinand_weil_of_summable_logResidueNorm (cosineAxisTest_continuous n 1)
    (cosineAxisTest_lower_edge_pos hn) (cosineAxisTest_support n 1) hs

/-- The sample at one gives the filtered von Mangoldt sum in the existing criterion. -/
theorem cosineResidueSample_one {n : ℕ} (hn : 2 ≤ n)
    (hs : Summable (logResidueNorm (cosineAxisTest n 1))) :
    cosineResidueSample n 1 =
      ∑ m ∈ Finset.Ioo (n ^ 2) ((n + 1) ^ 2), arithmeticWeight n m *
        ArithmeticFunction.vonMangoldt m * notch n m :=
  (hasSum_cosineResidue_one hn hs).tsum_eq

/-- Positivity of the signed spectral sample detects an interior prime. -/
theorem cosineResidueSample_one_pos_iff_exists_prime {n : ℕ} (hn : 2 ≤ n)
    (hs : Summable (logResidueNorm (cosineAxisTest n 1))) :
    0 < cosineResidueSample n 1 ↔ ∃ p ∈ Finset.Ioo (n ^ 2) ((n + 1) ^ 2), p.Prime := by
  rw [cosineResidueSample_one hn hs]
  exact weighted_sum_pos_iff_exists_prime hn (arithmeticWeight n)
    (fun _ ↦ arithmeticWeight_pos)

open Set

private theorem cosineTransform_re (n : ℕ) (b : ℝ) (z : ℂ) :
    (logTransform (cosineAxisTest n b) z).re =
      ∫ y in log (squareCenter n) - windowRadius n..log (squareCenter n) + windowRadius n,
        cosineAxisTest n b y * (exp ((z.re - 1 / 2) * y) * cos (z.im * y)) := by
  let F (y : ℝ) : ℂ := Complex.exp ((z - 1 / 2) * y) * cosineAxisTest n b y
  have hF : Continuous F := by
    unfold F
    have := cosineAxisTest_continuous n b
    fun_prop
  have hI := hF.integrable_of_hasCompactSupport (μ := volume)
    (((cosineAxisTest_compact n b).comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_left)
  change (∫ y, F y).re = _
  have hre : (∫ y, F y).re = ∫ y, (F y).re := (integral_re hI).symm
  rw [hre]
  have hw := windowRadius_pos n
  have hle : log (squareCenter n) - windowRadius n ≤
      log (squareCenter n) + windowRadius n := by linarith
  rw [intervalIntegral.integral_of_le hle, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioc (log (squareCenter n) - windowRadius n) (log (squareCenter n) + windowRadius n))
    (f := fun y ↦ (F y).re)]
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro y _
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    simp [F, hhalf, Complex.mul_re, Complex.mul_im, Complex.exp_re, mul_comm]
  · intro y hy
    have hzero : cosineAxisTest n b y = 0 :=
      Function.notMem_support.mp (fun h ↦ hy (Ioo_subset_Ioc_self (cosineAxisTest_support n b h)))
    simp [F, hzero]

private theorem continuous_P (n : ℕ) : Continuous (P n) :=
  ((cosineAxisTest_continuous n 1).comp (continuous_const.add continuous_id)).congr
    (cosineAxisTest_one n)

private def trivialPoint (k : ℕ) : ℂ := -2 * ((k : ℂ) + 1)

private theorem trivialPoint_injective : Function.Injective trivialPoint := by
  intro k j h
  unfold trivialPoint at h
  exact_mod_cast add_right_cancel (mul_left_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0) h)

private theorem trivialPoint_ne_one (k : ℕ) : trivialPoint k ≠ 1 := by
  intro he
  have h := congrArg Complex.re he
  simp [trivialPoint] at h
  linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem cosine_residue_pole (n : ℕ) :
    (logTransform (cosineAxisTest n 1) 1).re =
      ∫ v in (-windowRadius n)..windowRadius n,
        P n v * exp ((log (squareCenter n) + v) / 2) := by
  let L := log (squareCenter n)
  let w := windowRadius n
  let f (y : ℝ) := cosineAxisTest n 1 y * exp ((1 - 1 / 2) * y)
  rw [cosineTransform_re]
  simp only [Complex.one_re, Complex.one_im, zero_mul, cos_zero, mul_one]
  change (∫ y in L - w..L + w, f y) = _
  calc
    _ = ∫ v in (-w)..w, f (L + v) := by
      simpa only [sub_eq_add_neg] using
        (intervalIntegral.integral_comp_add_left (a := -w) (b := w) f L).symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro v _
      dsimp only [f, L]
      rw [cosineAxisTest_one]
      congr 2
      ring

private theorem cosine_residue_trivial {n : ℕ} (hn : 2 ≤ n) :
    HasSum (fun k ↦ (logTransform (cosineAxisTest n 1) (trivialPoint k)).re)
      (∫ v in (-windowRadius n)..windowRadius n,
        let u := log (squareCenter n) + v
        P n v * (exp (-(u / 2)) / (exp (2 * u) - 1))) := by
  let L := log (squareCenter n)
  let w := windowRadius n
  let u (v : ℝ) := L + v
  let q (v : ℝ) := exp (-2 * u v)
  let a (v : ℝ) := P n v * exp (-(u v / 2)) * q v
  have hP := continuous_P n
  have hq : Continuous q := by unfold q u; fun_prop
  have ha : Continuous a := by unfold a u; fun_prop
  have hq0 (v : ℝ) : 0 ≤ q v := (exp_pos _).le
  have hq1 : q (-w) < 1 := exp_lt_one_iff.mpr (by
    have h := cosineAxisTest_lower_edge_pos hn
    change 0 < L - w at h
    dsimp [q, u]
    linarith)
  have hq_le (v : ℝ) (hv : v ∈ uIoc (-w) w) : q v ≤ q (-w) := by
    rw [uIoc_of_le (by have := windowRadius_pos n; dsimp [w]; linarith)] at hv
    exact exp_le_exp.mpr (by dsimp [u]; linarith [hv.1])
  obtain ⟨B, hB⟩ := (isCompact_uIcc (a := -w) (b := w)).bddAbove_image ha.norm.continuousOn
  have hterm (k : ℕ) :
      (logTransform (cosineAxisTest n 1) (trivialPoint k)).re =
        ∫ v in (-w)..w, a v * q v ^ k := by
    rw [cosineTransform_re]
    simp only [trivialPoint, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.add_re, Complex.add_im, Complex.natCast_re,
      Complex.natCast_im, Complex.one_re, Complex.one_im, neg_zero, zero_add, mul_zero,
      zero_mul, sub_zero, cos_zero, mul_one]
    change (∫ y in L - w..L + w, _) = _
    rw [show L - w = L + -w by ring, ← intervalIntegral.integral_comp_add_left]
    apply intervalIntegral.integral_congr
    intro v _
    change cosineAxisTest n 1 (L + v) * exp ((-2 * ((k : ℝ) + 1) - 1 / 2) * (L + v)) =
      a v * q v ^ k
    rw [show L + v = log (squareCenter n) + v by rfl, cosineAxisTest_one]
    simp only [a, q, mul_assoc, ← exp_nat_mul, ← exp_add]
    congr 2
    dsimp [u, L]
    ring
  simp_rw [hterm]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k (_ : ℝ) ↦ B * q (-w) ^ k) (fun k ↦ (ha.mul (hq.pow k)).aestronglyMeasurable)
    ?_ ?_ intervalIntegrable_const ?_
  · intro k
    refine ae_of_all _ fun v hv ↦ ?_
    have hvB : ‖a v‖ ≤ B := hB ⟨v, uIoc_subset_uIcc hv, rfl⟩
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (hq0 v) k)]
    exact mul_le_mul hvB (pow_le_pow_left₀ (hq0 v) (hq_le v hv) k)
      (pow_nonneg (hq0 v) k) ((norm_nonneg _).trans hvB)
  · exact ae_of_all _ (fun _ _ ↦ ((hasSum_geometric_of_lt_one (hq0 (-w)) hq1).mul_left B).summable)
  · refine ae_of_all _ fun v hv ↦ ?_
    let e := exp (2 * u v)
    have he := (exp_pos (2 * u v)).ne'
    have hqi : q v = e⁻¹ := by simp [q, e, ← exp_neg]
    have heq : q v * (1 - q v)⁻¹ = (e - 1)⁻¹ := by
      rw [hqi, show 1 - e⁻¹ = (e - 1) / e by rw [sub_div, div_self he, one_div],
        inv_div, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ he, one_mul]
    change HasSum (fun k : ℕ ↦ a v * q v ^ k) (P n v * (exp (-(u v / 2)) / (e - 1)))
    rw [show P n v * (exp (-(u v / 2)) / (e - 1)) = a v * (1 - q v)⁻¹ by
      dsimp only [a]
      rw [mul_assoc _ (q v), heq, mul_assoc, div_eq_mul_inv]]
    exact (hasSum_geometric_of_lt_one (hq0 v) ((hq_le v hv).trans_lt hq1)).mul_left (a v)

open scoped Classical in
/-- Positive-ordinate spectral contribution. Each point carries the integral of
the actual compact cosine test, multiplied by twice its analytic multiplicity. -/
def pairedCosineResidue (n : ℕ) (b : ℝ) (z : ℂ) : ℝ :=
  if riemannZeta z = 0 ∧ 0 < z.im then
    2 * (analyticOrderNatAt riemannZeta z : ℝ) *
      (logTransform (cosineAxisTest n b) z).re else 0

/-- Under RH each nonreal contribution is a real cosine transform on the window. -/
theorem pairedCosineResidue_eq_integral (rh : RiemannHypothesis) (n : ℕ) (b : ℝ) {z : ℂ}
    (hz : riemannZeta z = 0) (hpos : 0 < z.im) :
    pairedCosineResidue n b z =
      2 * (analyticOrderNatAt riemannZeta z : ℝ) *
        (∫ y in log (squareCenter n) - windowRadius n..log (squareCenter n) + windowRadius n,
          cosineAxisTest n b y * cos (z.im * y)) := by
  have hre := rh z hz (by rintro ⟨k, rfl⟩; simp at hpos)
    (by rintro rfl; exact riemannZeta_one_ne_zero hz)
  simp [pairedCosineResidue, hz, hpos, cosineTransform_re, hre]

/-- The compact cosine formula at b = 1, with its spectral
side expressed as the sum of the real transforms at the positive ordinates. -/
theorem cosine_main_sub_paired_residues (rh : RiemannHypothesis) {n : ℕ} (hn : 2 ≤ n)
    (hs : Summable (logResidueNorm (cosineAxisTest n 1))) :
    M n - (∑' z, pairedCosineResidue n 1 z) =
      ∑ m ∈ Finset.Ioo (n ^ 2) ((n + 1) ^ 2), arithmeticWeight n m *
        ArithmeticFunction.vonMangoldt m * notch n m := by
  classical
  let W := logTransform (cosineAxisTest n 1)
  let R := realResidue W
  let A (z : ℂ) := if z ∈ Set.range trivialPoint then (W z).re else 0
  let U := pairedCosineResidue n 1
  let σ : ℂ ≃ ℂ := ⟨fun z ↦ 1 - z, fun z ↦ 1 - z,
    fun z ↦ sub_sub_cancel 1 z, fun z ↦ sub_sub_cancel 1 z⟩
  let T := ∫ v in (-windowRadius n)..windowRadius n,
    let u := log (squareCenter n) + v
    P n v * (exp (-(u / 2)) / (exp (2 * u) - 1))
  have hr : HasSum R (∑ m ∈ Finset.Ioo (n ^ 2) ((n + 1) ^ 2), arithmeticWeight n m *
      ArithmeticFunction.vonMangoldt m * notch n m) := hasSum_cosineResidue_one hn hs
  have hu : Summable U := by
    refine ((hr.summable.indicator {z : ℂ | 0 < z.im}).mul_left (-2 : ℝ)).congr ?_
    intro z
    by_cases him : 0 < z.im
    · have hne : z ≠ 1 := by rintro rfl; simp at him
      by_cases hz : riemannZeta z = 0
      · simp [R, realResidue, U, pairedCosineResidue, him, hne, hz]
        ring
      · simp [R, realResidue, U, pairedCosineResidue, him, hne, hz]
    · simp [U, pairedCosineResidue, him]
  have ha : HasSum A T := by
    apply (trivialPoint_injective.hasSum_iff (fun z hz ↦ ite_eq_right hz)).mp
    have he : A ∘ trivialPoint = fun k ↦ (W (trivialPoint k)).re := by
      ext k
      exact ite_eq_left ⟨k, rfl⟩
    rw [he]
    exact cosine_residue_trivial hn
  have hp := hasSum_ite_eq (1 : ℂ) (W 1).re
  have hui := hu.hasSum
  have hall := (hp.sub ha).sub ((hui.add ((σ.hasSum_iff).mpr hui)).mul_left (1 / 2 : ℝ))
  rw [show (1 / 2 : ℝ) * ((∑' z, U z) + ∑' z, U z) = ∑' z, U z by ring] at hall
  have hpoint (z : ℂ) :
      (if z = 1 then (W 1).re else 0) - A z - 1 / 2 * (U z + U (1 - z)) = R z := by
    by_cases htr : z ∈ Set.range trivialPoint
    · obtain ⟨k, rfl⟩ := htr
      have hzero : riemannZeta (trivialPoint k) = 0 := riemannZeta_neg_two_mul_nat_add_one k
      have hmult : analyticOrderNatAt riemannZeta (trivialPoint k) = 1 := trivial_multiplicity k
      have him : (trivialPoint k).im = 0 := by simp [trivialPoint]
      simp [R, realResidue, A, U, pairedCosineResidue, trivialPoint_ne_one, him, hzero, hmult]
    rw [show A z = 0 from ite_eq_right htr]
    by_cases hz : riemannZeta z = 0
    · have hne : z ≠ 1 := by rintro rfl; exact riemannZeta_one_ne_zero hz
      have hre := rh z hz (fun ⟨k, hk⟩ ↦ htr ⟨k, hk.symm⟩) hne
      have him : z.im ≠ 0 := fun he ↦ zeta_half_ne_zero (by
        rw [show (1 / 2 : ℂ) = z by apply Complex.ext <;> norm_num [hre, he]]
        exact hz)
      rcases lt_or_gt_of_ne him with hneg | hpos
      · obtain ⟨hz', ho⟩ := reflected_zero hz him
        have hw : (logTransform (cosineAxisTest n 1) (1 - z)).re =
            (logTransform (cosineAxisTest n 1) z).re := by
          have hre' : (1 - z).re = 1 / 2 := by simp [hre]; norm_num
          rw [cosineTransform_re, cosineTransform_re]
          simp [hre', hre, neg_mul]
        simp [R, W, realResidue, U, pairedCosineResidue, hne, hz, hz', hneg, hneg.not_gt,
          hw, ho]
        ring
      · simp [R, realResidue, U, pairedCosineResidue, hne, hz, hpos, hpos.not_gt]
        ring
    · have hu' : U (1 - z) = 0 := by
        unfold U pairedCosineResidue
        exact ite_eq_right (fun h ↦ hz (by simpa using (reflected_zero h.1 h.2.ne').1))
      rw [hu']
      by_cases h₁ : z = 1 <;> simp [R, realResidue, U, pairedCosineResidue, h₁, hz]
  have hsplit := (hall.congr_fun (fun z ↦ (hpoint z).symm)).unique hr
  have hpole : (W 1).re - T = M n := by
    rw [cosine_residue_pole]
    unfold T M
    rw [← intervalIntegral.integral_sub]
    · apply intervalIntegral.integral_congr
      intro v _
      ring
    · exact ((continuous_P n).mul (by fun_prop)).intervalIntegrable _ _
    · apply ContinuousOn.intervalIntegrable
      apply (continuous_P n).continuousOn.mul
      apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro v hv
      have hw := windowRadius_pos n
      rw [uIcc_of_le (by linarith : -windowRadius n ≤ windowRadius n)] at hv
      have hpos := cosineAxisTest_lower_edge_pos hn
      exact sub_ne_zero.mpr (ne_of_gt (one_lt_exp_iff.mpr (by linarith [hv.1])))
  rw [← hpole]
  exact hsplit

/-- The remaining identification with the cumulative-cosine integral is a
zero-side interchange statement. The prime side follows from Guinand–Weil. -/
theorem explicitFormula_of_paired_cosine_sum (rh : RiemannHypothesis) {n : ℕ} (hn : 2 ≤ n)
    (hs : Summable (logResidueNorm (cosineAxisTest n 1)))
    (hZ : HasSum (pairedCosineResidue n 1) (Z n)) : ExplicitFormula n := by
  unfold ExplicitFormula
  rw [← hZ.tsum_eq]
  exact cosine_main_sub_paired_residues rh hn hs

end LegendreConjecture.ExactCosineCriterion

/-- info: 'LegendreConjecture.ExactCosineCriterion.hasSum_cosineResidue' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.ExactCosineCriterion.hasSum_cosineResidue

/-- info: 'LegendreConjecture.ExactCosineCriterion.rank_cosineResidueSample' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.ExactCosineCriterion.rank_cosineResidueSample

/-- info: 'LegendreConjecture.ExactCosineCriterion.cosineResidueSample_one_pos_iff_exists_prime' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.ExactCosineCriterion.cosineResidueSample_one_pos_iff_exists_prime

/-- info: 'LegendreConjecture.ExactCosineCriterion.explicitFormula_of_paired_cosine_sum' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.ExactCosineCriterion.explicitFormula_of_paired_cosine_sum
