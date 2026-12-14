module

public import LegendreConjecture.CosinePrimitive
public import LegendreConjecture.CosinePairValue
import LegendreConjecture.ZeroBands
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-! Recovering the cumulative cosine integral by integrating the individual zero contributions. -/

@[expose] public section

noncomputable section

namespace LegendreConjecture.ExactCosineCriterion

open MeasureTheory OneSidedZeros Real Set

/-- Under RH, absolute summability of the spectral weights permits integrating
the cumulative cosine signal term by term. -/
theorem hasSum_pairedCosineResidue (rh : RiemannHypothesis) {n : ℕ} (_hn : 2 ≤ n)
    (hs : Summable (logResidueNorm (cosineAxisTest n 1))) :
    HasSum (pairedCosineResidue n 1) (Z n) := by
  classical
  let S : Set ℂ := {z | riemannZeta z = 0 ∧ 0 < z.im}
  have hS : S = ⋃ j : ℕ, (↑(positiveZeros j) : Set ℂ) := by
    ext z
    simp only [S, mem_ofPred_eq, mem_iUnion, Finset.mem_coe, mem_positiveZeros]
    constructor
    · rintro ⟨hz, hi⟩
      obtain ⟨j, hj⟩ := exists_nat_ge z.im
      exact ⟨j, hz, hi, hj⟩
    · rintro ⟨_, hz, hi, _⟩
      exact ⟨hz, hi⟩
  have hSc : S.Countable := by
    rw [hS]
    exact countable_iUnion fun j ↦ (positiveZeros j).countable_toSet
  have : Countable S := hSc.to_subtype
  let w := windowRadius n
  let k (V : ℝ) := K n (w * V - 1) - K n (w * V + 1)
  let a (z : ℂ) := 2 * w ^ 2 * (zeroMass z * cos (z.im * log (squareCenter n)))
  let g (z : S) := (Ici z.val.im).indicator k
  let f (z : S) (V : ℝ) := a z * g z V
  have htail (z : S) := K_tail_integral n z.property.2
  have hint (z : S) : IntegrableOn (f z) (Ioi 0) := by
    have hk : IntegrableOn k (Ici z.val.im) :=
      Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (htail z).1
    exact (((integrable_indicator_iff measurableSet_Ici).mpr hk).const_mul (a z)).integrableOn
  have hvalue (z : S) :
      (∫ V in Ioi 0, f z V) = pairedCosineResidue n 1 z := by
    have hsub : Ici z.val.im ⊆ Ioi (0 : ℝ) := fun _ h ↦ z.property.2.trans_le h
    simp only [f, g, k, w]
    rw [integral_const_mul, setIntegral_indicator measurableSet_Ici,
      inter_eq_right.mpr hsub, integral_Ici_eq_integral_Ioi, (htail z).2,
      pairedCosineResidue_eq_profile rh n z.property.1 z.property.2]
    dsimp only [a, zeroMass, w]
    field_simp [ne_of_gt (windowRadius_pos n)]
    ring
  have hg (z : S) (V : ℝ) : 0 ≤ g z V :=
    indicator_nonneg (fun _ h ↦ K_sub_nonneg n (z.property.2.le.trans h)) _
  have hnorm (z : S) :
      (∫ V in Ioi 0, ‖f z V‖) = ‖pairedCosineResidue n 1 z‖ := by
    rw [← hvalue z, show (fun V ↦ ‖f z V‖) = (fun V ↦ ‖a z‖ * g z V) by
      funext V
      simp only [f, norm_mul, Real.norm_of_nonneg (hg z V)]]
    simp only [f, integral_const_mul, norm_mul,
      Real.norm_of_nonneg (integral_nonneg (hg z))]
  have habs : Summable (fun z : S ↦ ∫ V in Ioi 0, ‖f z V‖) := by
    simp_rw [hnorm]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_ ((hs.subtype _).mul_left 2)
    intro z
    change ‖pairedCosineResidue n 1 z‖ ≤ 2 * logResidueNorm (cosineAxisTest n 1) z
    have hz : riemannZeta z.val = 0 ∧ 0 < z.val.im := z.property
    have hne : z.val ≠ 1 := by
      intro h
      have hi := z.property.2
      rw [h, Complex.one_im] at hi
      exact lt_irrefl _ hi
    simp only [pairedCosineResidue, ite_eq_left hz, logResidueNorm, ite_eq_right hne,
      ite_eq_left hz.1, norm_mul, Real.norm_ofNat, Real.norm_natCast]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (zeroMass_nonneg z))
      (by norm_num : (0 : ℝ) ≤ 2)
  have hpoint (V : ℝ) : (∑' z : S, f z V) = 2 * w ^ 2 * C n V * k V := by
    have hfin : HasSum ((↑(positiveZeros V) : Set ℂ).indicator (fun z ↦ a z * k V))
        (∑ z ∈ positiveZeros V, a z * k V) :=
      hasSum_subtype_iff_indicator.mp ((positiveZeros V).hasSum (fun z ↦ a z * k V))
    have hind : HasSum (S.indicator (fun z ↦ a z * (Ici z.im).indicator k V))
        (∑ z ∈ positiveZeros V, a z * k V) := by
      refine hfin.congr_fun fun z ↦ ?_
      by_cases hz : z ∈ S
      · have hmem : z ∈ positiveZeros V ↔ z.im ≤ V :=
          ⟨fun h ↦ (mem_positiveZeros.mp h).2.2,
            fun h ↦ mem_positiveZeros.mpr ⟨hz.1, hz.2, h⟩⟩
        simp [indicator_apply, hz, hmem]
      · have hmem : z ∉ positiveZeros V := fun h ↦
          let ⟨hζ, hi, _⟩ := mem_positiveZeros.mp h
          hz ⟨hζ, hi⟩
        simp [indicator_apply, hz, hmem]
    have hcut : HasSum (fun z : S ↦ f z V) (∑ z ∈ positiveZeros V, a z * k V) :=
      hasSum_subtype_iff_indicator.mpr hind
    rw [hcut.tsum_eq]
    simp only [C, positiveZeros, a, zeroMass, Finset.mul_sum, Finset.sum_mul]
  have hsum : HasSum (fun z : S ↦ pairedCosineResidue n 1 z) (Z n) := by
    have h := hasSum_integral_of_summable_integral_norm hint habs
    simpa only [hvalue, hpoint, Z] using h
  have hind := (hasSum_subtype_iff_indicator (f := pairedCosineResidue n 1)).mp hsum
  refine hind.congr_fun fun z ↦ ?_
  by_cases hz : z ∈ S
  · exact (indicator_of_mem hz _).symm
  · have hz' : ¬ (riemannZeta z = 0 ∧ 0 < z.im) := hz
    rw [indicator_of_notMem hz, pairedCosineResidue, ite_eq_right hz']

end LegendreConjecture.ExactCosineCriterion

/-- info: 'LegendreConjecture.ExactCosineCriterion.hasSum_pairedCosineResidue' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.ExactCosineCriterion.hasSum_pairedCosineResidue
