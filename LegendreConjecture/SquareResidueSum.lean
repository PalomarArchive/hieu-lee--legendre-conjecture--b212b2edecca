module

public import LegendreConjecture.ZetaCircles
public import LegendreConjecture.SquareTransformValues
import LegendreConjecture.TrivialMultiplicity
import LegendreConjecture.ReflectedZeros
import LegendreConjecture.ZetaHalfValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sum the real residues using the critical line and the reflection s ↦ 1 - s. -/

public section

namespace LegendreConjecture.OneSidedZeros

private def trivialPoint (k : ℕ) : ℂ := -2 * ((k : ℂ) + 1)

private theorem trivialPoint_injective : Function.Injective trivialPoint := by
  intro k j h
  unfold trivialPoint at h
  exact_mod_cast add_right_cancel (mul_left_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0) h)

private theorem critical_re (rh : RiemannHypothesis) {z : ℂ} (hz : riemannZeta z = 0)
    (hn : z ∉ Set.range trivialPoint) : z.re = 1 / 2 ∧ z.im ≠ 0 := by
  have hr := rh z hz (fun ⟨k,hk⟩ ↦ hn ⟨k,hk.symm⟩)
    (by rintro rfl; exact riemannZeta_one_ne_zero hz)
  refine ⟨hr, fun hi ↦ zeta_half_ne_zero ?_⟩
  rwa [show (1 / 2 : ℂ) = z by apply Complex.ext <;> norm_num [hr, hi]]

private theorem paired_re (rh : RiemannHypothesis) {η : ℝ → ℝ} (hη : SmoothBump η)
    (n : ℕ) (t : ℝ) {z : ℂ} (hz : riemannZeta z = 0) (hi : 0 < z.im) :
    pairedZero η n t z =
      2 * zeroMass z * (logTransform (squareTest η n t) z).re := by
  have hn : z ∉ Set.range trivialPoint := by
    rintro ⟨k,rfl⟩
    simp [trivialPoint] at hi
  rw [transform_critical hη n t (critical_re rh hz hn).1]
  simp [pairedZero, hz, hi]

/-- The residue series includes the pole, every negative even integer, and both
signs of every nonreal zero with its analytic multiplicity. -/
theorem square_residue_sum (rh : RiemannHypothesis) {η : ℝ → ℝ} (hη : SmoothBump η)
    {n : ℕ} (hn : 4 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (realResidue (logTransform (squareTest η n t)))
      (poleContribution (poleProfile η) n t - trivialContribution η n t -
        ∑' z : ℂ, pairedZero η n t z) := by
  classical
  let W := logTransform (squareTest η n t)
  let A (z : ℂ) := if z ∈ Set.range trivialPoint then (W z).re else 0
  let U := pairedZero η n t
  let σ : ℂ ≃ ℂ := ⟨fun z ↦ 1 - z, fun z ↦ 1 - z,
    fun z ↦ sub_sub_cancel 1 z, fun z ↦ sub_sub_cancel 1 z⟩
  have ha : HasSum A (trivialContribution η n t) := by
    apply (trivialPoint_injective.hasSum_iff (fun z hz ↦ ite_eq_right hz)).mp
    have he : A ∘ trivialPoint = fun k ↦ (W (trivialPoint k)).re := by
      ext k
      exact ite_eq_left ⟨k,rfl⟩
    rw [he]
    exact transform_trivial hη hn t
  have hu : HasSum U (∑' z, U z) := (pairedZero_sum hη n ht).1.hasSum
  have hp := hasSum_ite_eq (1 : ℂ) (W 1).re
  have hsum := (hp.sub ha).sub ((hu.add ((σ.hasSum_iff).mpr hu)).mul_left (1 / 2 : ℝ))
  rw [show (1 / 2 : ℝ) * ((∑' z, U z) + ∑' z, U z) = ∑' z, U z by ring] at hsum
  rw [← transform_pole hη n t]
  refine hsum.congr_fun fun z ↦ ?_
  symm
  change (if z = 1 then (W 1).re else 0) - A z - 1 / 2 * (U z + U (1 - z)) =
    realResidue W z
  by_cases htr : z ∈ Set.range trivialPoint
  · obtain ⟨k,rfl⟩ := htr
    have hne : trivialPoint k ≠ 1 := by
      intro he
      have h := congrArg Complex.re he
      simp [trivialPoint] at h
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hzero : riemannZeta (trivialPoint k) = 0 := riemannZeta_neg_two_mul_nat_add_one k
    have hmult : analyticOrderNatAt riemannZeta (trivialPoint k) = 1 := trivial_multiplicity k
    have him : (trivialPoint k).im = 0 := by simp [trivialPoint]
    simp [realResidue, A, U, pairedZero, hne, him, hzero, hmult]
  rw [show A z = 0 from ite_eq_right htr]
  by_cases hz : riemannZeta z = 0
  · have hne : z ≠ 1 := by rintro rfl; exact riemannZeta_one_ne_zero hz
    obtain ⟨hr,hi⟩ := critical_re rh hz htr
    rw [ite_eq_right hne, realResidue, ite_eq_right hne, ite_eq_left hz]
    rcases lt_or_gt_of_ne hi with hneg | hpos
    · obtain ⟨hz',ho⟩ := reflected_zero hz hi
      have him : 0 < (1 - z).im := by simpa
      have he : (W (1-z)).re = (W z).re := by
        have hr' : (1 - z).re = 1 / 2 := by simp [hr]; norm_num
        unfold W
        rw [transform_critical hη n t hr', transform_critical hη n t hr]
        simp [neg_mul]
      have he' : U (1-z) = 2 * zeroMass (1-z) * (W (1-z)).re :=
        paired_re rh hη n t hz' him
      rw [he', he, show U z = 0 by simp [U, pairedZero, hneg.not_gt]]
      unfold zeroMass
      rw [ho]
      ring
    · have he : U z = 2 * zeroMass z * (W z).re := paired_re rh hη n t hz hpos
      rw [he, show U (1-z) = 0 by simp [U, pairedZero, hpos.not_gt]]
      unfold zeroMass
      ring
  · have hu' : U (1-z) = 0 := by
      unfold U pairedZero
      apply ite_eq_right
      intro h
      exact hz (by simpa using (reflected_zero h.1 h.2.ne').1)
    rw [hu', show U z = 0 by simp [U, pairedZero, hz]]
    by_cases h1 : z = 1 <;> simp [realResidue, h1, hz]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.square_residue_sum' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.square_residue_sum
