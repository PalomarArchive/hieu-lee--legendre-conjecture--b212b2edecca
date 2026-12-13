module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A bound for separated samples in terms of the energy of a function and its derivative. -/

public section

namespace LegendreConjecture.OneSidedZeros

open MeasureTheory (ae_of_all integral_biUnion_finset setIntegral_mono_set)
open Set intervalIntegral
open scoped Function

/-- The squared values at separated samples are controlled by the integrals of the squares of
the function and its derivative. -/
theorem separated_energy {ι : Type*} (S : Finset ι) (x : ι → ℝ) (F G : ℝ → ℝ)
    {a r : ℝ} (hr : 0 < r) (hf : ∀ t, HasDerivAt F (G t) t) (hg : Continuous G)
    (hloc : ∀ i ∈ S, a ≤ x i ∧ x i + r ≤ a + 4)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → r ≤ |x i - x j|) :
    r * (∑ i ∈ S, (F (x i)) ^ 2) ≤
      2 * (∫ t in a..a + 4, (F t) ^ 2) + r ^ 2 * (∫ t in a..a + 4, (G t) ^ 2) := by
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt
  let Q (t : ℝ) := F t ^ 2 + r ^ 2 * G t ^ 2
  let E (t : ℝ) := F t ^ 2 + Q t
  have hF2 : Continuous (fun t ↦ F t ^ 2) := hc.pow 2
  have hG2 : Continuous (fun t ↦ r ^ 2 * G t ^ 2) := continuous_const.mul (hg.pow 2)
  have hQ : Continuous Q := hF2.add hG2
  have hQ₀ (t : ℝ) : 0 ≤ Q t :=
    add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hE : Continuous E := hF2.add hQ
  have hlocal (b : ℝ) : r * F b ^ 2 ≤ ∫ t in b..b + r, E t := by
    have hbr : b ≤ b + r := le_add_of_nonneg_right hr.le
    have hD : Continuous (fun u ↦ 2 * r * F u * G u) :=
      (continuous_const.mul hc).mul hg
    have hpoint (t : ℝ) (ht : t ∈ Icc b (b + r)) :
        r * F b ^ 2 ≤ r * F t ^ 2 + ∫ u in b..b + r, Q u := by
      have hftc : (∫ u in b..t, 2 * r * F u * G u) = r * F t ^ 2 - r * F b ^ 2 := by
        apply integral_eq_sub_of_hasDerivAt (f := fun u ↦ r * F u ^ 2)
        · intro u _
          have hderiv : r * (G u * F u + F u * G u) = 2 * r * F u * G u := by ring
          simpa only [sq, hderiv] using ((hf u).fun_mul (hf u)).const_mul r
        · exact hD.intervalIntegrable _ _
      have hlower : (∫ u in b..t, -Q u) ≤ ∫ u in b..t, 2 * r * F u * G u := by
        apply integral_mono_on ht.1 (hQ.neg.intervalIntegrable _ _) (hD.intervalIntegrable _ _)
        intro u _
        dsimp [Q]
        nlinarith only [sq_nonneg (F u + r * G u)]
      rw [integral_neg, hftc] at hlower
      have hbound : (∫ u in b..t, Q u) ≤ ∫ u in b..b + r, Q u :=
        integral_mono_interval le_rfl ht.1 ht.2 (ae_of_all _ hQ₀) (hQ.intervalIntegrable _ _)
      linarith only [hlower, hbound]
    have hweighted : Continuous (fun t ↦ r * F t ^ 2) := continuous_const.mul hF2
    have haverage : (∫ _ in b..b + r, r * F b ^ 2) ≤
        ∫ t in b..b + r, r * F t ^ 2 + (∫ u in b..b + r, Q u) :=
      integral_mono_on hbr (continuous_const.intervalIntegrable _ _)
        ((hweighted.add continuous_const).intervalIntegrable _ _) hpoint
    apply (mul_le_mul_iff_right₀ hr).mp
    rw [integral_const, smul_eq_mul, add_sub_cancel_left] at haverage
    rw [integral_add (hweighted.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), integral_const_mul, integral_const, smul_eq_mul,
      add_sub_cancel_left] at haverage
    unfold E
    rw [integral_add (hF2.intervalIntegrable _ _) (hQ.intervalIntegrable _ _), mul_add]
    exact haverage
  let I (i : ι) := Ioc (x i) (x i + r)
  have hdisjoint : (↑S : Set ι).Pairwise (Disjoint on I) := by
    intro i hi j hj hne
    have hdist := hsep i hi j hj hne
    rcases le_total (x i) (x j) with hij | hji
    · rw [abs_of_nonpos (sub_nonpos.mpr hij), neg_sub] at hdist
      exact Ioc_disjoint_Ioc_of_le (add_le_of_le_sub_left hdist)
    · rw [abs_of_nonneg (sub_nonneg.mpr hji)] at hdist
      exact (Ioc_disjoint_Ioc_of_le (add_le_of_le_sub_left hdist)).symm
  have hsubset : (⋃ i ∈ S, I i) ⊆ Ioc a (a + 4) := by
    intro t ht
    obtain ⟨i, hi, hti⟩ := mem_iUnion₂.mp ht
    exact Ioc_subset_Ioc (hloc i hi).1 (hloc i hi).2 hti
  calc
    r * (∑ i ∈ S, F (x i) ^ 2) = ∑ i ∈ S, r * F (x i) ^ 2 := Finset.mul_sum ..
    _ ≤ ∑ i ∈ S, ∫ t in I i, E t := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← integral_of_le (le_add_of_nonneg_right hr.le)]
      exact hlocal (x i)
    _ = ∫ t in ⋃ i ∈ S, I i, E t :=
      (integral_biUnion_finset S (fun _ _ ↦ measurableSet_Ioc) hdisjoint
        (fun _ _ ↦ hE.integrableOn_Ioc)).symm
    _ ≤ ∫ t in Ioc a (a + 4), E t :=
      setIntegral_mono_set hE.integrableOn_Ioc
        (ae_of_all _ fun t ↦ add_nonneg (sq_nonneg _) (hQ₀ t)) hsubset.eventuallySubset
    _ = _ := by
      rw [← integral_of_le (le_add_of_nonneg_right zero_le_four)]
      unfold E Q
      rw [integral_add (hF2.intervalIntegrable _ _) (hQ.intervalIntegrable _ _),
        integral_add (hF2.intervalIntegrable _ _) (hG2.intervalIntegrable _ _),
        integral_const_mul, two_mul, add_assoc]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.separated_energy' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.separated_energy
