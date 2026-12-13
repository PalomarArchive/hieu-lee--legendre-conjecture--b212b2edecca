module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! A lower bound for the integral of a square from separated intervals of large values. -/

public section

namespace LegendreConjecture.OneSidedZeros

open MeasureTheory Set
open scoped Function

/-- Each separated interval of length `r` where `|F| ≥ h` contributes at least `r * h ^ 2`
to the integral of `F ^ 2` over the containing interval. -/
theorem peak_packing {ι : Type*} (S : Finset ι) (x : ι → ℝ) (F : ℝ → ℝ)
    {a r h : ℝ} (hr : 0 < r) (hh : 0 < h) (hc : Continuous F)
    (hloc : ∀ i ∈ S, a ≤ x i ∧ x i + r ≤ a + 4)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → r ≤ |x i - x j|)
    (hlarge : ∀ i ∈ S, ∀ t ∈ Ioc (x i) (x i + r), h ≤ |F t|) :
    (S.card : ℝ) * r * h ^ 2 ≤ ∫ t in a..a + 4, F t ^ 2 := by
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
  have hsq := hc.pow 2
  have hterm (i : ι) (hi : i ∈ S) : r * h ^ 2 ≤ ∫ t in I i, F t ^ 2 := by
    calc
      r * h ^ 2 = ∫ _ in I i, h ^ 2 := by
        simp only [I, setIntegral_const, measureReal_def, Real.volume_Ioc, add_sub_cancel_left,
          ENNReal.toReal_ofReal hr.le, smul_eq_mul]
      _ ≤ ∫ t in I i, F t ^ 2 := by
        refine setIntegral_mono_on continuous_const.integrableOn_Ioc hsq.integrableOn_Ioc
          measurableSet_Ioc ?_
        intro t ht
        exact sq_le_sq.mpr (by simpa only [abs_of_pos hh] using hlarge i hi t ht)
  rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right zero_le_four)]
  calc
    (S.card : ℝ) * r * h ^ 2 = ∑ _i ∈ S, r * h ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ ∑ i ∈ S, ∫ t in I i, F t ^ 2 := Finset.sum_le_sum hterm
    _ = ∫ t in ⋃ i ∈ S, I i, F t ^ 2 :=
      (integral_biUnion_finset S (fun _ _ ↦ measurableSet_Ioc) hdisjoint
        (fun _ _ ↦ hsq.integrableOn_Ioc)).symm
    _ ≤ ∫ t in Ioc a (a + 4), F t ^ 2 :=
      setIntegral_mono_set hsq.integrableOn_Ioc (ae_of_all _ fun t ↦ sq_nonneg (F t))
        hsubset.eventuallySubset

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.peak_packing' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.peak_packing
