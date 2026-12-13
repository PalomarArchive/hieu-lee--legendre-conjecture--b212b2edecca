module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! A cubic moment bound for the error of a smoothed cutoff. -/

public section

namespace LegendreConjecture.OneSidedZeros

open MeasureTheory Set

/-- Integrate `φ` over the interval of radius `V` centered at `γ`. -/
@[expose] noncomputable def softIndicator (φ : ℝ → ℝ) (V γ : ℝ) : ℝ :=
  ∫ v in Set.Icc (γ - V) (γ + V), φ v

/-- The cubic moment bounds the error by the inverse cube of one plus the distance to the cutoff. -/
theorem abs_softIndicator_sub_le {φ : ℝ → ℝ} (hφ : Integrable φ)
    (hone : (∫ v, φ v) = 1) (hm : Integrable (fun v ↦ (1 + |v|) ^ 3 * |φ v|))
    {V γ : ℝ} (hV : 0 ≤ V) (hg : 0 ≤ γ) :
    |softIndicator φ V γ - (if γ ≤ V then 1 else 0)| ≤
      (∫ v, (1 + |v|) ^ 3 * |φ v|) / (1 + |γ - V|) ^ 3 := by
  let D := (1 + |γ - V|) ^ 3
  let f (v : ℝ) := (1 + |v|) ^ 3 * |φ v| / D
  have hw (v : ℝ) : 0 < 1 + |v| := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
  have hD : 0 < D := pow_pos (hw (γ - V)) _
  have hf : Integrable f := hm.div_const D
  have htail {s : Set ℝ} (hs : MeasurableSet s) (hdist : ∀ v ∈ s, |γ - V| ≤ |v|) :
      |∫ v in s, φ v| ≤ (∫ v, (1 + |v|) ^ 3 * |φ v|) / D := by
    calc
      |∫ v in s, φ v| ≤ ∫ v in s, |φ v| := abs_integral_le_integral_abs
      _ ≤ ∫ v in s, f v := by
        apply integral_mono_ae hφ.abs.integrableOn hf.integrableOn
        filter_upwards [ae_restrict_mem hs] with v hv
        exact (le_div_iff₀ hD).2 (by
          rw [mul_comm |φ v| D]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (hw (γ - V)).le (add_le_add le_rfl (hdist v hv)) _) (abs_nonneg _))
      _ ≤ ∫ v, f v := setIntegral_le_integral hf
        (Filter.Eventually.of_forall fun v ↦
          div_nonneg (mul_nonneg (pow_nonneg (hw v).le _) (abs_nonneg _)) hD.le)
      _ = _ := integral_div D _
  unfold softIndicator
  by_cases hin : γ ≤ V
  · have hcompl : (∫ v in (Icc (γ - V) (γ + V))ᶜ, φ v) =
        1 - ∫ v in Icc (γ - V) (γ + V), φ v := by
      rw [setIntegral_compl measurableSet_Icc hφ, hone]
    rw [ite_eq_left hin, abs_sub_comm, ← hcompl]
    refine htail measurableSet_Icc.compl ?_
    intro v hv
    rw [abs_of_nonpos (sub_nonpos.mpr hin)]
    by_cases hl : γ - V ≤ v
    · have hu : γ + V < v := lt_of_not_ge (fun hu ↦ hv ⟨hl, hu⟩)
      rw [abs_of_nonneg ((add_nonneg hg hV).trans hu.le), neg_sub]
      exact (sub_le_self V hg).trans ((le_add_of_nonneg_left hg).trans hu.le)
    · exact (neg_le_neg (le_of_not_ge hl)).trans (neg_le_abs v)
  · rw [ite_eq_right hin, sub_zero]
    refine htail measurableSet_Icc ?_
    intro v hv
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hin))]
    exact hv.1.trans (le_abs_self v)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.abs_softIndicator_sub_le' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.abs_softIndicator_sub_le
