module

public import LegendreConjecture.SinePeriod
public import LegendreConjecture.SineStrips
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The sine probe attains the minimum positive leakage among normalized periodizable tests. -/

public section

noncomputable section

namespace LegendreConjecture.OneSidedZeros

open MeasureTheory Real Set

variable {β : ℝ}

theorem probeKernel_integrable (hβ : 0 < β) (hu : β < π) : Integrable (probeKernel β) := by
  have hc := continuous_probeKernel β
  have hr : IntegrableOn (probeKernel β) (Ioi 2) := by
    have hmajor : IntegrableOn (fun x : ℝ ↦ 2 * x ^ (-2 : ℝ)) (Ioi 2) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_two).const_mul 2
    refine hmajor.mono' hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 ≤ x := zero_le_two.trans (le_of_lt hx)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hx', rpow_neg hx', rpow_ofNat, div_eq_mul_inv] using
      (probeKernel_tail hβ hu (show 2 ≤ |x| by simpa [abs_of_nonneg hx'] using le_of_lt hx))
  have he (x : ℝ) : probeKernel β (-x) = probeKernel β x := by
    simp only [probeKernel, mul_neg, cos_neg]
  have hl : IntegrableOn (probeKernel β) (Iio (-2)) := by
    have ht := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).2 hr
    have hs : (fun x : ℝ ↦ -x) ⁻¹' Ioi 2 = Iio (-2) := by
      ext x
      change (2 : ℝ) < -x ↔ x < -2
      constructor <;> intro hx <;> linarith
    change IntegrableOn (fun x ↦ probeKernel β (-x)) ((fun x : ℝ ↦ -x) ⁻¹' Ioi 2) at ht
    simpa only [hs, he] using ht
  have hm : IntegrableOn (probeKernel β) (Icc (-2) 2) :=
    hc.continuousOn.integrableOn_compact isCompact_Icc
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (2 : ℝ)),
    ← Iio_union_Icc_eq_Iic (by norm_num : (-2 : ℝ) ≤ 2)]
  exact (hl.union hm).union hr

private theorem period_fraction (hβ : 0 < β) :
    (probePeriod β - 2) / probePeriod β = 1 - β / π := by
  unfold probePeriod
  field_simp [hβ.ne', pi_ne_zero]

theorem probeKernel_integral (hβ : 0 < β) (hu : β < π) :
    (∫ x, probeKernel β x) = sin β := by
  have hP : 0 < probePeriod β := by linarith [two_lt_probePeriod hβ hu]
  rw [integral_eq_period_mul hP (probeKernel_integrable hβ hu)
    (ae_of_all _ (probeKernel_period hβ hu)), mul_div_cancel₀ _ hP.ne']

theorem probeKernel_leakage (hβ : 0 < β) (hu : β < π) :
    (∫ x : ℝ in {x : ℝ | 1 < |x|}, max (probeKernel β x) 0) = (1 - β / π) * sin β := by
  have hP := two_lt_probePeriod hβ hu
  have hstrip : ∀ x ∈ exteriorStrips (probePeriod β), 0 ≤ probeKernel β x := by
    intro x hx
    obtain ⟨k, hl, hr⟩ := mem_iUnion.mp hx
    have hx' : x - k * probePeriod β ∈ Icc 1 (probePeriod β - 1) :=
      ⟨by linarith, by linarith⟩
    simpa only [sub_add_cancel] using probeKernel_strip hβ hu hx' k
  have hsupport {x : ℝ} (hx : 1 < |x|) (hf : 0 < probeKernel β x) :
      x ∈ exteriorStrips (probePeriod β) := by
    obtain ⟨k, hl, hr⟩ := probeKernel_cover hβ hu hx hf
    exact mem_iUnion.mpr ⟨k, ⟨by linarith, by linarith⟩⟩
  have heq :
      (∫ x : ℝ in {x : ℝ | 1 < |x|}, max (probeKernel β x) 0) =
        ∫ x in exteriorStrips (probePeriod β), probeKernel β x := by
    have hmeas : MeasurableSet {x : ℝ | 1 < |x|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    rw [← integral_indicator hmeas, ← integral_indicator (measurableSet_exteriorStrips _)]
    apply integral_congr_ae
    filter_upwards [Filter.eventuallyEqSet_iff.mp exterior_ae_eq] with x hx
    by_cases hs : x ∈ exteriorStrips (probePeriod β)
    · have hext : 1 < |x| := hx.mp (exteriorStrips_subset (by linarith) hs)
      simp [hs, show x ∈ {x : ℝ | 1 < |x|} from hext, max_eq_left (hstrip x hs)]
    · by_cases h : x ∈ {x : ℝ | 1 < |x|}
      · have hn : probeKernel β x ≤ 0 := le_of_not_gt fun hp ↦ hs (hsupport h hp)
        simp [h, hs, max_eq_right hn]
      · simp [h, hs]
  rw [heq, integral_exteriorStrips_eq hP (probeKernel_integrable hβ hu)
    (ae_of_all _ (probeKernel_period hβ hu)), ← mul_div_assoc, mul_div_right_comm,
    period_fraction hβ]

/-- A normalized periodization gives the probe's leakage coefficient as a lower bound. -/
theorem probe_leakage_ge_of_periodization (hβ : 0 < β) (hu : β < π) {f : ℝ → ℝ}
    (hf : Integrable f)
    (h : ∀ᵐ x ∂volume.restrict (Icc 1 (probePeriod β - 1)),
      HasSum (fun k : ℤ ↦ f (x + k * probePeriod β)) ((∫ y, f y) / probePeriod β)) :
    (1 - β / π) * (∫ x, f x) ≤ ∫ x in {x : ℝ | 1 < |x|}, max (f x) 0 := by
  rw [← period_fraction hβ, ← mul_div_right_comm, mul_div_assoc]
  exact exterior_leakage_ge (two_lt_probePeriod hβ hu) hf h

/-- A constant periodization on a whole cell determines the normalized leakage bound. -/
theorem probe_leakage_ge_of_constant_periodization (hβ : 0 < β) (hu : β < π) {f : ℝ → ℝ}
    (hf : Integrable f) {c : ℝ} (h : ∀ᵐ x ∂volume.restrict (Ioc 0 (probePeriod β)),
      HasSum (fun k : ℤ ↦ f (x + k * probePeriod β)) c) :
    (1 - β / π) * (∫ x, f x) ≤ ∫ x in {x : ℝ | 1 < |x|}, max (f x) 0 := by
  have hP : 0 < probePeriod β := by linarith [two_lt_probePeriod hβ hu]
  have hc : (∫ x, f x) / probePeriod β = c := by
    rw [integral_eq_period_mul hP hf h, mul_div_cancel_left₀ _ hP.ne']
  have hsub : Icc 1 (probePeriod β - 1) ⊆ Ioc 0 (probePeriod β) := fun _ hx ↦
    ⟨zero_lt_one.trans_le hx.1, hx.2.trans (sub_le_self _ zero_le_one)⟩
  apply probe_leakage_ge_of_periodization hβ hu hf
  rw [hc]
  exact h.filter_mono (ae_mono (Measure.restrict_mono_set volume hsub))

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.probeKernel_integrable' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.probeKernel_integrable

/-- info: 'LegendreConjecture.OneSidedZeros.probeKernel_integral' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.probeKernel_integral

/-- info: 'LegendreConjecture.OneSidedZeros.probeKernel_leakage' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.probeKernel_leakage

/-- info: 'LegendreConjecture.OneSidedZeros.probe_leakage_ge_of_periodization' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.probe_leakage_ge_of_periodization

/-- info: 'LegendreConjecture.OneSidedZeros.probe_leakage_ge_of_constant_periodization'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.probe_leakage_ge_of_constant_periodization
