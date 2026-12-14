module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrating a real periodization over the strips outside the central gap. -/

@[expose] public section

noncomputable section

namespace LegendreConjecture.OneSidedZeros

open Function MeasureTheory Set

/-- The translates by integer multiples of `P` of the closed interval `[1, P - 1]`. -/
def exteriorStrips (P : ℝ) : Set ℝ := ⋃ k : ℤ, Icc (1 + k * P) (P - 1 + k * P)

theorem measurableSet_exteriorStrips (P : ℝ) : MeasurableSet (exteriorStrips P) :=
  MeasurableSet.iUnion fun _ ↦ measurableSet_Icc

theorem exteriorStrips_subset {P : ℝ} (hP : 0 < P) :
    exteriorStrips P ⊆ {x : ℝ | 1 ≤ |x|} := by
  intro x hx
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx
  obtain ⟨hl, hr⟩ := hk
  change 1 ≤ |x|
  by_cases hn : 0 ≤ k
  · have hn' : 0 ≤ (k : ℝ) := by exact_mod_cast hn
    exact (le_add_of_nonneg_right (mul_nonneg hn' hP.le)).trans (hl.trans (le_abs_self x))
  · have hn' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have hm := mul_le_mul_of_nonneg_right hn' hP.le
    exact (show 1 ≤ -x by linarith).trans (neg_le_abs x)

theorem exterior_ae_eq : {x : ℝ | 1 ≤ |x|} =ᵐ[volume] {x : ℝ | 1 < |x|} := by
  apply Filter.eventuallyEqSet_iff.mpr
  filter_upwards [(volume : Measure ℝ).ae_ne 1, (volume : Measure ℝ).ae_ne (-1)] with x h₁ h₂
  have hx : |x| ≠ 1 := fun h ↦ (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h |>.elim h₁ h₂
  change 1 ≤ |x| ↔ 1 < |x|
  exact ⟨fun h ↦ lt_of_le_of_ne h hx.symm, le_of_lt⟩

private theorem mul_period_gap {P : ℝ} (hP : 0 ≤ P) {i j : ℤ} (hij : i < j) :
    P + i * P ≤ j * P := by
  have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j by omega)
  linarith [mul_le_mul_of_nonneg_right h hP]

private theorem integral_iUnion_translates {f : ℝ → ℝ} (hf : Integrable f) (s : Set ℝ)
    (hs : MeasurableSet s) (P : ℝ)
    (hd : Pairwise (Disjoint on fun k : ℤ ↦ (· + k * P) '' s)) :
    (∫ x in ⋃ k : ℤ, (· + k * P) '' s, f x) = ∫ x in s, ∑' k : ℤ, f (x + k * P) := by
  let e (k : ℤ) := MeasurableEquiv.addRight (k * P)
  have hp (k : ℤ) : MeasurePreserving (e k) volume volume :=
    measurePreserving_add_right volume (k * P)
  have hm (k : ℤ) : MeasurableSet (e k '' s) := (e k).measurableEmbedding.measurableSet_image' hs
  have ht (g : ℝ → ℝ) (k : ℤ) :
      (∫ x in e k '' s, g x) = ∫ x in s, g (x + k * P) :=
    (hp k).setIntegral_image_emb (e k).measurableEmbedding g s
  have hi (k : ℤ) : IntegrableOn (fun x ↦ f (x + k * P)) s :=
    ((hp k).integrable_comp_of_integrable hf).integrableOn
  have hsum : Summable (fun k : ℤ ↦ ∫ x in s, ‖f (x + k * P)‖) := by
    simp_rw [← ht (fun x ↦ ‖f x‖)]
    exact (hasSum_integral_iUnion hm hd hf.norm.integrableOn).summable
  change (∫ x in ⋃ k : ℤ, e k '' s, f x) = _
  rw [integral_iUnion hm hd hf.integrableOn]
  simp_rw [ht f]
  exact integral_tsum_of_summable_integral_norm hi hsum

/-- Integrating over all strips is equivalent to integrating the periodization over one strip. -/
theorem integral_exteriorStrips {P : ℝ} (hP : 0 < P) {f : ℝ → ℝ} (hf : Integrable f) :
    (∫ x in exteriorStrips P, f x) = ∫ x in Icc 1 (P - 1), ∑' k : ℤ, f (x + k * P) := by
  have ht (k : ℤ) : (· + k * P) '' Icc 1 (P - 1) =
      Icc (1 + k * P) (P - 1 + k * P) := image_add_const_Icc _ _ _
  have hdisj {i j : ℤ} (hij : i < j) :
      Disjoint ((· + i * P) '' Icc 1 (P - 1)) ((· + j * P) '' Icc 1 (P - 1)) := by
    rw [ht, ht, disjoint_left]
    intro x hi hj
    have hgap := mul_period_gap hP.le hij
    linarith [hi.2, hj.1]
  have hd : Pairwise (Disjoint on fun k : ℤ ↦ (· + k * P) '' Icc 1 (P - 1)) := by
    intro i j hij
    exact (lt_or_gt_of_ne hij).elim hdisj (fun hji ↦ (hdisj hji).symm)
  simp_rw [exteriorStrips, ← ht]
  exact integral_iUnion_translates hf _ measurableSet_Icc P hd

/-- A constant periodization on the reference strip determines the integral on all strips. -/
theorem integral_exteriorStrips_eq {P c : ℝ} (hP : 2 < P) {f : ℝ → ℝ} (hf : Integrable f)
    (h : ∀ᵐ x ∂volume.restrict (Icc 1 (P - 1)), HasSum (fun k : ℤ ↦ f (x + k * P)) c) :
    (∫ x in exteriorStrips P, f x) = (P - 2) * c := by
  rw [integral_exteriorStrips (by linarith : 0 < P) hf,
    integral_congr_ae (h.mono fun _ hx ↦ hx.tsum_eq), integral_const, Measure.real,
    Measure.restrict_apply_univ, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ P - 1 - 1), smul_eq_mul]
  ring

/-- The strip integral gives a lower bound for the exterior integral of the positive part. -/
theorem exterior_leakage_ge {P c : ℝ} (hP : 2 < P) {f : ℝ → ℝ} (hf : Integrable f)
    (h : ∀ᵐ x ∂volume.restrict (Icc 1 (P - 1)), HasSum (fun k : ℤ ↦ f (x + k * P)) c) :
    (P - 2) * c ≤ ∫ x in {x : ℝ | 1 < |x|}, max (f x) 0 := by
  rw [← integral_exteriorStrips_eq hP hf h, ← setIntegral_congr_set exterior_ae_eq]
  exact (integral_mono hf.integrableOn hf.pos_part.integrableOn fun _ ↦ le_max_left _ _).trans
    (setIntegral_mono_set hf.pos_part.integrableOn (ae_of_all _ fun _ ↦ le_max_right _ _)
      (ae_of_all _ (exteriorStrips_subset (by linarith))))

/-- A constant periodization over an entire period has value `P⁻¹` times the total mass. -/
theorem integral_eq_period_mul {P c : ℝ} (hP : 0 < P) {f : ℝ → ℝ} (hf : Integrable f)
    (h : ∀ᵐ x ∂volume.restrict (Ioc 0 P), HasSum (fun k : ℤ ↦ f (x + k * P)) c) :
    (∫ x, f x) = P * c := by
  have ht (k : ℤ) : (· + k * P) '' Ioc 0 P = Ioc (k * P) ((k + 1 : ℤ) * P) := by
    rw [image_add_const_Ioc, zero_add, Int.cast_add, Int.cast_one]
    ring_nf
  have hdisj {i j : ℤ} (hij : i < j) :
      Disjoint ((· + i * P) '' Ioc 0 P) ((· + j * P) '' Ioc 0 P) := by
    rw [ht, ht, disjoint_left]
    intro x hi hj
    have hgap := mul_period_gap hP.le hij
    have hr : x ≤ (i : ℝ) * P + P := by simpa [add_mul] using hi.2
    linarith [hj.1]
  have hd : Pairwise (Disjoint on fun k : ℤ ↦ (· + k * P) '' Ioc 0 P) := by
    intro i j hij
    exact (lt_or_gt_of_ne hij).elim hdisj (fun hji ↦ (hdisj hji).symm)
  have hUnion : (⋃ k : ℤ, (· + k * P) '' Ioc 0 P) = univ := by
    simp_rw [ht, ← zsmul_eq_mul]
    exact iUnion_Ioc_zsmul hP
  rw [← setIntegral_univ, ← hUnion, integral_iUnion_translates hf _ measurableSet_Ioc P hd,
    integral_congr_ae (h.mono fun _ hx ↦ hx.tsum_eq), integral_const, Measure.real,
    Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, ENNReal.toReal_ofReal hP.le, smul_eq_mul]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.integral_exteriorStrips' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.integral_exteriorStrips

/-- info: 'LegendreConjecture.OneSidedZeros.exterior_leakage_ge' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.exterior_leakage_ge
