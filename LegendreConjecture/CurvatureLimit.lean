module

public import LegendreConjecture.CurvatureBound

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform large-height form of the cutoff bound from the Montgomery bend. -/

public section

noncomputable section

namespace LegendreConjecture.OneSidedZeros

open Finset Real Filter

private theorem curvature_mass_le {K T : ℝ} (hK : 0 < K) (hT : 20 ≤ T)
    (hunit : UnitMass (2 * π * T) (K * log (2 * π * T + 10))) :
    (∑ z ∈ positiveZeros (2 * π * T), zeroMass z) ≤ 18 * K * T * log T := by
  have htop : 0 ≤ 2 * π * T := by positivity
  have hpi : 2 * π * T ≤ 8 * T :=
    mul_le_mul_of_nonneg_right (by linarith [pi_lt_four]) (by linarith)
  have hlog : log (2 * π * T + 10) ≤ 2 * log T := by
    rw [← show log (T ^ 2) = 2 * log T by simp [log_pow]]
    apply log_le_log (by linarith)
    calc
      2 * π * T + 10 ≤ 20 * T := by linarith
      _ ≤ T ^ 2 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right hT (by linarith)
  have hlog_nonneg : 0 ≤ log (2 * π * T + 10) := log_nonneg (by linarith)
  calc
    _ ≤ (2 * π * T - 0 + 1) * (K * log (2 * π * T + 10)) :=
      hunit.band (mul_nonneg hK.le hlog_nonneg) _ Subset.rfl htop
        (fun z hz ↦ ⟨(mem_positiveZeros.mp hz).2.1.le, (mem_positiveZeros.mp hz).2.2⟩)
    _ ≤ (9 * T) * (K * (2 * log T)) := by
      gcongr
      linarith
    _ = 18 * K * T * log T := by ring

theorem eventually_cutoffAverage_le_bend {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, 0 < a → (log (height n)) ^ 4 ≤ a * height n →
      |cutoffAverage n| ≤
        Real.sqrt ((gridConstant + ε) * (squareBend n a / (4 * a * height n))) + ε := by
  obtain ⟨K, hK, hunit⟩ := unitMass_logarithmic
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hheight : Tendsto height atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
    simp [height]
  have hlog := tendsto_log_atTop.comp hheight
  filter_upwards [hheight.eventually_ge_atTop 20, hlog.eventually_ge_atTop 2,
    hlog.eventually_ge_atTop (3 / ε), hlog.eventually_ge_atTop (360 * K / ε)]
      with n hT hu hgrid herror a ha hb
  let T := height n
  let u := log T
  let L : ℕ := ⌈u ^ 2⌉₊
  change 20 ≤ T at hT
  change 2 ≤ u at hu
  change 3 / ε ≤ u at hgrid
  change 360 * K / ε ≤ u at herror
  change u ^ 4 ≤ a * T at hb
  have hTpos : 0 < T := by linarith
  have hupos : 0 < u := by linarith
  have hu_sq : u ≤ u ^ 2 := by nlinarith [sq_nonneg (u - 1)]
  have hceil : u ^ 2 ≤ (L : ℝ) := Nat.le_ceil _
  have hceil' : (L : ℝ) ≤ u ^ 2 + 1 := (Nat.ceil_lt_add_one (sq_nonneg u)).le
  have hL : 2 ≤ L := by
    exact_mod_cast (show (2 : ℝ) ≤ (L : ℝ) from hu.trans (hu_sq.trans hceil))
  have hmass : (∑ z ∈ positiveZeros (2 * π * T), zeroMass z) ≤ 18 * K * T * u :=
    curvature_mass_le hKpos hT (hunit _ (by positivity))
  have hcoef : ((L : ℝ) + 1) / (a * T) ≤ ε := by
    calc
      _ ≤ (3 * u ^ 2) / u ^ 4 := by
        gcongr
        linarith
      _ = 3 / u ^ 2 := by field_simp
      _ ≤ 3 / u := div_le_div_of_nonneg_left (by norm_num) hupos hu_sq
      _ ≤ ε := (div_le_iff₀ hupos).2 (by
        simpa only [mul_comm] using (div_le_iff₀ he).1 hgrid)
  have hkernel : 2 * (L : ℝ) / (a * T) + 16 / (L : ℝ) ≤ 20 / u ^ 2 := by
    calc
      _ ≤ (4 * u ^ 2) / u ^ 4 + 16 / u ^ 2 := by
        apply add_le_add
        · calc
            _ ≤ (4 * u ^ 2) / (a * T) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
            _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hb
        · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hceil
      _ = 20 / u ^ 2 := by
        field_simp
        ring
  have hrem : (2 * (L : ℝ) / (a * T) + 16 / (L : ℝ)) *
      (∑ z ∈ positiveZeros (2 * π * T), zeroMass z) / T ≤ ε := by
    calc
      _ ≤ (20 / u ^ 2) * (18 * K * T * u) / T := by
        apply div_le_div_of_nonneg_right _ hTpos.le
        refine mul_le_mul hkernel hmass (sum_nonneg (fun z _ ↦ zeroMass_nonneg z)) (by positivity)
      _ = 360 * K / u := by
        field_simp
        ring
      _ ≤ ε := (div_le_iff₀ hupos).2 (by
        simpa only [mul_comm] using (div_le_iff₀ he).1 herror)
  refine (cutoffAverage_le_bend n ha hL).trans (add_le_add ?_ hrem)
  apply sqrt_le_sqrt
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hcoef)
    (div_nonneg (squareBend_nonneg n ha) (by positivity))

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_cutoffAverage_le_bend' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_cutoffAverage_le_bend
