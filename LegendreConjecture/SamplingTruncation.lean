module

public import LegendreConjecture.ZeroBands
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summing a rescaled, polynomially decaying error over actual zeta zeros. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Finset Real

theorem sampling_zero_mass_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ), 1 ≤ M → ∀ S : Finset ℂ,
      (∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.im) →
      (∑ z ∈ S, zeroMass z / (1 + z.im / M)^3) ≤ C * M * log (M + 10) := by
  classical
  obtain ⟨K, hK, hcount⟩ := unitMass_logarithmic
  let b (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)^2
  have hb : Summable b := by
    have h := (Real.summable_one_div_nat_pow (p := 2)).2 (by decide)
    simpa only [Nat.cast_add, Nat.cast_one, b] using (summable_nat_add_iff 1).2 h
  let B := ∑' j, b j
  have hB : 0 < B := by
    calc
      0 < b 0 := by dsimp [b]; positivity
      _ ≤ B := hb.le_tsum 0 (fun j _ ↦ by dsimp [b]; positivity)
  refine ⟨2 * K * B, by positivity, ?_⟩
  intro M hM S hS
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hK₀ := zero_le_one.trans hK
  let L := log (M + 10)
  have hL : 1 ≤ L := (le_log_iff_exp_le (by positivity : 0 < M + 10)).mpr
    (by linarith [exp_one_lt_three])
  have hL₀ := zero_le_one.trans hL
  let j (z : ℂ) := ⌊z.im / M⌋₊
  let f (z : ℂ) := zeroMass z / (1 + z.im / M)^3
  have hbin (n : ℕ) : (∑ z ∈ S.filter (fun z ↦ j z = n), f z) ≤ 2 * K * M * L * b n := by
    let H := ((n : ℝ) + 1) * M
    let T := S.filter (fun z ↦ j z = n)
    have hH : 0 ≤ H := by dsimp [H]; positivity
    have hbnd (z : ℂ) (hz : z ∈ T) : (n : ℝ) ≤ z.im / M ∧ z.im / M < (n : ℝ) + 1 := by
      obtain ⟨hs, he⟩ := mem_filter.mp hz
      exact (Nat.floor_eq_iff (div_nonneg (hS z hs).2.le hM₀.le)).mp he
    have hmass : ∑ z ∈ T, zeroMass z ≤ (H - (n : ℝ) * M + 1) * (K * log (H + 10)) := by
      refine (hcount H hH).band (mul_nonneg hK₀ (log_nonneg (by linarith))) T
        (fun z hz ↦ ?_) (by dsimp [H]; nlinarith) ?_
      · obtain ⟨hz₀, hz₁⟩ := hS z (mem_filter.mp hz).1
        exact mem_positiveZeros.mpr ⟨hz₀, hz₁, ((div_lt_iff₀ hM₀).mp (hbnd z hz).2).le⟩
      · exact fun z hz ↦ ⟨(le_div_iff₀ hM₀).mp (hbnd z hz).1,
          ((div_lt_iff₀ hM₀).mp (hbnd z hz).2).le⟩
    have hlog : log (H + 10) ≤ ((n : ℝ) + 1) * L := by
      calc
        _ ≤ log (((n : ℝ) + 1) * (M + 10)) := by
          apply log_le_log (by positivity)
          dsimp [H]
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        _ = log ((n : ℝ) + 1) + L := log_mul (by positivity) (by positivity)
        _ ≤ (n : ℝ) + L := by
          linarith [log_le_sub_one_of_pos (by positivity : 0 < (n : ℝ) + 1)]
        _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hL)]
    have hmass' : ∑ z ∈ T, zeroMass z ≤ 2 * M * (K * (((n : ℝ) + 1) * L)) := by
      refine hmass.trans (mul_le_mul ?_ (mul_le_mul_of_nonneg_left hlog (by positivity))
        (mul_nonneg hK₀ (log_nonneg (by linarith))) (by positivity))
      dsimp [H]
      nlinarith
    have hd : 0 < (n : ℝ) + 1 := by positivity
    calc
      _ ≤ ∑ z ∈ T, zeroMass z / ((n : ℝ) + 1)^3 := by
        apply sum_le_sum
        intro z hz
        exact div_le_div_of_nonneg_left (zeroMass_nonneg z) (pow_pos hd 3)
          (pow_le_pow_left₀ hd.le (by linarith [(hbnd z hz).1]) 3)
      _ = (∑ z ∈ T, zeroMass z) / ((n : ℝ) + 1)^3 := by rw [sum_div]
      _ ≤ (2 * M * (K * (((n : ℝ) + 1) * L))) / ((n : ℝ) + 1)^3 :=
        div_le_div_of_nonneg_right hmass' (by positivity)
      _ = _ := by dsimp [b]; field_simp
  change ∑ z ∈ S, f z ≤ _
  rw [← sum_fiberwise_of_maps_to (t := S.image j) (fun z hz ↦ mem_image_of_mem j hz)]
  calc
    _ ≤ ∑ n ∈ S.image j, 2 * K * M * L * b n := sum_le_sum fun n _ ↦ hbin n
    _ = 2 * K * M * L * ∑ n ∈ S.image j, b n := (mul_sum ..).symm
    _ ≤ 2 * K * M * L * B :=
      mul_le_mul_of_nonneg_left
        (hb.sum_le_tsum _ (fun n _ ↦ by dsimp [b]; positivity)) (by positivity)
    _ = _ := by ring

open scoped Classical in
/-- A pointwise transform error with inverse-cube decay is absolutely summable
over the positive zeros, with a bound uniform in the truncation height. -/
theorem sampling_zero_error_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ {M A : ℝ}, 1 ≤ M → 0 ≤ A → ∀ {E : ℂ → ℝ},
    (∀ z, riemannZeta z = 0 → 0 < z.im →
      |E z| ≤ A / M^2 / (1 + z.im / M)^3) →
      Summable (fun z : ℂ ↦ if riemannZeta z = 0 ∧ 0 < z.im then zeroMass z * E z else 0) ∧
      |∑' z : ℂ, if riemannZeta z = 0 ∧ 0 < z.im then zeroMass z * E z else 0| ≤
        C * A * log (M + 10) / M := by
  obtain ⟨C,hC,hbound⟩ := sampling_zero_mass_bound
  refine ⟨C,hC,?_⟩
  intro M A hM hA E hE
  let F (z : ℂ) := if riemannZeta z = 0 ∧ 0 < z.im then zeroMass z * E z else 0
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hn (z : ℂ) : 0 ≤ |F z| := abs_nonneg _
  have hfinite (S : Finset ℂ) : (∑ z ∈ S, |F z|) ≤ C * A * log (M + 10) / M := by
    let T := S.filter fun z ↦ riemannZeta z = 0 ∧ 0 < z.im
    have hT (z : ℂ) (hz : z ∈ T) : riemannZeta z = 0 ∧ 0 < z.im := (mem_filter.mp hz).2
    have heq : ∑ z ∈ T, |F z| = ∑ z ∈ S, |F z| := by
      apply sum_subset (filter_subset _ _)
      intro z hz hnot
      have hp : ¬ (riemannZeta z = 0 ∧ 0 < z.im) := fun h ↦ hnot (mem_filter.mpr ⟨hz,h⟩)
      simp [F, hp]
    rw [← heq]
    calc
      _ ≤ ∑ z ∈ T, (A / M^2) * (zeroMass z / (1 + z.im / M)^3) := by
        apply sum_le_sum
        intro z hz
        rw [show F z = _ from ite_eq_left (hT z hz), abs_mul, abs_of_nonneg (zeroMass_nonneg z)]
        convert mul_le_mul_of_nonneg_left (hE z (hT z hz).1 (hT z hz).2) (zeroMass_nonneg z) using 1
        ring
      _ ≤ (A / M^2) * (C * M * log (M + 10)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hbound M hM T hT) (by positivity)
      _ = _ := by field_simp
  have hs := summable_of_sum_le hn hfinite
  refine ⟨hs.of_abs, ?_⟩
  have hn' : Summable (fun z ↦ ‖F z‖) := by simpa only [Real.norm_eq_abs] using hs
  have ht := norm_tsum_le_tsum_norm hn'
  rw [Real.norm_eq_abs] at ht
  simp only [Real.norm_eq_abs] at ht
  exact ht.trans (hs.tsum_le_of_sum_le hfinite)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.sampling_zero_mass_bound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.sampling_zero_mass_bound
