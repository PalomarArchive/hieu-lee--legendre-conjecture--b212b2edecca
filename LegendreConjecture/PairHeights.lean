module

public import LegendreConjecture.ZeroBands
public import LegendreConjecture.BroadMass
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Dyadic bands for the pair sum and the bounds on the errors across those bands. -/

@[expose] public section

noncomputable section

namespace LegendreConjecture.OneSidedZeros

open Finset Filter Real

def pairEdge (T : ℝ) (j : ℕ) : ℝ := 2 * π * T / 2 ^ j

def pairHeight (T : ℝ) (j : ℕ) : ℝ := pairEdge T (j + 1)

def pairWidth (H : ℝ) : ℝ := 8 * π * log H

def pairRange (T : ℝ) (k : ℕ) : Prop :=
  T / (log T)^2 ≤ pairEdge T k ∧ pairEdge T k < 2 * (T / (log T)^2)

def pairBand (H : ℝ) : Finset ℂ := positiveZeros (2 * H) \ positiveZeros H

private theorem pairEdge_eq_two_height (T : ℝ) (j : ℕ) :
    pairEdge T j = 2 * pairHeight T j := by
  rw [pairHeight, pairEdge, pairEdge, pow_succ]
  ring

private theorem pairEdge_antitone {T : ℝ} (hT : 0 < T) : Antitone (pairEdge T) := by
  intro i j hij
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) hij)

theorem pairEdge_pos {T : ℝ} (hT : 0 < T) (k : ℕ) : 0 < pairEdge T k := by
  unfold pairEdge
  positivity

theorem pairEdge_le {T : ℝ} (hT : 0 < T) (k : ℕ) : pairEdge T k ≤ 2 * π * T := by
  simpa [pairEdge] using pairEdge_antitone hT (Nat.zero_le k)

theorem exists_pairRange {T : ℝ} (hT : 0 < T) (hl : 1 ≤ log T) : ∃ k, pairRange T k := by
  have hl2 : 0 < (log T)^2 := by positivity
  have hx : 1 ≤ 2 * π * (log T)^2 := by
    calc
      1 ≤ 2 * π * (1 : ℝ)^2 := by linarith [pi_gt_three]
      _ ≤ _ := by gcongr
  obtain ⟨k, hlo, hhi⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
  have hk : 0 < (2 : ℝ)^k := by positivity
  refine ⟨k, ?_, ?_⟩
  · unfold pairEdge
    apply (div_le_div_iff₀ hl2 hk).mpr
    calc
      T * 2^k ≤ T * (2 * π * (log T)^2) := mul_le_mul_of_nonneg_left hlo hT.le
      _ = _ := by ring
  · rw [pairEdge, ← mul_div_assoc, div_lt_div_iff₀ hk hl2]
    rw [pow_succ] at hhi
    calc
      2 * π * T * (log T)^2 = T * (2 * π * (log T)^2) := by ring
      _ < T * (2^k * 2) := mul_lt_mul_of_pos_left hhi hT
      _ = _ := by ring

theorem pairHeight_bounds {T : ℝ} {k j : ℕ} (hT : 0 < T) (hr : pairRange T k)
    (hj : j < k) : T / (log T)^2 ≤ pairHeight T j ∧ pairHeight T j ≤ π * T := by
  refine ⟨hr.1.trans (pairEdge_antitone hT (Nat.succ_le_of_lt hj)), ?_⟩
  calc
    pairHeight T j ≤ pairEdge T 1 := pairEdge_antitone hT (Nat.succ_le_succ (Nat.zero_le j))
    _ = π * T := by simp [pairEdge]; ring

theorem pairHeight_sum_le {T : ℝ} (hT : 0 < T) (k : ℕ) :
    (∑ j ∈ range k, pairHeight T j) ≤ 2 * π * T := by
  have hsum : (∑ j ∈ range k, pairHeight T j) = 2 * π * T - pairEdge T k := by
    induction k with
    | zero => simp [pairEdge]
    | succ k ih =>
      rw [sum_range_succ, ih]
      have hstep := pairEdge_eq_two_height T k
      change pairEdge T k = 2 * pairEdge T (k + 1) at hstep
      change 2 * π * T - pairEdge T k + pairEdge T (k + 1) = _
      linarith only [hstep]
  rw [hsum]
  exact sub_le_self _ (pairEdge_pos hT k).le

theorem pairBand_mem {H : ℝ} {z : ℂ} (hz : z ∈ pairBand H) : H < z.im ∧ z.im ≤ 2 * H := by
  obtain ⟨hband, hbelow⟩ := mem_sdiff.mp hz
  obtain ⟨hzeta, hzpos, hzle⟩ := mem_positiveZeros.mp hband
  exact ⟨lt_of_not_ge fun h ↦ hbelow (mem_positiveZeros.mpr ⟨hzeta, hzpos, h⟩), hzle⟩

theorem pairBand_sum {T : ℝ} (hT : 0 < T) (k : ℕ) (f : ℂ → ℝ) :
    (∑ j ∈ range k, ∑ z ∈ pairBand (pairHeight T j), f z) =
      (∑ z ∈ positiveZeros (2 * π * T), f z) - (∑ z ∈ positiveZeros (pairEdge T k), f z) := by
  induction k with
  | zero => simp [pairEdge]
  | succ k ih =>
    have hsub := positiveZeros_mono (pairEdge_antitone hT (Nat.le_succ k))
    rw [sum_range_succ, ih, pairBand, ← pairEdge_eq_two_height, pairHeight, sum_sdiff_eq_sub hsub]
    abel

theorem pairIntegral_sum_le {T : ℝ} (hT : 0 < T) (k : ℕ) {f : ℝ → ℝ}
    (hf : Continuous f) (hp : ∀ x, 0 ≤ f x) :
    (∑ j ∈ range k, ∫ x in pairHeight T j..2 * pairHeight T j, f x) ≤
      ∫ x in (0 : ℝ)..2 * π * T, f x := by
  have hsum : (∑ j ∈ range k, ∫ x in pairHeight T j..2 * pairHeight T j, f x) =
      ∫ x in pairEdge T k..2 * π * T, f x := by
    induction k with
    | zero => simp [pairEdge]
    | succ k ih =>
      rw [sum_range_succ, ih, ← pairEdge_eq_two_height, add_comm,
        intervalIntegral.integral_add_adjacent_intervals
          (hf.intervalIntegrable (pairHeight T k) (pairEdge T k)) (hf.intervalIntegrable ..)]
      rfl
  rw [hsum, ← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 (pairEdge T k)) (hf.intervalIntegrable ..)]
  exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg_of_forall (pairEdge_pos hT k).le hp)

theorem eventually_pair_scales : ∀ᶠ n : ℕ in atTop,
    let T := height n
    1 ≤ log T ∧
    (∀ H : ℝ, T / (log T)^2 ≤ H → H ≤ π * T →
      1 ≤ pairWidth H ∧ 2 * pairWidth H * (20004 / H) ≤ 10000000 * (log T)^3 / T) ∧
    (10000000 * (log T)^3 / T) * (∑ z ∈ positiveZeros (2 * π * T), zeroMass z) ≤ T / 1000 ∧
    (∀ k : ℕ, pairRange T k → 2 * (∑ z ∈ positiveZeros (pairEdge T k), zeroMass z) ≤ T / 1000) := by
  obtain ⟨K, hK, hunit⟩ := unitMass_logarithmic
  have hKpos : 0 < K := by linarith
  have hshift : Tendsto (fun n : ℕ ↦ n + 2) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_right n 2) tendsto_id
  have hheight : Tendsto height atTop atTop := by
    change Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop).comp hshift
  have htwenty := hheight.eventually (eventually_ge_atTop (20 : ℝ))
  have hlog := (tendsto_log_atTop.comp hheight).eventually (eventually_ge_atTop (50000 * K))
  have hgrowth (p : ℕ) {A : ℝ} (hA : 0 < A) :
      ∀ᶠ n : ℕ in atTop, A * (log (height n))^p ≤ height n := by
    simpa only [height, Nat.cast_add, Nat.cast_ofNat] using
      hshift.eventually (eventually_log_power_le p hA)
  filter_upwards [htwenty, hlog, hgrowth 2 (by norm_num : (0 : ℝ) < 3),
    hgrowth 4 (by positivity : 0 < 1000000000000 * K)] with n hn20 hnlog hn2 hn4
  let T := height n
  change 20 ≤ T at hn20
  change 50000 * K ≤ log T at hnlog
  change 3 * (log T)^2 ≤ T at hn2
  change 1000000000000 * K * (log T)^4 ≤ T at hn4
  have hT : 0 < T := by linarith
  have hl : 1 ≤ log T := by linarith
  have hlpos : 0 < log T := by linarith
  have hl2 : 0 < (log T)^2 := by positivity
  have hlogSq : log (T^2) = 2 * log T := by simpa only [Nat.cast_ofNat] using log_pow T 2
  have hlo : 3 ≤ T / (log T)^2 := (le_div_iff₀ hl2).mpr hn2
  have htop : 2 * π * T ≤ 8 * T := mul_le_mul_of_nonneg_right (by linarith [pi_lt_four]) hT.le
  have htopSq : 2 * π * T + 10 ≤ T^2 := by
    calc
      2 * π * T + 10 ≤ 8 * T + 10 := by gcongr
      _ ≤ 20 * T := by linarith
      _ ≤ T^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hn20 hT.le
  have hmass (V : ℝ) (hV : 0 ≤ V) (hVtop : V ≤ 2 * π * T) :
      (∑ z ∈ positiveZeros V, zeroMass z) ≤ (V + 1) * (2 * K * log T) := by
    have hlogV : log (V + 10) ≤ 2 * log T := by
      rw [← hlogSq]
      exact log_le_log (by positivity) ((add_le_add hVtop (le_refl (10 : ℝ))).trans htopSq)
    calc
      (∑ z ∈ positiveZeros V, zeroMass z) ≤ (V - 0 + 1) * (K * log (V + 10)) :=
        (hunit V hV).band (mul_nonneg hKpos.le (log_nonneg (by linarith))) _ Subset.rfl hV
          (fun z hz ↦ ⟨(mem_positiveZeros.mp hz).2.1.le, (mem_positiveZeros.mp hz).2.2⟩)
      _ = (V + 1) * (K * log (V + 10)) := by rw [sub_zero]
      _ ≤ (V + 1) * (K * (2 * log T)) := by gcongr
      _ = _ := by ring
  refine ⟨hl, ?_, ?_, ?_⟩
  · intro H hHlo hHhi
    have hH3 : 3 ≤ H := hlo.trans hHlo
    have hH : 0 < H := by linarith
    have hlogH : 1 ≤ log H :=
      (le_log_iff_exp_le hH).mpr (exp_one_lt_three.le.trans hH3)
    have hlogHT : log H ≤ 2 * log T := by
      rw [← hlogSq]
      apply log_le_log hH (hHhi.trans ?_)
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith [pi_lt_four]) hT.le
    have hwidth : pairWidth H ≤ 64 * log T := by
      calc
        pairWidth H = 8 * π * log H := rfl
        _ ≤ 8 * 4 * (2 * log T) := by
          gcongr
          exact pi_lt_four.le
        _ = _ := by ring
    refine ⟨?_, ?_⟩
    · calc
        1 ≤ 8 * π * 1 := by linarith [pi_gt_three]
        _ ≤ pairWidth H := mul_le_mul_of_nonneg_left hlogH (by positivity)
    · calc
        2 * pairWidth H * (20004 / H) ≤ 2 * (64 * log T) * (20004 / (T / (log T)^2)) := by
          gcongr
        _ = 2560512 * (log T)^3 / T := by field_simp; ring
        _ ≤ _ := by gcongr; norm_num
  · calc
      _ ≤ (10000000 * (log T)^3 / T) * ((2 * π * T + 1) * (2 * K * log T)) := by
        exact mul_le_mul_of_nonneg_left (hmass _ (by positivity) le_rfl) (by positivity)
      _ ≤ (10000000 * (log T)^3 / T) * ((9 * T) * (2 * K * log T)) := by
        gcongr
        linarith
      _ = 180000000 * K * (log T)^4 := by field_simp; ring
      _ ≤ (1000000000000 * K * (log T)^4) / 1000 := by
        ring_nf
        gcongr
        norm_num
      _ ≤ T / 1000 := div_le_div_of_nonneg_right hn4 (by norm_num)
  · intro k hk
    have hVk : pairEdge T k + 1 ≤ 3 * (T / (log T)^2) := by linarith [hk.2]
    have hratio : 12 * K / log T ≤ 1 / 1000 :=
      (div_le_iff₀ hlpos).mpr (by linarith)
    calc
      _ ≤ 2 * ((pairEdge T k + 1) * (2 * K * log T)) :=
        mul_le_mul_of_nonneg_left (hmass _ (pairEdge_pos hT k).le (pairEdge_le hT k)) (by norm_num)
      _ ≤ 2 * ((3 * (T / (log T)^2)) * (2 * K * log T)) := by gcongr
      _ = (12 * K / log T) * T := by field_simp; ring
      _ ≤ (1 / 1000) * T := mul_le_mul_of_nonneg_right hratio hT.le
      _ = T / 1000 := by ring

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.pairBand_sum' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.pairBand_sum

/-- info: 'LegendreConjecture.OneSidedZeros.pairIntegral_sum_le' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.pairIntegral_sum_le

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_pair_scales' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_pair_scales
