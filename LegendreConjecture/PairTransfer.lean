module

public import LegendreConjecture.PairCorrelation
public import LegendreConjecture.SquareExplicitFormula
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From pair bounds to primes between consecutive squares

Summing the block estimates controls the signed cutoff average with a fixed
margin below one half. The pair bound is only needed at anchors where the
average is already at least one quarter.
-/

public section

namespace LegendreConjecture.OneSidedZeros

open Finset Filter Real

/-- The correlation budget over the retained dyadic blocks. -/
@[expose] def pairEstimate (n : ℕ) : Prop :=
  let T := height n
  ∃ k : ℕ, pairRange T k ∧
    (∑ j ∈ range k, pairCorrelation n (pairHeight T j) / log (pairHeight T j)) ≤ 2 * T

private theorem height_mul_cutoffAverage (n : ℕ) (hT : 0 < height n) :
    height n * cutoffAverage n =
      ∑ z ∈ positiveZeros (2 * π * height n), pairCos n z * pairWeight (height n) z.im := by
  rw [cutoffAverage_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  unfold pairCos pairWeight zeroMass
  field_simp [hT.ne']

private theorem low_cutoff_sum_le (n : ℕ) {T : ℝ} (hT : 0 < T) (k : ℕ) :
    (∑ z ∈ positiveZeros (pairEdge T k), pairCos n z * pairWeight T z.im) ≤
      2 * ∑ z ∈ positiveZeros (pairEdge T k), zeroMass z := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z hz
  obtain ⟨_, hz0, hzH⟩ := mem_positiveZeros.mp hz
  calc
    _ ≤ |pairCos n z * pairWeight T z.im| := le_abs_self _
    _ = |pairWeight T z.im| * |pairCos n z| := by rw [abs_mul, mul_comm]
    _ ≤ _ := mul_le_mul (pairWeight_abs_le hT hz0.le (hzH.trans (pairEdge_le hT k)))
      (abs_pairCos_le n z) (abs_nonneg _) zero_le_two

/-- The dyadic pair budget eventually bounds the cutoff average strictly below `9 / 20`. -/
theorem eventually_cutoffAverage_lt_of_pair_estimate
    (h : ∀ᶠ n : ℕ in atTop, 1 / 4 ≤ cutoffAverage n → pairEstimate n) :
    ∀ᶠ n : ℕ in atTop, cutoffAverage n < 1 / 2 - 1 / 20 := by
  filter_upwards [h, eventually_pair_scales] with n hn hscales
  by_cases hq : 1 / 4 ≤ cutoffAverage n
  swap
  · linarith only [lt_of_not_ge hq]
  let T := height n
  let R := 10000000 * (log T) ^ 3 / T
  have hT : 0 < T := by dsimp [T, height]; positivity
  obtain ⟨hl, hwidth, hmass, hlow⟩ := hscales
  obtain ⟨k, hk, hcorr⟩ := hn hq
  have hlT : 0 < log T := zero_lt_one.trans_le hl
  have hR : 0 ≤ R := by positivity
  have htest := Finset.sum_le_sum (s := range k) fun j hj ↦ by
    have hb := pairHeight_bounds hT hk (mem_range.mp hj)
    have hw := hwidth (pairHeight T j) hb.1 hb.2
    have hH : 0 < pairHeight T j := (by positivity : 0 < T / (log T) ^ 2).trans_le hb.1
    exact pairBand_cutoff_le n hT hH hb.2 hw.1 (show 2 * pairWidth _ * (20004 / _) ≤ R from hw.2)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at htest
  rw [pairBand_sum hT k (fun z ↦ pairCos n z * pairWeight T z.im),
    ← height_mul_cutoffAverage n hT] at htest
  have henergy : (3 / (8 * π)) *
      (∑ j ∈ range k, pairCorrelation n (pairHeight T j) / log (pairHeight T j)) <
        (239 / 1000 : ℝ) * T := by
    have hcoef : 3 / (4 * π) < (239 / 1000 : ℝ) := by
      rw [div_lt_iff₀ (show 0 < 4 * π by positivity)]
      linarith only [pi_gt_d2]
    calc
      _ ≤ (3 / (8 * π)) * (2 * T) := mul_le_mul_of_nonneg_left hcorr (by positivity)
      _ = (3 / (4 * π)) * T := by ring
      _ < _ := mul_lt_mul_of_pos_right hcoef hT
  have hint : (∑ j ∈ range k, ∫ x in pairHeight T j..2 * pairHeight T j, pairWeight T x ^ 2) ≤
      (5 / 2 : ℝ) * T :=
    (pairIntegral_sum_le hT k ((continuous_pairWeight T).pow 2) (fun _ ↦ sq_nonneg _)).trans
      (integral_pairWeight_sq_le hT)
  have hheight : (∑ j ∈ range k, pairHeight T j) ≤ 8 * T :=
    (pairHeight_sum_le hT k).trans
      (mul_le_mul_of_nonneg_right (by linarith only [pi_lt_four]) hT.le)
  have herr : R * (∑ j ∈ range k, ∑ z ∈ pairBand (pairHeight T j), zeroMass z) ≤ T / 1000 := by
    rw [pairBand_sum hT k]
    exact (mul_le_mul_of_nonneg_left
      (sub_le_self _ (Finset.sum_nonneg fun z _ ↦ zeroMass_nonneg z)) hR).trans hmass
  have htail := (low_cutoff_sum_le n hT k).trans (hlow k hk)
  apply lt_of_mul_lt_mul_left _ hT.le
  linarith only [htest, henergy, hint, hheight, herr, htail]

/-- Under RH the eventual dyadic pair budget suffices for primes between squares. -/
theorem eventually_legendre_of_pair_estimate (rh : RiemannHypothesis)
    (h : ∀ᶠ n : ℕ in atTop, 1 / 4 ≤ cutoffAverage n → pairEstimate n) : EventuallyLegendre :=
  eventually_legendre_of_rh_average rh (by norm_num : 0 < (1 / 20 : ℝ))
    ((eventually_cutoffAverage_lt_of_pair_estimate h).mono fun _ hn ↦ le_of_lt hn)

/-- It suffices to have the pointwise bound on the blocks in one retained range. -/
theorem eventually_legendre_of_pair_height_bound (rh : RiemannHypothesis)
    (h : ∀ᶠ n : ℕ in atTop, 1 / 4 ≤ cutoffAverage n →
      let T := height n
      ∃ k : ℕ, pairRange T k ∧ ∀ j < k,
        pairCorrelation n (pairHeight T j) ≤ pairHeight T j * log (pairHeight T j) / π) :
    EventuallyLegendre := by
  apply eventually_legendre_of_pair_estimate rh
  filter_upwards [h, eventually_pair_scales] with n hn hscales hq
  let T := height n
  have hT : 0 < T := by dsimp [T, height]; positivity
  obtain ⟨k, hk, hbound⟩ := hn hq
  refine ⟨k, hk, ?_⟩
  have hterm (j : ℕ) (hj : j ∈ range k) :
      pairCorrelation n (pairHeight T j) / log (pairHeight T j) ≤ pairHeight T j / π := by
    have hb := pairHeight_bounds hT hk (mem_range.mp hj)
    have hM := (hscales.2.1 (pairHeight T j) hb.1 hb.2).1
    apply (div_le_iff₀ (pairWidth_log_pos hM)).2
    calc
      _ ≤ _ := hbound j (mem_range.mp hj)
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_div, div_le_iff₀ pi_pos, mul_right_comm (2 : ℝ) T π]
  exact pairHeight_sum_le hT k

/-- A uniform bound over the height interval implies the bound on the retained blocks. -/
theorem eventually_legendre_of_pair_bound (rh : RiemannHypothesis)
    (h : ∀ᶠ n : ℕ in atTop, 1 / 4 ≤ cutoffAverage n → ∀ H : ℝ,
      height n / (log (height n)) ^ 2 ≤ H → H ≤ π * height n →
      pairCorrelation n H ≤ H * log H / π) : EventuallyLegendre := by
  apply eventually_legendre_of_pair_height_bound rh
  filter_upwards [h, eventually_pair_scales] with n hn hscales hq
  have hT : 0 < height n := by unfold height; positivity
  obtain ⟨k, hk⟩ := exists_pairRange hT hscales.1
  refine ⟨k, hk, fun j hj ↦ ?_⟩
  have hb := pairHeight_bounds hT hk hj
  exact hn hq _ hb.1 hb.2

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_cutoffAverage_lt_of_pair_estimate' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_cutoffAverage_lt_of_pair_estimate

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_legendre_of_pair_estimate' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_legendre_of_pair_estimate

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_legendre_of_pair_bound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_legendre_of_pair_bound
