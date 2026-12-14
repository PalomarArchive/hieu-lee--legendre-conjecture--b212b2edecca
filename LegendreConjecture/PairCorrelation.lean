module

public import LegendreConjecture.PairHeights
public import LegendreConjecture.PairWindow
public import LegendreConjecture.PairEnergy
public import LegendreConjecture.PairCutoff
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block pair correlation

The normalized real-space energy equals the multiplicity-weighted sum over
ordered pairs of zeros in a block. Testing the energy with a padded cutoff
bounds the block's contribution to the signed zero sum.
-/

public section

namespace LegendreConjecture.OneSidedZeros

open MeasureTheory Real

@[expose] noncomputable def pairCos (n : ℕ) (z : ℂ) : ℝ :=
  zeroMass z * cos (z.im * log (squareCenter n))

@[expose] noncomputable def pairSin (n : ℕ) (z : ℂ) : ℝ :=
  zeroMass z * sin (z.im * log (squareCenter n))

theorem abs_pairCos_le (n : ℕ) (z : ℂ) : |pairCos n z| ≤ zeroMass z := by
  rw [pairCos, abs_mul, abs_of_nonneg (zeroMass_nonneg z)]
  exact mul_le_of_le_one_right (zeroMass_nonneg z) (abs_cos_le_one _)

/-- The window overlap divided by its value at zero displacement. -/
@[expose] noncomputable def pairAutocorrelation (M d : ℝ) : ℝ :=
  (∫ x : ℝ, pairWindow M x * pairWindow M (x - d)) / (∫ x : ℝ, pairWindow M x ^ 2)

theorem pairAutocorrelation_zero {M : ℝ} (hM : 1 ≤ M) : pairAutocorrelation M 0 = 1 := by
  simp only [pairAutocorrelation, sub_zero, ← pow_two]
  exact div_self (integral_pairWindow_sq_pos hM).ne'

/-- The energy of the two phased zero sums, normalized by the window overlap at zero. -/
@[expose] noncomputable def pairCorrelation (n : ℕ) (H : ℝ) : ℝ :=
  let K := pairWindow (pairWidth H)
  pairEnergy K (pairBand H) (pairCos n) (pairSin n) / (∫ x : ℝ, K x ^ 2)

theorem pairCorrelation_nonneg (n : ℕ) (H : ℝ) : 0 ≤ pairCorrelation n H :=
  div_nonneg (pairEnergy_nonneg _ _ _ _) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Both orders of each pair occur, including the diagonal. The two analytic
orders count all choices of copies at the two zeros. -/
theorem pairCorrelation_eq_pairSum (n : ℕ) {H : ℝ} (hM : 1 ≤ pairWidth H) :
    pairCorrelation n H = ∑ z ∈ pairBand H, ∑ w ∈ pairBand H,
      zeroMass z * zeroMass w * cos ((z.im - w.im) * log (squareCenter n)) *
        pairAutocorrelation (pairWidth H) (w.im - z.im) := by
  let K := pairWindow (pairWidth H)
  have hb (x : ℝ) : |K x| ≤ 1 / pairWidth H := by
    rw [abs_of_nonneg (pairWindow_nonneg hM x)]
    exact pairWindow_le hM x
  change pairEnergy K _ _ _ / (∫ x : ℝ, K x ^ 2) = _
  rw [pairEnergy_eq_pairSum hb (integrable_pairWindow hM), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro w _
  have hoverlap : (∫ x : ℝ, K (x - z.im) * K (x - w.im)) =
      ∫ x : ℝ, K x * K (x - (w.im - z.im)) := by
    rw [← integral_sub_right_eq_self (fun x : ℝ ↦ K x * K (x - (w.im - z.im))) z.im]
    simp only [show ∀ x : ℝ, x - z.im - (w.im - z.im) = x - w.im from fun x ↦ by ring]
  have hphase : pairCos n z * pairCos n w + pairSin n z * pairSin n w =
      zeroMass z * zeroMass w * cos ((z.im - w.im) * log (squareCenter n)) := by
    rw [sub_mul, cos_sub]
    unfold pairCos pairSin
    ring
  simp only [hphase, hoverlap, pairAutocorrelation, mul_div_assoc, K]

theorem pairWidth_log_pos {H : ℝ} (hM : 1 ≤ pairWidth H) : 0 < log H :=
  pos_of_mul_pos_right (show 0 < 8 * π * log H from zero_lt_one.trans_le hM) (by positivity)

/-- Bound the signed contribution of one block by its correlation, the padded
cutoff's squared-integral bound, and the first-moment error. -/
theorem pairBand_cutoff_le (n : ℕ) {T H R : ℝ} (hT : 0 < T) (hH : 0 < H) (ht : H ≤ π * T)
    (hM : 1 ≤ pairWidth H) (hR : 2 * pairWidth H * (20004 / H) ≤ R) :
    (∑ z ∈ pairBand H, pairCos n z * pairWeight T z.im) ≤
      (3 / (8 * π)) * (pairCorrelation n H / log H) +
        ((∫ x in H..2 * H, pairWeight T x ^ 2) + H / 1000) / 12 +
        R * ∑ z ∈ pairBand H, zeroMass z := by
  let M := pairWidth H
  let K := pairWindow M
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hK (x : ℝ) : K x ≤ 1 :=
    (pairWindow_le hM x).trans ((div_le_iff₀ hM0).2 (by simpa only [one_mul] using hM))
  have hvar := pairEnergy_test hM0.le (show 0 ≤ 20004 / H by positivity)
    (pairWindow_nonneg hM) hK (integrable_pairWindow hM) (integral_pairWindow hM)
    (integrable_abs_mul_pairWindow hM) (integral_abs_mul_pairWindow_le hM)
    (pairBand H) (pairCos n) (pairSin n) (paddedWeight T H) (integrable_paddedWeight_sq T H)
    (fun _ hz x ↦ paddedWeight_approx hT hH ht (pairBand_mem hz).1 (pairBand_mem hz).2 x)
  have hcut : (∑ z ∈ pairBand H, pairCos n z * paddedWeight T H z.im) =
      ∑ z ∈ pairBand H, pairCos n z * pairWeight T z.im := by
    apply Finset.sum_congr rfl
    intro z hz
    rw [paddedWeight_eq hH (pairBand_mem hz).1 (pairBand_mem hz).2]
  rw [hcut] at hvar
  refine hvar.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · have henergy : pairEnergy K (pairBand H) (pairCos n) (pairSin n) =
        pairCorrelation n H * (∫ x : ℝ, K x ^ 2) := by
      rw [pairCorrelation, div_mul_cancel₀ _ (integral_pairWindow_sq_pos hM).ne']
    calc
      _ = 3 * (pairCorrelation n H * (∫ x : ℝ, K x ^ 2)) := by rw [henergy]
      _ ≤ 3 * (pairCorrelation n H * (1 / M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (integral_pairWindow_sq_le hM)
          (pairCorrelation_nonneg n H)) (by norm_num)
      _ = _ := by
        dsimp only [M, pairWidth]
        ring
  · exact div_le_div_of_nonneg_right (integral_paddedWeight_sq_le hT hH ht) (by norm_num)
  · have habs : 0 ≤ ∑ z ∈ pairBand H, |pairCos n z| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    exact mul_le_mul hR (Finset.sum_le_sum fun z _ ↦ abs_pairCos_le n z) habs
      ((by positivity : 0 ≤ 2 * M * (20004 / H)).trans hR)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.pairCorrelation_eq_pairSum' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.pairCorrelation_eq_pairSum

/-- info: 'LegendreConjecture.OneSidedZeros.pairBand_cutoff_le' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.pairBand_cutoff_le
