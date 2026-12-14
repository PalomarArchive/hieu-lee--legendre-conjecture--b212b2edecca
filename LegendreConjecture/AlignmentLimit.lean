module

public import LegendreConjecture.AlignmentOrbits
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Asymptotic alternation on moving windows, including arbitrary subsequences of anchors. -/

public section

noncomputable section

namespace LegendreConjecture.OneSidedZeros

open Filter MeasureTheory Real intervalIntegral
open scoped Topology

/-- Mean-square alternation under RH, with the sign tracking the parity of
the translate. The logarithm of the translated right cutoff is sublinear in
the height scale. -/
theorem alignment_alternation_tendsto (rh : RiemannHypothesis)
    {ι : Type*} {l : Filter ι} {n k : ι → ℕ} {a L R : ι → ℝ}
    (hn : Tendsto n l atTop)
    (hwin : ∀ᶠ i in l, 1 / 2 ≤ a i ∧ 1 ≤ R i ∧ (R i) ^ 2 ≤ n i ∧ R i ≤ L i ∧
      1 ≤ k i ∧ (k i : ℝ) ≤ (R i) ^ 2)
    (hk : Tendsto (fun i ↦ sqrt (k i) / R i) l (𝓝 0))
    (hb : Tendsto (fun i ↦
      log ((a i + L i + (k i : ℝ) * alignmentPeriod (n i)) * height (n i) + 10) /
        height (n i)) l (𝓝 0)) :
    Tendsto (fun i ↦ alignmentEnergy (fun t ↦
      alignmentSignal (n i) (t + (k i : ℝ) * alignmentPeriod (n i)) -
        (-1 : ℝ) ^ k i * alignmentSignal (n i) t) (a i) (L i)) l (𝓝 0) := by
  obtain ⟨η, hη⟩ := exists_smoothBump
  obtain ⟨K, _, hK⟩ := eventually_alignment_bounds rh hη
  let b (i : ι) := a i + L i + (k i : ℝ) * alignmentPeriod (n i)
  let ε (i : ι) := K * log (b i * height (n i) + 10) / height (n i)
  have herr : Tendsto ε l (𝓝 0) := by
    simpa only [ε, b, mul_div_assoc, mul_zero] using hb.const_mul K
  have hmajor : Tendsto (fun i ↦ 30720000000 * sqrt (k i) / R i + 8 * (ε i) ^ 2) l (𝓝 0) := by
    have h := (hk.const_mul (30720000000 : ℝ)).add ((herr.pow 2).const_mul (8 : ℝ))
    simpa only [mul_div_assoc, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using h
  refine squeeze_zero' ?_ ?_ hmajor
  · filter_upwards [hwin] with i hi
    have hL : 0 ≤ L i := by linarith [hi.2.1, hi.2.2.2.1]
    exact div_nonneg (intervalIntegral.integral_nonneg (by linarith) (fun _ _ ↦ sq_nonneg _)) hL
  · filter_upwards [hwin, hn.eventually hK] with i hi hki
    exact (hki (a i) (L i) (R i) (k i) hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2.1
      hi.2.2.2.2.2).1

/-- A subexponential right cutoff for the starting window suffices, since the
translate adds at most a cubic term in the height scale to the raw cutoff. -/
theorem alignment_alternation_of_small_windows (rh : RiemannHypothesis)
    {ι : Type*} {l : Filter ι} {n k : ι → ℕ} {a L R : ι → ℝ}
    (hn : Tendsto n l atTop)
    (hwin : ∀ᶠ i in l, 1 / 2 ≤ a i ∧ 1 ≤ R i ∧ (R i) ^ 2 ≤ n i ∧ R i ≤ L i ∧
      1 ≤ k i ∧ (k i : ℝ) ≤ (R i) ^ 2)
    (hk : Tendsto (fun i ↦ sqrt (k i) / R i) l (𝓝 0))
    (hstart : Tendsto (fun i ↦ log ((a i + L i) * height (n i) + 10) / height (n i))
      l (𝓝 0)) :
    Tendsto (fun i ↦ alignmentEnergy (fun t ↦
      alignmentSignal (n i) (t + (k i : ℝ) * alignmentPeriod (n i)) -
        (-1 : ℝ) ^ k i * alignmentSignal (n i) t) (a i) (L i)) l (𝓝 0) := by
  apply alignment_alternation_tendsto rh hn hwin hk
  have hT : Tendsto (fun i ↦ height (n i)) l atTop := by
    refine tendsto_atTop_mono (fun i ↦ ?_) (tendsto_natCast_atTop_atTop.comp hn)
    simp [height]
  have hlog : Tendsto (fun t : ℝ ↦ log t / t) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hmajor : Tendsto (fun i ↦ log ((a i + L i) * height (n i) + 10) / height (n i) +
      4 * (log (height (n i)) / height (n i))) l (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, add_zero] using
      hstart.add ((hlog.comp hT).const_mul (4 : ℝ))
  refine squeeze_zero' ?_ ?_ hmajor
  · filter_upwards [hwin] with i hi
    have ha : 0 ≤ a i + L i := by linarith [hi.1, hi.2.1, hi.2.2.2.1]
    have hP : 0 ≤ (k i : ℝ) * alignmentPeriod (n i) :=
      mul_nonneg (Nat.cast_nonneg _) (alignmentPeriod_pos _).le
    have hT₀ : 0 ≤ height (n i) := by unfold height; positivity
    exact div_nonneg (log_nonneg (by linarith [mul_nonneg (add_nonneg ha hP) hT₀])) hT₀
  · filter_upwards [hwin, hT.eventually_ge_atTop 9] with i hi hTi
    let T := height (n i)
    let A := (a i + L i) * T + 10
    change 9 ≤ T at hTi
    have hT₀ : 0 < T := by linarith
    have ha : 0 ≤ a i + L i := by linarith [hi.1, hi.2.1, hi.2.2.2.1]
    have hA : 1 ≤ A := by
      dsimp only [A]
      linarith [mul_nonneg ha hT₀.le]
    have hkT : (k i : ℝ) ≤ T :=
      (hi.2.2.2.2.2.trans hi.2.2.1).trans (by simp [T, height])
    have hc : squareCenter (n i) ≤ T ^ 2 := by
      unfold squareCenter T height
      nlinarith
    have hc₀ : 0 ≤ squareCenter (n i) := by unfold squareCenter; positivity
    have hshift : 2 * π * (k i : ℝ) * squareCenter (n i) ≤ 8 * T ^ 3 := by
      calc
        _ ≤ 2 * 4 * T * T ^ 2 := by
          gcongr
          exact pi_lt_four.le
        _ = _ := by ring
    have hpow : 1 + 8 * T ^ 3 ≤ T ^ 4 := by
      have hT3 : 1 ≤ T ^ 3 := one_le_pow₀ (by linarith)
      calc
        _ ≤ 9 * T ^ 3 := by linarith
        _ ≤ T ^ 4 := by
          rw [show T ^ 4 = T * T ^ 3 from pow_succ' T 3]
          exact mul_le_mul_of_nonneg_right hTi (by positivity)
    rw [alignmentPeriod_raw_cutoff]
    have hcutoff : (a i + L i) * T + 2 * π * (k i : ℝ) * squareCenter (n i) + 10 ≤
        A * T ^ 4 := by
      calc
        _ ≤ A + 8 * T ^ 3 := by dsimp only [A]; linarith
        _ ≤ A + A * (8 * T ^ 3) :=
          add_le_add le_rfl (le_mul_of_one_le_left (by positivity) hA)
        _ = A * (1 + 8 * T ^ 3) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by linarith)
    have hpos : 0 < (a i + L i) * T + 2 * π * (k i : ℝ) * squareCenter (n i) + 10 := by
      positivity
    have hupper := log_le_log hpos hcutoff
    rw [log_mul (by linarith : A ≠ 0) (by positivity : T ^ 4 ≠ 0), log_pow] at hupper
    simpa only [T, A, add_div, mul_div_assoc, Nat.cast_ofNat] using
      div_le_div_of_nonneg_right hupper hT₀.le

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.alignment_alternation_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.alignment_alternation_tendsto

/-- info: 'LegendreConjecture.OneSidedZeros.alignment_alternation_of_small_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.alignment_alternation_of_small_windows
