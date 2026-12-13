module

public import LegendreConjecture.CutoffMoment
public import LegendreConjecture.FrequencyMass
public import LegendreConjecture.ShellEnergy

import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform prime-side estimates independent of the window's location. -/

@[expose] public section

namespace LegendreConjecture.OneSidedZeros

open Real Filter Finset MeasureTheory

/-- Only size and support are used for the sieve estimates. -/
structure BumpBounds (η : ℝ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ η x
  le_one : ∀ x, η x ≤ 1
  support : ∀ x, 1 ≤ |x| → η x = 0

theorem BumpBounds.weight_nonneg {η : ℝ → ℝ} (h : BumpBounds η) (n m : ℕ) :
    0 ≤ primeWeight η n m :=
  div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (h.nonneg _)) (sqrt_nonneg _)

/-- The bounds needed at one anchor, uniformly in the tent width and center. -/
structure WindowEstimates (η : ℝ → ℝ) (n : ℕ) : Prop where
  interior : (∑ m ∈ (primeTerms n).filter (fun m ↦ |logOffset n m| ≤ 1),
    primeWeight η n m) ≤ 2 * 2000
  exterior : (∑ m ∈ exteriorPrimeTerms n, primeWeight η n m / logOffset n m ^ 2) ≤ 4 * 2000
  rows : ∀ a L R : ℝ, 1 ≤ R → R ^ 2 ≤ n → R ≤ L →
    movingWindowTentRows η n a L (40 * 2000 / R)

theorem eventually_window_estimates :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ → ℝ, BumpBounds η → WindowEstimates η n := by
  filter_upwards [eventually_frequency_mass, eventually_ge_atTop (1 : ℕ)] with n h hn
  intro η hη
  have hp : ∀ m ∈ primeTerms n, 1 ≤ m := fun _ hm ↦ (mem_Icc.mp hm).1
  have he : ∀ m ∈ exteriorPrimeTerms n, 1 ≤ m :=
    fun m hm ↦ hp m (mem_filter.mp hm).1
  have hu : (1 : ℝ) ^ 2 ≤ n := by simpa using (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  have hbin := h η hη.le_one hη.support
  have hb : ∀ m ∈ exteriorPrimeTerms n, 0 ≤ primeWeight η n m :=
    fun m _ ↦ hη.weight_nonneg n m
  constructor
  · let I := (primeTerms n).filter (fun m ↦ |logOffset n m| ≤ 1)
    let b := primeWeight η n
    have hunit := hbin (primeTerms n) hp 1 le_rfl hu
    have hleft : (∑ m ∈ I with logOffset n m ≤ 0, b m) ≤ 2000 := by
      have hl := hunit (-1)
      norm_num at hl
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ ↦ hη.weight_nonneg n m)) hl
      intro m hm
      obtain ⟨hi, hm'⟩ := mem_filter.mp hm
      obtain ⟨hp', hu'⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hp', (abs_le.mp hu').1, hm'⟩
    have hright : (∑ m ∈ I with ¬ logOffset n m ≤ 0, b m) ≤ 2000 := by
      have hr := hunit 0
      norm_num at hr
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ ↦ hη.weight_nonneg n m)) hr
      intro m hm
      obtain ⟨hi, hm'⟩ := mem_filter.mp hm
      obtain ⟨hp', hu'⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hp', (lt_of_not_ge hm').le, (abs_le.mp hu').2⟩
    change (∑ m ∈ I, b m) ≤ _
    rw [← sum_filter_add_sum_filter_not I (fun m ↦ logOffset n m ≤ 0), two_mul]
    exact add_le_add hleft hright
  · apply exterior_mass_of_bins _ _ _ hb (by norm_num : (0 : ℝ) ≤ 2000)
    · simpa only [div_one] using hbin (exteriorPrimeTerms n) he 1 le_rfl hu
    · exact fun _ hm ↦ (mem_filter.mp hm).2
  · intro a L R hR hr hL
    exact tent_rows_of_bins _ _ _ hb hR (by norm_num : (0 : ℝ) ≤ 2000)
      (hbin (exteriorPrimeTerms n) he R hR hr) a L hL

/-- Relative mean square of the exterior sine polynomial is O(1/R) for every
1 ≤ R ≤ min(L, √n), with an absolute constant independent of the starting height. -/
theorem WindowEstimates.sine_energy {η : ℝ → ℝ} {n : ℕ} (h : WindowEstimates η n)
    (hη : BumpBounds η) (a L R : ℝ) (hR : 1 ≤ R) (hr : R ^ 2 ≤ n) (hL : R ≤ L) :
    (∫ t in a..a + L, (∑ m ∈ exteriorPrimeTerms n,
      primeWeight η n m * sin (t * logOffset n m) / logOffset n m) ^ 2) ≤
      L * (40 * 2000 / R) * (4 * 2000) := by
  have hr' : 0 < R := by linarith
  have hl := hr'.trans_le hL
  exact (sine_window_second_moment_le_of_tent_rows _ _ _ a L _ hl
    (fun m _ ↦ hη.weight_nonneg n m) (h.rows a L R hR hr hL)).trans
      (mul_le_mul_of_nonneg_left h.exterior (by positivity))

/-- A bounded two-sided explicit-formula error suffices for the fixed cutoff moment.
The bound is independent of the anchor and of the choice of bump. -/
theorem eventually_cutoff_moment :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ → ℝ, BumpBounds η →
      (∀ t ∈ window, |1 - primeSignal η n t - 2 * zeroSignal n t| ≤ 1) →
        (∫ t in window, zeroSignal n t ^ 2) ≤ 10000 * 2000 ^ 2 := by
  filter_upwards [eventually_window_estimates, eventually_ge_atTop (1 : ℕ)] with n h hn
  intro η hη herr
  have hw := h η hη
  refine cutoff_moment_le (B := 2000) (by norm_num) hη.nonneg hw.interior ?_ herr
  have he := hw.sine_energy hη (1 / 2) (2 * π - 1 / 2) 1 le_rfl
    (by simpa using (show (1 : ℝ) ≤ n by exact_mod_cast hn)) (by linarith [pi_gt_three])
  rw [add_sub_cancel] at he
  exact he.trans (by linarith [pi_lt_four])

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_window_estimates' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_window_estimates

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_cutoff_moment' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_cutoff_moment
