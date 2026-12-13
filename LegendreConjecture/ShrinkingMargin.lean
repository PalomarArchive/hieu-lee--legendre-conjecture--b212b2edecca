module

public import LegendreConjecture.SquareExplicitFormula
public import LegendreConjecture.IntervalPowers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A prime-free interval can fall below the threshold by at most a logarithmic
multiple of the reciprocal anchor when there are at most two proper prime powers. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter Real Finset PrimePowerFilter

private theorem proper_mass {n : ℕ} (hc : (properPrimePowers n).card ≤ 2) :
    (∑ m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n) with ¬ m.Prime,
      ArithmeticFunction.vonMangoldt m) ≤ 4 * log ((n : ℝ) + 1) := by
  let I := (Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter fun m ↦ ¬ m.Prime
  have hI : I.filter IsPrimePow ⊆ properPrimePowers n := by
    intro m hm
    obtain ⟨hmI,hpow⟩ := mem_filter.mp hm
    obtain ⟨hm',hpr⟩ := mem_filter.mp hmI
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hm'
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨hlo,by nlinarith⟩, hpr,hpow⟩
  have hl : 0 ≤ log ((n : ℝ) + 1) := log_nonneg (by simp)
  calc
    _ = ∑ m ∈ I.filter IsPrimePow, ArithmeticFunction.vonMangoldt m := by
      refine (sum_subset (filter_subset _ _) ?_).symm
      intro m hm hnot
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
        (fun h ↦ hnot (mem_filter.mpr ⟨hm,h⟩))
    _ ≤ ∑ _ ∈ I.filter IsPrimePow, 2 * log ((n : ℝ) + 1) := by
      apply sum_le_sum
      intro m hm
      obtain ⟨ha,hb⟩ := mem_Ioo.mp (mem_filter.mp (hI hm)).1
      have hm0 : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hb' : (m : ℝ) < ((n : ℝ) + 1)^2 := by exact_mod_cast hb
      apply ArithmeticFunction.vonMangoldt_le_log.trans
      simpa only [log_pow, Nat.cast_ofNat] using log_le_log hm0 hb'.le
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hcard : ((I.filter IsPrimePow).card : ℝ) ≤ 2 := by
        exact_mod_cast (card_le_card hI).trans hc
      linarith only [mul_le_mul_of_nonneg_right hcard hl]

theorem empty_average_margin (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 4 ≤ n → (properPrimePowers n).card ≤ 2 →
      emptyInterval n → (1 / 2 - cutoffAverage n) * n ≤ K * log ((n : ℝ) + 1) := by
  obtain ⟨η,hη⟩ := exists_smoothBump
  obtain ⟨A,hA,h⟩ := window_sharp_smooth_error hη
  refine ⟨2 + π * A, by positivity, ?_⟩
  intro n hn hc he
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hf := localExplicitFormula_of_rh rh hη hn
  have herr (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (2 * π)) :
      weight t * (1 - primeSignal η n t - 2 * zeroSignal n t) ≤
        A * log ((n : ℝ) + 1) / n := by
    obtain ⟨hw,hw1,hwt⟩ := weight_bounds ht.1
    have hb := h n hn t ht _ hw hw1 hwt
    rw [smoothResidual_eq_zero hη hf ht, sub_zero, sharpResidual_eq η n ht.2] at hb
    exact ((mul_le_mul_of_nonneg_left (le_abs_self _) hw).trans hb).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (log_le_log hn0 (by linarith)) hA.le) hn0.le)
  have hb := cutoffAverage_prime_mass (by omega : 1 ≤ n) hη.toBumpBounds (proper_mass hc) herr
  rw [he.primes_eq_empty, sum_empty, zero_div, add_zero] at hb
  field_simp at hb
  linarith only [hb]

/-- A saving that tends to zero can suffice. -/
theorem eventually_legendre_of_growing_margin (rh : RiemannHypothesis)
    (hc : ∀ᶠ n : ℕ in atTop, (properPrimePowers n).card ≤ 2)
    (hz : Tendsto (fun n : ℕ ↦ (1 / 2 - cutoffAverage n) * n / log ((n : ℝ) + 1))
      atTop atTop) : EventuallyLegendre := by
  obtain ⟨K,_,h⟩ := empty_average_margin rh
  filter_upwards [eventually_ge_atTop (4 : ℕ),hc,hz.eventually (eventually_gt_atTop K)]
    with n hn hcard hlarge
  by_contra he
  have hl : 0 < log ((n : ℝ) + 1) := log_pos (by
    have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith)
  exact ((lt_div_iff₀ hl).mp hlarge).not_ge (h n hn hcard he)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.empty_average_margin' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.empty_average_margin

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_legendre_of_growing_margin' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_legendre_of_growing_margin
