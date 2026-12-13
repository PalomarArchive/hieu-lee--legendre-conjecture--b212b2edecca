module

public import LegendreConjecture.GuinandWeil
public import LegendreConjecture.ExceptionalTransfer
import LegendreConjecture.SquareResidueSum
import LegendreConjecture.SquareTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply the positive-axis formula to the translated test at a square center. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter Real Finset

theorem localExplicitFormula_of_rh (rh : RiemannHypothesis) {η : ℝ → ℝ}
    (hη : SmoothBump η) {n : ℕ} (hn : 4 ≤ n) : LocalExplicitFormula η n := by
  intro t ht
  have hs := guinand_weil (squareTest_smooth hη n t) (squareTest_compact hη n t)
    (squareTest_positive_axis hη hn t)
  rw [squareTest_prime_sum hη n t] at hs
  linarith only [hs.unique (square_residue_sum rh hη hn ht.1)]

open scoped Classical in
theorem empty_count_of_rh (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      (((Ico N (2 * N)).filter emptyInterval).card : ℝ) ≤ K * (log N)^2 := by
  obtain ⟨η,hη⟩ := exists_smoothBump
  exact empty_count_of_local_formula hη
    ((eventually_ge_atTop 4).mono fun _ hn ↦ localExplicitFormula_of_rh rh hη hn)

/-- If the average avoids 1/2, the interval must contain substantial prime mass.
This is a stronger target than existence of one prime. -/
theorem prime_mass_of_rh (rh : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (1 - ε - 2 * cutoffAverage n) * n <
      (primesBetweenSquares n).card * log ((n : ℝ) + 1) * 2 := by
  obtain ⟨η,hη⟩ := exists_smoothBump
  filter_upwards [eventually_prime_mass hη hε, eventually_ge_atTop (4 : ℕ)] with n hm hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h := hm fun t ht ↦ by
    rw [smoothResidual_eq_zero hη (localExplicitFormula_of_rh rh hη hn) ht, mul_zero]
    exact div_nonneg hε.le (by norm_num)
  refine lt_of_lt_of_le ((lt_div_iff₀ hn0).mp (sub_lt_iff_lt_add'.mpr h)) ?_
  calc
    _ ≤ ∑ _ ∈ primesBetweenSquares n, 2 * log ((n : ℝ) + 1) := by
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨hmem,hp'⟩ := mem_primesBetweenSquares.mp hp
      have hu : (p : ℝ) < ((n : ℝ) + 1)^2 := by exact_mod_cast hmem.2
      simpa only [log_pow, Nat.cast_ofNat] using
        log_le_log (Nat.cast_pos.mpr hp'.pos) hu.le
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

open scoped Classical in
/-- Under RH, all but O_δ(log² N) anchors in a dyadic block have more than
(1-δ)n/(2 log(n+1)) primes. -/
theorem sparse_low_count_of_rh (rh : RiemannHypothesis) {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      (((Ico N (2 * N)).filter fun n ↦
        (primesBetweenSquares n).card * log ((n : ℝ) + 1) * 2 ≤ (1 - δ) * n).card : ℝ) ≤
          K * (log N)^2 := by
  obtain ⟨K,hK,h⟩ := average_exception_count (show 0 < δ / 4 by positivity)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (prime_mass_of_rh rh (show 0 < δ / 2 by positivity))
  refine ⟨K,hK,?_⟩
  filter_upwards [h, eventually_ge_atTop N₀] with N hcount hn
  apply hcount _ (filter_subset _ _)
  intro n hm
  obtain ⟨hmem,hlow⟩ := mem_filter.mp hm
  have hlt := (hN₀ n (hn.trans (mem_Ico.mp hmem).1)).trans_le hlow
  have hq := lt_of_mul_lt_mul_right hlt (Nat.cast_nonneg n)
  exact le_trans (by linarith only [hq] : δ / 4 ≤ cutoffAverage n) (le_abs_self _)

/-- Under RH only one signed average per anchor remains to be controlled. -/
theorem eventually_legendre_of_rh_average (rh : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ᶠ n : ℕ in atTop, cutoffAverage n ≤ 1 / 2 - ε) : EventuallyLegendre := by
  obtain ⟨η,hη⟩ := exists_smoothBump
  refine eventually_legendre_of_cutoffAverage hη hε ?_ hz
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn
  intro t ht
  rw [smoothResidual_eq_zero hη (localExplicitFormula_of_rh rh hη hn) ht, mul_zero]
  exact div_nonneg hε.le (by norm_num)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.localExplicitFormula_of_rh' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.localExplicitFormula_of_rh

/-- info: 'LegendreConjecture.OneSidedZeros.empty_count_of_rh' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.empty_count_of_rh

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_legendre_of_rh_average' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_legendre_of_rh_average

/-- info: 'LegendreConjecture.OneSidedZeros.sparse_low_count_of_rh' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.sparse_low_count_of_rh
