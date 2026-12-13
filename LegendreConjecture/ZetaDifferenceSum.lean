module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Tactic.Ring.Basic

/-! The Dirichlet-series identity for the one-sided zeta difference sum. -/

public section

namespace LegendreConjecture.OneSidedZeros

/-- The second-difference sum, with its initial term restored, equals twice the alternating
Dirichlet series for the Riemann zeta function. -/
theorem zeta_difference_sum {s : ℂ} (hs : 1 < s.re) :
    (1 + ∑' k : ℕ, (((2 * (k : ℂ) + 1) ^ (-s)) - 2 * ((2 * (k : ℂ) + 2) ^ (-s)) +
      ((2 * (k : ℂ) + 3) ^ (-s)))) =
      2 * (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s := by
  let f (n : ℕ) : ℂ := ((n : ℂ) + 1) ^ (-s)
  let odd (k : ℕ) := f (2 * k)
  let even (k : ℕ) := f (2 * k + 1)
  have hz : riemannZeta s = ∑' n, f n := by
    simpa only [f, Complex.cpow_neg, one_div] using zeta_eq_tsum_one_div_nat_add_one_cpow hs
  have hf : Summable f := by
    simpa only [f, Nat.cast_add, Nat.cast_one, Complex.cpow_neg, one_div] using
      (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.mpr hs)
  have hOdd : Summable odd :=
    hf.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have hEvenTerm (k : ℕ) : even k = (2 : ℂ) ^ (-s) * f k := by
    have hindex : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    calc
      even k = (↑(2 * (k + 1)) : ℂ) ^ (-s) := by
        rw [← hindex]
        simp only [even, f, Nat.cast_add, Nat.cast_one]
      _ = (2 : ℂ) ^ (-s) * f k := by
        rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
        simp only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, f]
  have hEven : Summable even := by
    change Summable (fun k ↦ even k)
    simpa only [hEvenTerm] using hf.mul_left ((2 : ℂ) ^ (-s))
  have hEvenSum : (∑' k, even k) = (2 : ℂ) ^ (-s) * riemannZeta s := by
    rw [hz]
    simpa only [hEvenTerm] using hf.tsum_mul_left ((2 : ℂ) ^ (-s))
  have hSplit : (∑' k, odd k) + (∑' k, even k) = riemannZeta s := by
    rw [hz]
    exact tsum_even_add_odd (f := f) hOdd hEven
  have hShift : Summable (fun k : ℕ ↦ odd (k + 1)) := (summable_nat_add_iff 1).2 hOdd
  have hOddSum : (∑' k, odd k) = 1 + ∑' k, odd (k + 1) := by
    simpa only [odd, f, mul_zero, Nat.cast_zero, zero_add, Complex.one_cpow] using
      hOdd.tsum_eq_zero_add
  have hShiftTerm (k : ℕ) : odd (k + 1) = (2 * (k : ℂ) + 3) ^ (-s) := by
    simp only [odd, f, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    congr 1
    ring
  have hTerm (k : ℕ) :
      ((2 * (k : ℂ) + 1) ^ (-s)) - 2 * ((2 * (k : ℂ) + 2) ^ (-s)) +
        ((2 * (k : ℂ) + 3) ^ (-s)) = odd k - 2 * even k + odd (k + 1) := by
    rw [hShiftTerm]
    simp only [odd, even, f, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
      add_assoc, one_add_one_eq_two]
  simp only [hTerm]
  have hDoubleEven := hEven.mul_left (2 : ℂ)
  rw [(hOdd.sub hDoubleEven).tsum_add hShift, hOdd.tsum_sub hDoubleEven, hEven.tsum_mul_left]
  calc
    _ = 2 * ((∑' k, odd k) - (∑' k, even k)) := by
      rw [hOddSum]
      ring
    _ = _ := by
      rw [eq_sub_of_add_eq hSplit, hEvenSum]
      ring

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.zeta_difference_sum' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.zeta_difference_sum
