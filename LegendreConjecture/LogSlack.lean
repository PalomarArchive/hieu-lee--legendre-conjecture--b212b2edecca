module

public import LegendreConjecture.BroadMass
import LegendreConjecture.LinearOffset
import LegendreConjecture.LocalPowers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A logarithmic window around a square center supplies primes between consecutive real
powers of every fixed exponent greater than two. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter Finset Real

/-- On the Riemann hypothesis, every sufficiently large square center has a prime within
a constant times the base times its logarithm. -/
theorem eventually_prime_near_square_of_rh (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∃ p : ℕ,
      p.Prime ∧ |(p : ℝ) - squareCenter n| ≤ K * n * log n := by
  classical
  obtain ⟨η, hη⟩ := exists_smoothBump
  obtain ⟨D, hD, hmass⟩ := broad_mass rh hη
  refine ⟨8 * D, by positivity, ?_⟩
  filter_upwards [hmass, eventually_log_power_le 1 (show 0 < 800 * D by positivity),
    eventually_log_power_le 2 (by norm_num : (0 : ℝ) < 32000)] with n hmass hwidth hlog
  let H := D * log n
  let S := (primeTerms n).filter (fun m ↦ |logOffset n m| ≤ H)
  obtain ⟨hH, hmass⟩ := hmass
  change 1000000 ≤ H at hH
  change H / 2 ≤ ∑ m ∈ S, primeWeight η n m at hmass
  have hH0 : 0 < H := by linarith only [hH]
  simp only [pow_one] at hwidth
  have hn : 100 * (8 * H) ≤ (n : ℝ) := by dsimp [H]; linarith only [hwidth]
  have hn0 : 0 < (n : ℝ) := by linarith only [hn, hH0]
  have hdist (m : ℕ) (hm : m ∈ S) : |(m : ℝ) - squareCenter n| ≤ (8 * H) * n := by
    obtain ⟨hm, hoff⟩ := mem_filter.mp hm
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hlin := (linear_offset_control hm1 (show 2 ≤ 8 * H by linarith only [hH]) hn).1
      (by linarith only [hoff])
    rwa [linearOffset, abs_div, abs_of_pos hn0, div_le_iff₀ hn0] at hlin
  by_contra! h
  have hnonprime (m : ℕ) (hm : m ∈ S) : ¬ m.Prime ∧
      |(m : ℝ) - squareCenter n| ≤ (8 * H) * n := by
    have hd := hdist m hm
    refine ⟨fun hp ↦ (h m hp).not_ge ?_, hd⟩
    exact hd.trans_eq (by dsimp [H]; ring)
  have hu := local_nonprime_weight hη.toBumpBounds (by linarith only [hH]) hn S hnonprime
  have hsmall : 8000 * (log (n : ℝ))^2 / n ≤ 1 / 4 :=
    (div_le_iff₀ hn0).2 (by linarith only [hlog])
  have hupper : 1000 * (8 * H) * (log (n : ℝ))^2 / n ≤ H / 4 := calc
    _ = (8000 * (log (n : ℝ))^2 / n) * H := by ring
    _ ≤ _ := by simpa only [div_eq_mul_inv, one_mul, mul_comm] using
      mul_le_mul_of_nonneg_right hsmall hH0.le
  linarith only [hmass.trans (hu.trans hupper), hH0]

/-- On the Riemann hypothesis, every sufficiently large square is followed by a prime
before the square whose base is larger by the ceiling of a constant times its logarithm. -/
theorem eventually_prime_in_square_run_of_rh (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∃ p : ℕ,
      p.Prime ∧ n ^ 2 < p ∧ p < (n + ⌈K * log n⌉₊) ^ 2 := by
  obtain ⟨C, hC, hprime⟩ := eventually_prime_near_square_of_rh rh
  let A := 2 * C + 2
  have hA : 2 ≤ A := by dsimp [A]; linarith
  let k (n : ℕ) := ⌈A * log n⌉₊
  have hshift : Tendsto (fun n ↦ n + k n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_right n (k n)) tendsto_id
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ log (n : ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  refine ⟨3 * A, by linarith only [hA], ?_⟩
  filter_upwards [hshift.eventually hprime, hlog, eventually_ge_atTop (2 : ℕ),
    eventually_log_power_le 1 (show 0 < 2 * A by linarith only [hA])]
    with n hprime hlog hn hwidth
  simp only [pow_one] at hwidth
  let j := n + k n
  obtain ⟨p, hp, hd⟩ := hprime
  change |(p : ℝ) - squareCenter j| ≤ C * j * log j at hd
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hj : (j : ℝ) = n + (k n : ℝ) := Nat.cast_add _ _
  have hAl : 2 ≤ A * log (n : ℝ) := by
    exact hA.trans (le_mul_of_one_le_right (by linarith only [hA]) hlog)
  have hk : A * log (n : ℝ) ≤ (k n : ℝ) := Nat.le_ceil _
  have hk' : (k n : ℝ) < A * log (n : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by linarith only [hAl])
  have hj2 : (j : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [hj]
    nlinarith only [hk', hwidth, hAl, mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith only [hn'])
      (show 0 ≤ (n : ℝ) by positivity)]
  have hj1 : 1 ≤ (j : ℝ) := by linarith only [hj, hn', hk, hAl]
  have hj0 : 0 < (j : ℝ) := by linarith only [hj1]
  have hlogj : log (j : ℝ) ≤ 2 * log (n : ℝ) := by
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log hj0 hj2
  have hr : C * log (j : ℝ) + 2 ≤ (k n : ℝ) := calc
    _ ≤ C * (2 * log (n : ℝ)) + 2 := add_le_add (mul_le_mul_of_nonneg_left hlogj hC.le) le_rfl
    _ ≤ A * log (n : ℝ) := by dsimp [A]; linarith only [hlog]
    _ ≤ _ := hk
  have hprod := mul_le_mul_of_nonneg_right hr hj0.le
  rw [abs_le, squareCenter] at hd
  have hk0 : 0 < (k n : ℝ) := by linarith only [hk, hAl]
  have hleft : (n : ℝ)^2 < p := by
    rw [hj] at hd hprod
    nlinarith only [hd.1, hprod, mul_pos hk0 (show 0 < (n : ℝ) by linarith only [hn']),
      hj0, hj]
  have hright : (p : ℝ) < ((j : ℝ) + k n)^2 := by
    nlinarith only [hd.2, hprod, mul_pos hk0 hj0, sq_nonneg (k n : ℝ), hj1]
  have hceil : (j : ℝ) + k n ≤ n + (⌈(3 * A) * log (n : ℝ)⌉₊ : ℝ) := by
    rw [hj]
    linarith only [hk', hAl, Nat.le_ceil ((3 * A) * log (n : ℝ))]
  have hu := hright.trans_le (pow_le_pow_left₀ (by positivity) hceil 2)
  exact ⟨p, hp, by exact_mod_cast hleft, by exact_mod_cast hu⟩

/-- On the Riemann hypothesis, every sufficiently large real base has a prime strictly
between its power of fixed exponent greater than two and the same power of the next base. -/
theorem eventually_prime_between_real_powers_of_rh (rh : RiemannHypothesis)
    {α : ℝ} (hα : 2 < α) : ∀ᶠ x : ℝ in atTop, ∃ p : ℕ,
      p.Prime ∧ x ^ α < p ∧ (p : ℝ) < (x + 1) ^ α := by
  obtain ⟨K, hK, hprime⟩ := eventually_prime_in_square_run_of_rh rh
  let β := α / 2
  have hβ : 1 < β := by dsimp [β]; linarith
  let n (x : ℝ) := ⌈x ^ β⌉₊
  have hn : Tendsto n atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_rpow_atTop (by linarith only [hβ]))
  let C := K * (β + 1) + 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hbound := (isLittleO_log_rpow_atTop (show 0 < β - 1 by linarith only [hβ])).def
    (show 0 < C⁻¹ by positivity)
  filter_upwards [hn.eventually hprime, hbound, eventually_ge_atTop (2 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with x hprime hbound hx hlog
  obtain ⟨p, hp, hlo, hhi⟩ := hprime
  have hx0 : 0 < x := by linarith only [hx]
  have hx1 : 0 < x + 1 := by positivity
  have hy : 1 ≤ x ^ β := one_le_rpow (by linarith only [hx]) (by linarith only [hβ])
  have hceil : x ^ β ≤ (n x : ℝ) := Nat.le_ceil _
  have hceil' : (n x : ℝ) < x ^ β + 1 := Nat.ceil_lt_add_one (by positivity)
  have hlogn : log (n x : ℝ) ≤ (β + 1) * log x := by
    rw [← log_rpow hx0, rpow_add_one hx0.ne']
    apply log_le_log (by linarith only [hceil, hy])
    nlinarith only [hceil', hy, mul_nonneg (show 0 ≤ x - 2 by linarith only [hx])
      (show 0 ≤ x ^ β by positivity)]
  have hlogbound : C * log x ≤ x ^ (β - 1) := by
    rw [Real.norm_of_nonneg (by linarith only [hlog]),
      Real.norm_of_nonneg (by positivity)] at hbound
    exact (le_inv_mul_iff₀ hC).mp hbound
  have hgap : x ^ β + x ^ (β - 1) ≤ (x + 1) ^ β := by
    have hmono := Real.rpow_le_rpow hx0.le (show x ≤ x + 1 by linarith)
      (show 0 ≤ β - 1 by linarith only [hβ])
    rw [show x ^ β = x ^ (β - 1) * x by rw [← rpow_add_one hx0.ne', sub_add_cancel],
      show (x + 1) ^ β = (x + 1) ^ (β - 1) * (x + 1) by
        rw [← rpow_add_one hx1.ne', sub_add_cancel]]
    linarith only [mul_le_mul_of_nonneg_right hmono hx1.le]
  have hrun : (n x : ℝ) + (⌈K * log (n x : ℝ)⌉₊ : ℝ) ≤ (x + 1) ^ β := by
    have hshift := Nat.ceil_lt_add_one
      (mul_nonneg hK.le (log_natCast_nonneg (n x)))
    have hmul := mul_le_mul_of_nonneg_left hlogn hK.le
    have hslack : (n x : ℝ) + (⌈K * log (n x : ℝ)⌉₊ : ℝ) ≤ x ^ β + C * log x := by
      dsimp [C]
      linarith only [hceil', hshift, hmul, hlog]
    exact hslack.trans ((add_le_add le_rfl hlogbound).trans hgap)
  have hsquare (y : ℝ) (hy : 0 ≤ y) : (y ^ β)^2 = y ^ α := by
    rw [← rpow_two, ← rpow_mul hy, show β * 2 = α by dsimp [β]; ring]
  have hlo' : (n x : ℝ)^2 < p := by exact_mod_cast hlo
  have hhi' : (p : ℝ) < ((n x : ℝ) + (⌈K * log (n x : ℝ)⌉₊ : ℝ))^2 := by
    exact_mod_cast hhi
  rw [← hsquare x hx0.le, ← hsquare (x + 1) hx1.le]
  exact ⟨p, hp, (pow_le_pow_left₀ (by positivity) hceil 2).trans_lt hlo',
    hhi'.trans_le (pow_le_pow_left₀ (by positivity) hrun 2)⟩

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_prime_near_square_of_rh' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_prime_near_square_of_rh

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_prime_in_square_run_of_rh' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_prime_in_square_run_of_rh

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_prime_between_real_powers_of_rh' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_prime_between_real_powers_of_rh
