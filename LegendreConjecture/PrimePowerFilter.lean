module

public import LegendreConjecture.OneSidedZeros
import Mathlib.Tactic

/-!
# A sinc filter for proper prime powers between consecutive squares

The half-integer midpoint precludes integer ratios of log offsets at an odd
prime and a distinct positive integer. A squared sinc factor for each proper
prime power kills its own contribution and leaves every prime contribution
positive.
-/

@[expose] public section

noncomputable section

namespace LegendreConjecture.PrimePowerFilter

open OneSidedZeros (squareCenter)
open scoped ArithmeticFunction

/-- The logarithm of an integer relative to the midpoint of the square interval. -/
def logRatio (n m : ℕ) : ℝ :=
  Real.log ((m : ℝ) / squareCenter n)

private def centerNumerator (n : ℕ) : ℕ := 2 * (n * (n + 1)) + 1

private theorem centerNumerator_odd (n : ℕ) : Odd (centerNumerator n) :=
  ⟨n * (n + 1), rfl⟩

private theorem logRatio_eq (n m : ℕ) :
    logRatio n m = Real.log ((2 * m : ℝ) / centerNumerator n) := by
  have hcenter : squareCenter n = (centerNumerator n : ℝ) / 2 := by
    unfold squareCenter centerNumerator
    push_cast
    ring
  rw [logRatio, hcenter, div_div_eq_mul_div, mul_comm (m : ℝ) 2]

private theorem log_two_mul_div_ne_zero {D a : ℕ} (hD : Odd D) (ha : 0 < a) :
    Real.log ((2 * a : ℝ) / D) ≠ 0 := by
  have hDpos : 0 < D := by
    obtain ⟨d, hd⟩ := hD
    omega
  have hpos : (0 : ℝ) < (2 * a : ℝ) / D := by positivity
  intro h
  have heq : (2 * a : ℝ) / D = 1 := by
    rw [← Real.exp_log hpos, h, Real.exp_zero]
  have hcast : (2 * a : ℝ) = D := by
    simpa only [one_mul] using (div_eq_iff (by positivity : (D : ℝ) ≠ 0)).1 heq
  have heq' : 2 * a = D := by exact_mod_cast hcast
  exact (Nat.not_even_iff_odd.2 hD) ⟨a, by omega⟩

private theorem sinc_log_div_log_ne_zero {D p m : ℕ} (hD : Odd D)
    (hp : Odd p) (hp0 : 0 < p) (hm : 0 < m) (hne : m ≠ p) :
    Real.sinc (Real.pi * (Real.log ((2 * p : ℝ) / D) /
      Real.log ((2 * m : ℝ) / D))) ≠ 0 := by
  have hDpos : 0 < D := by
    obtain ⟨d, hd⟩ := hD
    omega
  have hD0 : (D : ℝ) ≠ 0 := by positivity
  let v (a : ℕ) := Real.log ((2 * a : ℝ) / D)
  have hvp : v p ≠ 0 := log_two_mul_div_ne_zero hD hp0
  have hvm : v m ≠ 0 := log_two_mul_div_ne_zero hD hm
  have hexp (a : ℕ) (ha : 0 < a) : Real.exp (v a) = (2 * a : ℝ) / D :=
    Real.exp_log (by positivity)
  change Real.sinc (Real.pi * (v p / v m)) ≠ 0
  have harg := mul_ne_zero Real.pi_ne_zero (div_ne_zero hvp hvm)
  rw [Real.sinc_of_ne_zero harg]
  intro h
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp ((div_eq_zero_iff.mp h).resolve_right harg)
  have hratio : v p / v m = (k : ℝ) :=
    mul_left_cancel₀ Real.pi_ne_zero (hk.symm.trans (mul_comm _ _))
  have hlogs := (div_eq_iff hvm).1 hratio
  cases k with
  | ofNat k =>
    change v p = (k : ℝ) * v m at hlogs
    have hpow : (2 * p : ℝ) / D = ((2 * m : ℝ) / D) ^ k := by
      simpa only [hexp p hp0, Real.exp_nat_mul, hexp m hm] using
        congrArg Real.exp hlogs
    rcases k with _ | _ | k
    · exact hvp (by simpa using hlogs)
    · have heq : (2 * p : ℝ) = 2 * m :=
        (div_left_inj₀ hD0).1 (by simpa only [zero_add, pow_one] using hpow)
      have heq' : 2 * p = 2 * m := by exact_mod_cast heq
      exact hne (by omega)
    · rw [div_pow] at hpow
      have heq : 2 * p * D ^ (k + 2) = (2 * m) ^ (k + 2) * D := by
        exact_mod_cast (div_eq_div_iff hD0 (pow_ne_zero _ hD0)).1 hpow
      have hfour : 4 ∣ (2 * m) ^ (k + 2) * D := by
        refine ⟨m ^ 2 * (2 * m) ^ k * D, ?_⟩
        rw [pow_add]
        ring
      obtain ⟨a, ha⟩ := hp.mul (hD.pow : Odd (D ^ (k + 2)))
      rw [← heq] at hfour
      obtain ⟨b, hb⟩ := hfour
      have htwo : 2 * (p * D ^ (k + 2)) = 4 * b := by
        simpa only [mul_assoc] using hb
      omega
  | negSucc k =>
    rw [show Int.negSucc k = -((k + 1 : ℕ) : ℤ) by
      simp only [Int.negSucc_eq, Nat.cast_add, Nat.cast_one],
      Int.cast_neg, Int.cast_natCast, neg_mul] at hlogs
    have hadd : v p + ((k + 1 : ℕ) : ℝ) * v m = 0 := by
      rw [hlogs, neg_add_cancel]
    have hpow : (2 * p : ℝ) / D * ((2 * m : ℝ) / D) ^ (k + 1) = 1 := by
      simpa only [Real.exp_add, hexp p hp0, Real.exp_nat_mul, hexp m hm, Real.exp_zero]
        using congrArg Real.exp hadd
    rw [div_pow, div_mul_div_comm, ← pow_succ'] at hpow
    have heq : 2 * p * (2 * m) ^ (k + 1) = D ^ (k + 1 + 1) := by
      exact_mod_cast (show (2 * p : ℝ) * (2 * m : ℝ) ^ (k + 1) = (D : ℝ) ^ (k + 1 + 1) by
        simpa only [one_mul] using (div_eq_iff (pow_ne_zero _ hD0)).1 hpow)
    have heven : Even (2 * p * (2 * m) ^ (k + 1)) :=
      ⟨p * (2 * m) ^ (k + 1), by ring⟩
    exact (Nat.not_even_iff_odd.2 hD.pow) (heq ▸ heven)

/-- A sinc factor placed at any distinct positive integer stays nonzero at a prime
in the open square interval with anchor n ≥ 2. -/
theorem sinc_logRatio_div_ne_zero {n p m : ℕ} (hn : 2 ≤ n)
    (hp : p ∈ Finset.Ioo (n ^ 2) ((n + 1) ^ 2)) (hprime : p.Prime)
    (hm : 0 < m) (hne : m ≠ p) :
    Real.sinc (Real.pi * (logRatio n p / logRatio n m)) ≠ 0 := by
  have hp2 : 2 < p :=
    (show 2 ≤ n ^ 2 by nlinarith).trans_lt (Finset.mem_Ioo.1 hp).1
  rw [logRatio_eq, logRatio_eq]
  exact sinc_log_div_log_ne_zero (centerNumerator_odd n)
    (hprime.odd_of_ne_two hp2.ne') hprime.pos hm hne

/-- Proper prime powers strictly between n² and (n + 1)². -/
def properPrimePowers (n : ℕ) : Finset ℕ :=
  (Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter (fun m ↦ ¬ m.Prime ∧ IsPrimePow m)

/-- A squared sinc factor for each proper prime power in the open square interval. -/
def notch (n m : ℕ) : ℝ :=
  ∏ j ∈ properPrimePowers n, Real.sinc (Real.pi * (logRatio n m / logRatio n j)) ^ 2

theorem notch_nonneg (n m : ℕ) : 0 ≤ notch n m :=
  Finset.prod_nonneg fun _ _ ↦ sq_nonneg _

theorem notch_eq_zero_of_mem_properPrimePowers {n m : ℕ}
    (hm : m ∈ properPrimePowers n) : notch n m = 0 := by
  have hm0 : 0 < m := (Nat.zero_le _).trans_lt (Finset.mem_Ioo.1 (Finset.mem_filter.1 hm).1).1
  have hv : logRatio n m ≠ 0 := by
    rw [logRatio_eq]
    exact log_two_mul_div_ne_zero (centerNumerator_odd n) hm0
  exact Finset.prod_eq_zero hm (by
    simp [div_self hv, Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi])

theorem notch_pos_of_prime {n p : ℕ} (hn : 2 ≤ n)
    (hp : p ∈ Finset.Ioo (n ^ 2) ((n + 1) ^ 2)) (hprime : p.Prime) :
    0 < notch n p := by
  apply Finset.prod_pos
  intro j hj
  obtain ⟨hjI, hjnp, _⟩ := Finset.mem_filter.1 hj
  have hj0 : 0 < j := (Nat.zero_le _).trans_lt (Finset.mem_Ioo.1 hjI).1
  exact sq_pos_of_ne_zero (sinc_logRatio_div_ne_zero hn hp hprime hj0
    (fun h ↦ hjnp (h ▸ hprime)))

/-- For weights positive on the open square interval, the filtered von Mangoldt
sum is positive exactly when the interval contains a prime. -/
theorem weighted_sum_pos_iff_exists_prime {n : ℕ} (hn : 2 ≤ n) (W : ℕ → ℝ)
    (hW : ∀ m ∈ Finset.Ioo (n ^ 2) ((n + 1) ^ 2), 0 < W m) :
    (0 < ∑ m ∈ Finset.Ioo (n ^ 2) ((n + 1) ^ 2), W m * Λ m * notch n m) ↔
      ∃ p ∈ Finset.Ioo (n ^ 2) ((n + 1) ^ 2), p.Prime := by
  rw [Finset.sum_pos_iff_of_nonneg (fun m hm ↦
    mul_nonneg (mul_nonneg (hW m hm).le ArithmeticFunction.vonMangoldt_nonneg)
      (notch_nonneg n m))]
  refine ⟨?_, ?_⟩
  · rintro ⟨m, hm, hpos⟩
    refine ⟨m, hm, ?_⟩
    by_contra hnp
    by_cases hpow : IsPrimePow m
    · have hz := notch_eq_zero_of_mem_properPrimePowers
        (Finset.mem_filter.2 ⟨hm, hnp, hpow⟩)
      simp [hz] at hpos
    · simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hpow] at hpos
  · rintro ⟨p, hp, hprime⟩
    exact ⟨p, hp, mul_pos (mul_pos (hW p hp)
      (ArithmeticFunction.vonMangoldt_pos_iff.2 hprime.isPrimePow))
      (notch_pos_of_prime hn hp hprime)⟩

end LegendreConjecture.PrimePowerFilter

/-- info: 'LegendreConjecture.PrimePowerFilter.sinc_logRatio_div_ne_zero' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.PrimePowerFilter.sinc_logRatio_div_ne_zero

/-- info: 'LegendreConjecture.PrimePowerFilter.notch_nonneg' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.PrimePowerFilter.notch_nonneg

/-- info: 'LegendreConjecture.PrimePowerFilter.notch_eq_zero_of_mem_properPrimePowers' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.PrimePowerFilter.notch_eq_zero_of_mem_properPrimePowers

/-- info: 'LegendreConjecture.PrimePowerFilter.notch_pos_of_prime' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.PrimePowerFilter.notch_pos_of_prime

/-- info: 'LegendreConjecture.PrimePowerFilter.weighted_sum_pos_iff_exists_prime' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.PrimePowerFilter.weighted_sum_pos_iff_exists_prime
