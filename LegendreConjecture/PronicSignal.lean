module

public import LegendreConjecture.OneSidedZeros
public import LegendreConjecture.PronicPowerDistance

public section

namespace LegendreConjecture.OneSidedZeros

open Real
open ArithmeticFunction (vonMangoldt_nonneg vonMangoldt_ne_zero_iff)
open scoped ArithmeticFunction

private theorem abs_sub_div_le_abs_log_sub {x y B : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxB : x ≤ B) (hyB : y ≤ B) :
    |x - y| / B ≤ |log x - log y| := by
  have ordered {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbB : b ≤ B) :
      (b - a) / B ≤ log b - log a := by
    have hb := ha.trans_le hab
    have hlog := log_le_sub_one_of_pos (div_pos ha hb)
    rw [log_div ha.ne' hb.ne'] at hlog
    calc
      _ ≤ (b - a) / b := div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hb hbB
      _ = 1 - a / b := by rw [sub_div, div_self hb.ne']
      _ ≤ _ := by linarith only [hlog]
  rcases le_total y x with hyx | hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx), abs_of_nonneg (sub_nonneg.mpr (log_le_log hy hyx))]
    exact ordered hy hyx hxB
  · rw [abs_sub_comm x y, abs_sub_comm (log x) (log y)]
    rw [abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg (sub_nonneg.mpr (log_le_log hx hxy))]
    exact ordered hx hxy hyB

private theorem pronic_log_separation {K n m D : ℕ} (habc : AbcNineEighths K)
    (hn : 1 ≤ n) (hD : K * 2 ^ 9 * 3 ^ 9 * D ^ 9 ≤ 2 * n)
    (hm : m ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2)) (hpow : IsPrimePow m) (hnp : ¬ m.Prime) :
    (D : ℝ) / 4 ≤ sqrt m * |logOffset n m| := by
  have hd : D ≤ Nat.dist (2 * m) (2 * n * (n + 1) + 1) := by
    by_contra! h
    have hbound := pronic_le_abc_nonprime_prime_power_distance habc hn hpow hnp hm.1 hm.2
    exact (Nat.not_succ_le_self (2 * n)) (hbound.trans
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le 9)).trans hD))
  have hdist : (D : ℝ) ≤ 2 * |(m : ℝ) - squareCenter n| := by
    calc
      _ ≤ (Nat.dist (2 * m) (2 * n * (n + 1) + 1) : ℝ) := by exact_mod_cast hd
      _ = _ := by
        rw [Nat.dist_eq_max_sub_min, Nat.cast_sub (min_le_max), Nat.cast_max, Nat.cast_min,
          max_sub_min_eq_abs]
        push_cast
        rw [abs_sub_comm (2 * (n : ℝ) * (n + 1) + 1) (2 * m),
          show 2 * (m : ℝ) - (2 * n * (n + 1) + 1) = 2 * ((m : ℝ) - squareCenter n) by
          unfold squareCenter
          ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  let B : ℝ := ((n : ℝ) + 1) ^ 2
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt hm.1)
  have hB : 0 < B := by dsimp [B]; positivity
  have hc : 0 < squareCenter n := by unfold squareCenter; positivity
  have hmB : (m : ℝ) ≤ B := by dsimp [B]; exact_mod_cast hm.2.le
  have hcB : squareCenter n ≤ B := by dsimp [squareCenter, B]; nlinarith only [hnR]
  have hlog : (D : ℝ) / 2 / B ≤ |log m - log (squareCenter n)| :=
    (div_le_div_of_nonneg_right (show (D : ℝ) / 2 ≤ |(m : ℝ) - squareCenter n| by
      linarith only [hdist]) hB.le).trans (abs_sub_div_le_abs_log_sub hmR hc hmB hcB)
  have hsqrt : (n : ℝ) ≤ sqrt m := le_sqrt_of_sq_le (by exact_mod_cast hm.1.le)
  have hr : B ≤ 2 * ((n : ℝ) * ((n : ℝ) + 2)) := by
    dsimp [B]
    nlinarith only [hnR, sq_nonneg (n : ℝ)]
  calc
    _ ≤ (n : ℝ) * ((n : ℝ) + 2) * ((D : ℝ) / 2 / B) := by
      rw [← mul_div_assoc, le_div_iff₀ hB]
      nlinarith only [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) D)]
    _ ≤ sqrt m * ((n : ℝ) + 2) * |log m - log (squareCenter n)| :=
      mul_le_mul (mul_le_mul_of_nonneg_right hsqrt (by positivity)) hlog (by positivity)
        (by positivity)
    _ = _ := by
      rw [logOffset, height, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 2), mul_assoc]

/-- On a prime-free square interval, abc separation bounds the interior signal at every cutoff. -/
theorem abs_interior_prime_signal_le_of_abc {K n D : ℕ} {η : ℝ → ℝ}
    (habc : AbcNineEighths K) (hn : 1 ≤ n) (hDpos : 0 < D)
    (hD : K * 2 ^ 9 * 3 ^ 9 * D ^ 9 ≤ 2 * n)
    (hη : ∀ x, 0 ≤ η x) (hη' : ∀ x, η x ≤ 1) (hempty : emptyInterval n) (t : ℝ) :
    |∑ m ∈ (primeTerms n).filter (fun m ↦ |logOffset n m| ≤ 1),
      primeWeight η n m * kernel (logOffset n m) t| ≤ 4 * squarePrimePowerBudget n / D := by
  let S := (primeTerms n).filter (fun m ↦ |logOffset n m| ≤ 1)
  let I := (Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter (fun m ↦ ¬ m.Prime)
  have hinterior (m : ℕ) (hm : m ∈ S) : m ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2) := by
    obtain ⟨ht, hl⟩ := Finset.mem_filter.mp hm
    exact mem_square_interval_of_logOffset hn (Finset.mem_Icc.mp ht).1 hl
  have hnonprime (m : ℕ) (hm : m ∈ S) : ¬ m.Prime := fun hp ↦
    hempty ⟨m, hinterior m hm, hp⟩
  have hSI : S ⊆ I := by
    intro m hm
    obtain ⟨hlow, hhigh⟩ := hinterior m hm
    have htop : m ≤ n ^ 2 + 2 * n := by
      rw [show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring] at hhigh
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlow, htop⟩, hnonprime m hm⟩
  have hDR : (0 : ℝ) < D := by exact_mod_cast hDpos
  have hterm (m : ℕ) (hm : m ∈ S) :
      |primeWeight η n m * kernel (logOffset n m) t| ≤ 4 * Λ m / D := by
    have hΛ : 0 ≤ Λ m := vonMangoldt_nonneg
    have hright : 0 ≤ 4 * Λ m / (D : ℝ) := by positivity
    by_cases hz : Λ m = 0
    · simp [primeWeight, hz]
    by_cases ht : t = 0
    · simpa [kernel, ht] using hright
    have hsep := pronic_log_separation habc hn hD (hinterior m hm)
      (vonMangoldt_ne_zero_iff.mp hz) (hnonprime m hm)
    have hu : logOffset n m ≠ 0 := by
      intro he
      simp [he] at hsep
      linarith only [hsep, hDR]
    have hk : kernel (logOffset n m) t = sin (t * logOffset n m) / (π * logOffset n m) := by
      rw [kernel, sinc_of_ne_zero (mul_ne_zero ht hu)]
      field_simp
    rw [hk, primeWeight, div_mul_div_comm, abs_div, abs_mul, abs_mul, abs_of_nonneg hΛ,
      abs_of_nonneg (hη _), abs_mul, abs_of_nonneg (sqrt_nonneg _), abs_mul, abs_of_pos pi_pos]
    have hnum : Λ m * η (log m - log (squareCenter n)) * |sin (t * logOffset n m)| ≤ Λ m :=
      (mul_le_of_le_one_right (mul_nonneg hΛ (hη _)) (abs_sin_le_one _)).trans
        (mul_le_of_le_one_right hΛ (hη' _))
    have hden : (D : ℝ) / 4 ≤ sqrt m * (π * |logOffset n m|) := by
      rw [mul_left_comm]
      exact hsep.trans (le_mul_of_one_le_left (by positivity) (by linarith [pi_gt_three]))
    calc
      _ ≤ Λ m / ((D : ℝ) / 4) := div_le_div₀ hΛ hnum (by positivity) hden
      _ = 4 * Λ m / D := by ring
  change |∑ m ∈ S, _| ≤ _
  calc
    _ ≤ ∑ m ∈ S, |primeWeight η n m * kernel (logOffset n m) t| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ S, 4 * Λ m / (D : ℝ) := Finset.sum_le_sum hterm
    _ ≤ ∑ m ∈ I, 4 * Λ m / (D : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hSI (fun m _ _ ↦ by
        have : 0 ≤ Λ m := vonMangoldt_nonneg
        positivity)
    _ ≤ _ := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sum_vonMangoldt_nonprime_between_squares_le n) (by norm_num))
        hDR.le

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.abs_interior_prime_signal_le_of_abc' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.abs_interior_prime_signal_le_of_abc
