module

public import LegendreConjecture.IntervalMultiples
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A second-moment upper sieve for the prime count in an arbitrary interval

The dual weights supported up to a cutoff give a diagonal quadratic form.
Their rounding loss depends only on the cutoff, so the bound is uniform in
the starting point of the interval.
-/

public section

namespace LegendreConjecture

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private theorem filter_Icc_dvd_eq_divisors {R k : ℕ} (hk : 0 < k) (hR : k ≤ R) :
    (Icc 1 R).filter (· ∣ k) = k.divisors := by
  ext d
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  exact ⟨fun h ↦ ⟨h.2, hk.ne'⟩,
    fun h ↦ ⟨⟨Nat.pos_of_dvd_of_pos h.1 hk, (Nat.le_of_dvd hk h.1).trans hR⟩, h.1⟩⟩

private theorem sum_moebius_complement {t k : ℕ} (ht : 0 < t) (hk : 0 < k) :
    (∑ d ∈ k.divisors with t ∣ d, μ (k / d)) = if t = k then 1 else 0 := by
  rw [sum_filter]
  have hflip := Nat.sum_div_divisors k fun d ↦ if t ∣ k / d then μ d else 0
  have hchange : (∑ d ∈ k.divisors, if t ∣ d then μ (k / d) else 0) =
      ∑ d ∈ k.divisors, if t ∣ k / d then μ d else 0 := by
    rw [← hflip]
    apply sum_congr rfl
    intro d hd
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hk.ne']
  rw [hchange]
  by_cases htk : t ∣ k
  · have hpred (d : ℕ) (hd : d ∈ k.divisors) : t ∣ k / d ↔ d ∣ k / t := by
      rw [Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mem_divisors hd), Nat.dvd_div_iff_mul_dvd htk,
        Nat.mul_comm]
    rw [sum_congr rfl (fun d hd ↦ if_congr (hpred d hd) rfl rfl),
      ← sum_filter, Nat.divisors_filter_dvd_of_dvd hk.ne' (Nat.div_dvd_of_dvd htk),
      ← coe_zeta_mul_apply, coe_zeta_mul_moebius, ArithmeticFunction.one_apply]
    have hiff : k / t = 1 ↔ t = k := by
      constructor
      · intro h
        simpa only [h, Nat.one_mul] using Nat.div_mul_cancel htk
      · rintro rfl
        exact Nat.div_self ht
    simp only [hiff]
  · rw [ite_eq_right (show t ≠ k from fun h ↦ htk (h ▸ dvd_refl _))]
    apply sum_eq_zero
    intro d hd
    apply ite_eq_right
    exact fun h ↦ htk (h.trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)))

private noncomputable def upperSieveWeights (R : ℕ) (b : ℕ → ℝ) (d : ℕ) : ℝ :=
  d * ∑ k ∈ Icc 1 R with d ∣ k, (μ (k / d) : ℝ) * b k

private theorem upperSieveWeights_inverse {R t : ℕ} (ht : t ∈ Icc 1 R) (b : ℕ → ℝ) :
    (∑ d ∈ Icc 1 R with t ∣ d, upperSieveWeights R b d / d) = b t := by
  let S := Icc 1 R
  have hpos (d : ℕ) (hd : d ∈ S) : (d : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (mem_Icc.mp hd).1)
  have hdiv (d : ℕ) (hd : d ∈ S) : upperSieveWeights R b d / d =
      ∑ k ∈ S, if d ∣ k then (μ (k / d) : ℝ) * b k else 0 := by
    rw [upperSieveWeights, mul_div_cancel_left₀ _ (hpos d hd), sum_filter]
  change (∑ d ∈ S with t ∣ d, _) = _
  rw [sum_congr rfl (fun d hd ↦ hdiv d (mem_filter.mp hd).1), sum_comm]
  have term (k : ℕ) (hk : k ∈ S) :
      (∑ d ∈ S with t ∣ d, if d ∣ k then (μ (k / d) : ℝ) * b k else 0) =
      if t = k then b k else 0 := by
    rw [← sum_filter, filter_comm, filter_Icc_dvd_eq_divisors (mem_Icc.mp hk).1 (mem_Icc.mp hk).2,
      ← sum_mul, ← Int.cast_sum, sum_moebius_complement (mem_Icc.mp ht).1 (mem_Icc.mp hk).1]
    split <;> simp_all
  rw [sum_congr rfl term, sum_ite_eq_of_mem S t b ht]


private theorem upperSieve_diagonal (R : ℕ) (w : ℕ → ℝ) :
    (∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R, w d * w e / (Nat.lcm d e : ℝ)) =
      ∑ t ∈ Icc 1 R, (t.totient : ℝ) * (∑ d ∈ Icc 1 R with t ∣ d, w d / d) ^ 2 := by
  let S := Icc 1 R
  let v (t d : ℕ) : ℝ := if t ∣ d then w d / d else 0
  have hf (d : ℕ) (hd : d ∈ S) (e : ℕ) (he : e ∈ S) : w d * w e / (Nat.lcm d e : ℝ) =
      ∑ t ∈ S, (t.totient : ℝ) * (v t d * v t e) := by
    have hd0 := (mem_Icc.mp hd).1
    have he0 := (mem_Icc.mp he).1
    have hg0 := Nat.gcd_pos_of_pos_left e hd0
    have hgR := (Nat.gcd_le_left e hd0).trans (mem_Icc.mp hd).2
    have htot : (∑ t ∈ S with t ∣ d.gcd e, (t.totient : ℝ)) = d.gcd e := by
      rw [filter_Icc_dvd_eq_divisors hg0 hgR, ← Nat.cast_sum, Nat.sum_totient]
    have hf' (t : ℕ) : (t.totient : ℝ) * (v t d * v t e) =
        (if t ∣ d.gcd e then (t.totient : ℝ) else 0) * (w d / d * (w e / e)) := by
      by_cases hdv : t ∣ d <;> by_cases hev : t ∣ e <;> simp [v, Nat.dvd_gcd_iff, hdv, hev]
    simp_rw [hf', ← sum_mul, ← sum_filter, htot]
    have hid : (d.gcd e : ℝ) * (d.lcm e : ℝ) = (d : ℝ) * e := by
      exact_mod_cast Nat.gcd_mul_lcm d e
    field_simp [show (d : ℝ) ≠ 0 by positivity, show (e : ℝ) ≠ 0 by positivity,
      show (d.lcm e : ℝ) ≠ 0 by exact_mod_cast (Nat.lcm_pos hd0 he0).ne']
    linear_combination -(w d * w e) * hid
  change (∑ d ∈ S, ∑ e ∈ S, _) = ∑ t ∈ S, _
  rw [sum_congr rfl fun d hd ↦ sum_congr rfl (hf d hd)]
  conv_lhs => arg 2; ext d; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_filter, sq, sum_mul_sum, mul_sum]
  apply sum_congr rfl
  intro d _
  rw [mul_sum]

private theorem multiple_count_error (A H : ℕ) {d : ℕ} (hd : 0 < d) :
    |(#{m ∈ Ioc A (A + H) | d ∣ m} : ℝ) - H / d| ≤ 1 := by
  let c := #{m ∈ Ioc A (A + H) | d ∣ m}
  have hZ := multiples_in_interval (Nat.le_add_right A H) d
  have hc : c + A / d = (A + H) / d := by dsimp [c]; omega
  have hnum : d * c + (A + H) % d = H + A % d := by
    have h1 := Nat.mod_add_div A d
    have h2 := Nat.mod_add_div (A + H) d
    rw [← hc, Nat.mul_add] at h2
    omega
  have heq : (d : ℝ) * c + (((A + H) % d : ℕ) : ℝ) = H + ((A % d : ℕ) : ℝ) := by
    exact_mod_cast hnum
  have ha : ((A % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt A hd
  have hb : (((A + H) % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt (A + H) hd
  change |(c : ℝ) - H / d| ≤ 1
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [abs_le]
  constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α := ℝ) (A % d),
    Nat.cast_nonneg (α := ℝ) ((A + H) % d)]


private theorem upperSieve_moment (A H R : ℕ) (w : ℕ → ℝ) :
    (∑ m ∈ Ioc A (A + H), (∑ d ∈ Icc 1 R with d ∣ m, w d) ^ 2) ≤
      H * (∑ t ∈ Icc 1 R, (t.totient : ℝ) * (∑ d ∈ Icc 1 R with t ∣ d, w d / d) ^ 2) +
        (∑ d ∈ Icc 1 R, |w d|) ^ 2 := by
  let S := Icc 1 R
  let I := Ioc A (A + H)
  have hprod (m d e : ℕ) : (if d ∣ m then w d else 0) * (if e ∣ m then w e else 0) =
      if d.lcm e ∣ m then w d * w e else 0 := by
    by_cases hd : d ∣ m <;> by_cases he : e ∣ m <;> simp [Nat.lcm_dvd_iff, hd, he]
  have hsum : (∑ m ∈ I, (∑ d ∈ S with d ∣ m, w d) ^ 2) =
      ∑ d ∈ S, ∑ e ∈ S, (#{m ∈ I | d.lcm e ∣ m} : ℝ) * (w d * w e) := by
    simp_rw [sum_filter, sq, sum_mul_sum, hprod]
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  change (∑ m ∈ I, (∑ d ∈ S with d ∣ m, w d) ^ 2) ≤ _
  rw [hsum, ← upperSieve_diagonal, sq, sum_mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro e he
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  have he0 : 0 < e := (mem_Icc.mp he).1
  have herr := multiple_count_error A H (Nat.lcm_pos hd0 he0)
  change |(#{m ∈ I | d.lcm e ∣ m} : ℝ) - H / (d.lcm e : ℝ)| ≤ 1 at herr
  have hmul : ((#{m ∈ I | d.lcm e ∣ m} : ℝ) - H / (d.lcm e : ℝ)) * (w d * w e) ≤
      |w d| * |w e| := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul (w d)]
    exact (mul_le_mul_of_nonneg_right herr (by positivity)).trans_eq (one_mul _)
  linear_combination hmul


private theorem upperSieve_bound {A H R : ℕ} {T : Finset ℕ} (hR : 1 ≤ R)
    (hT : T ⊆ Ioc A (A + H)) (hmin : ∀ m ∈ T, R < m.minFac) (b : ℕ → ℝ) :
    (T.card : ℝ) * (∑ k ∈ Icc 1 R, (μ k : ℝ) * b k) ^ 2 ≤
      H * (∑ k ∈ Icc 1 R, (k.totient : ℝ) * b k ^ 2) +
        (∑ d ∈ Icc 1 R, |upperSieveWeights R b d|) ^ 2 := by
  let I := Ioc A (A + H)
  let S := Icc 1 R
  let w := upperSieveWeights R b
  have hsingle (m : ℕ) (hm : m ∈ T) : (S.filter (· ∣ m)) = {1} := by
    ext d
    simp only [mem_filter, mem_Icc, mem_singleton, S]
    constructor
    · rintro ⟨⟨hd1, hdR⟩, hd⟩
      by_contra hne
      exact (hmin m hm).not_ge ((Nat.minFac_le_of_dvd (by omega) hd).trans hdR)
    · rintro rfl
      exact ⟨⟨le_rfl, hR⟩, one_dvd _⟩
  have h1 : w 1 = ∑ k ∈ S, (μ k : ℝ) * b k := by simp [w, upperSieveWeights, S]
  have hminor : (T.card : ℝ) * (∑ k ∈ S, (μ k : ℝ) * b k) ^ 2 ≤
      ∑ m ∈ I, (∑ d ∈ S with d ∣ m, w d) ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply (sum_congr rfl ?_).le.trans
      (sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ ↦ sq_nonneg _))
    intro p hp
    rw [hsingle _ hp, sum_singleton, h1]
  apply (hminor.trans (upperSieve_moment A H R w)).trans_eq
  congr 2
  apply sum_congr rfl
  intro t ht
  rw [upperSieveWeights_inverse ht]

/-- A common bound for the sieve weights and the tails of the frequency shells. -/
theorem sum_inv_sq_le_two (R : ℕ) :
    (∑ d ∈ Icc 1 R, (1 : ℝ) / d ^ 2) ≤ 2 := by
  rw [← Ico_add_one_right_eq_Icc]
  have hstep (d : ℕ) (hd : d ∈ Ico 1 (R + 1)) :
      (1 : ℝ) / d ^ 2 ≤ (-2 / (d + 1 : ℕ)) - (-2 / d) := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (mem_Ico.mp hd).1
    push_cast
    field_simp
    nlinarith
  apply (sum_le_sum hstep).trans
  rw [sum_Ico_sub (fun d : ℕ ↦ -2 / (d : ℝ)) (by omega : 1 ≤ R + 1)]
  have hneg : -2 / ((R + 1 : ℕ) : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  norm_num only [Nat.cast_one, div_one]
  linarith

/-- The sum of reciprocal squarefree integers through the cutoff. -/
noncomputable def squarefreeHarmonic (R : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 R with Squarefree k, 1 / (k : ℝ)

private theorem moebius_sq_weight (k : ℕ) :
    (μ k : ℝ) * ((μ k : ℝ) / k) = if Squarefree k then 1 / (k : ℝ) else 0 := by
  have hm := congrArg (fun v : ℤ ↦ (v : ℝ)) (moebius_sq (n := k))
  by_cases hk : Squarefree k <;> simp only [hk, ite_true, ite_false, Int.cast_pow, Int.cast_one,
    Int.cast_zero] at hm ⊢ <;> rw [← mul_div_assoc, ← sq, hm]
  simp

private theorem abs_upperSieveWeights_le (R d : ℕ) :
    |upperSieveWeights R (fun k ↦ (μ k : ℝ) / k) d| ≤
      ∑ k ∈ Icc 1 R with d ∣ k, (d : ℝ) / k := by
  rw [upperSieveWeights, abs_mul, Nat.abs_cast]
  grw [abs_sum_le_sum_abs, mul_sum]
  apply sum_le_sum
  intro k hk
  rw [abs_mul, abs_div, Nat.abs_cast]
  have h1 : |((μ (k/d) : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := k/d)
  have h2 : |((μ k : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := k)
  calc
    _ ≤ (d : ℝ) * (1 * (1 / k)) := by gcongr
    _ = _ := by ring


private theorem sum_divisor_ratios_le (R : ℕ) :
    (∑ d ∈ Icc 1 R, ∑ k ∈ Icc 1 R with d ∣ k, (d : ℝ) / k) ≤ 2 * R := by
  let S := Icc 1 R
  simp_rw [sum_filter]
  rw [sum_comm]
  have hflip (k : ℕ) (hk : k ∈ S) :
      (∑ d ∈ S, if d ∣ k then (d : ℝ) / k else 0) =
        ∑ j ∈ S, if j ∣ k then (1 : ℝ) / j else 0 := by
    have hk0 := (mem_Icc.mp hk).1
    rw [← sum_filter, ← sum_filter, filter_Icc_dvd_eq_divisors hk0 (mem_Icc.mp hk).2,
      ← Nat.sum_div_divisors k (fun d ↦ (d : ℝ) / k)]
    apply sum_congr rfl
    intro j hj
    have hj0 := Nat.pos_of_mem_divisors hj
    rw [Nat.cast_div (Nat.dvd_of_mem_divisors hj) (by positivity : (j : ℝ) ≠ 0)]
    field_simp
  rw [sum_congr rfl hflip, sum_comm]
  have hrows (j : ℕ) (hj : j ∈ S) :
      (∑ k ∈ S, if j ∣ k then (1 : ℝ) / j else 0) ≤ R * (1 / (j : ℝ) ^ 2) := by
    have heq : S = Ioc 0 R := by ext k; simp [S]; omega
    rw [← sum_filter, sum_const, nsmul_eq_mul, heq, Nat.Ioc_filter_dvd_card_eq_div]
    have hj0 := (mem_Icc.mp hj).1
    have hdiv : ((R / j : ℕ) : ℝ) * j ≤ R := by exact_mod_cast Nat.div_mul_le_self R j
    field_simp
    linarith
  calc
    _ ≤ ∑ j ∈ S, (R : ℝ) * (1 / (j : ℝ)^2) := sum_le_sum hrows
    _ ≤ (R : ℝ) * 2 := by rw [← mul_sum]; gcongr; exact sum_inv_sq_le_two R
    _ = _ := mul_comm _ _

private theorem sum_abs_upperSieveWeights_le (R : ℕ) :
    (∑ d ∈ Icc 1 R, |upperSieveWeights R (fun k ↦ (μ k : ℝ) / k) d|) ≤ 2 * R := by
  exact (sum_le_sum fun d _ ↦ abs_upperSieveWeights_le R d).trans (sum_divisor_ratios_le R)

private theorem card_mul_squarefreeHarmonic_sq_le {A H R : ℕ} {T : Finset ℕ} (hR : 1 ≤ R)
    (hT : T ⊆ Ioc A (A + H)) (hmin : ∀ m ∈ T, R < m.minFac) :
    (T.card : ℝ) * squarefreeHarmonic R ^ 2 ≤
      H * squarefreeHarmonic R + (2 * (R : ℝ)) ^ 2 := by
  have hs := upperSieve_bound hR hT hmin (fun k ↦ (μ k : ℝ) / k)
  simp_rw [moebius_sq_weight, ← sum_filter] at hs
  apply hs.trans
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [squarefreeHarmonic, sum_filter]
    apply sum_le_sum
    intro k hk
    have hk0 := (mem_Icc.mp hk).1
    have htot : (k.totient : ℝ) ≤ k := by exact_mod_cast Nat.totient_le k
    rw [← moebius_sq_weight]
    calc
      _ ≤ (k : ℝ) * ((μ k : ℝ) / k) ^ 2 := by gcongr
      _ = _ := by field_simp
  · apply pow_le_pow_left₀ (sum_nonneg (fun _ _ ↦ abs_nonneg _))
    exact sum_abs_upperSieveWeights_le R

/-- The prime count past the cutoff has a uniform upper bound in an arbitrary interval
of length `H`. The error comes from pairs of divisor weights. -/
theorem card_primes_Ioc_mul_squarefreeHarmonic_sq_le {A H R : ℕ} (hR : 1 ≤ R) (hA : R ≤ A) :
    (#{p ∈ Ioc A (A + H) | p.Prime} : ℝ) * squarefreeHarmonic R ^ 2 ≤
      H * squarefreeHarmonic R + (2 * (R : ℝ)) ^ 2 := by
  apply card_mul_squarefreeHarmonic_sq_le hR (filter_subset _ _)
  intro p hp
  obtain ⟨hmem, hprime⟩ := mem_filter.mp hp
  rw [Nat.Prime.minFac_eq hprime]
  exact hA.trans_lt (mem_Ioc.mp hmem).1


private theorem log_le_two_mul_squarefreeHarmonic (R : ℕ) :
    Real.log (R + 1 : ℕ) ≤ 2 * squarefreeHarmonic R := by
  let S := Icc 1 R
  let d := S.filter Squarefree
  let f (a b : ℕ) : ℝ := 1 / (a : ℝ) * (1 / (b : ℝ) ^ 2)
  have h (m : ℕ) (hm : m ∈ S) :
      1 / (m : ℝ) ≤ ∑ a ∈ d, ∑ b ∈ S, if b ^ 2 * a = m then f a b else 0 := by
    obtain ⟨a, b, ha, hb, heq, hsf⟩ := Nat.sq_mul_squarefree_of_pos (mem_Icc.mp hm).1
    have had : a ∈ d := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨ha, ?_⟩, hsf⟩
      exact (Nat.le_of_dvd (mem_Icc.mp hm).1 (heq ▸ dvd_mul_left a (b ^ 2))).trans (mem_Icc.mp hm).2
    have hbS : b ∈ S := by
      refine mem_Icc.mpr ⟨hb, (Nat.le_of_dvd (mem_Icc.mp hm).1 ?_).trans (mem_Icc.mp hm).2⟩
      rw [← heq, sq]
      exact dvd_mul_of_dvd_left (dvd_mul_right b b) a
    have hf : (1 : ℝ) / m = f a b := by rw [← heq]; simp [f, mul_comm]
    rw [hf]
    apply le_trans _ (single_le_sum (f := fun a ↦
      ∑ b ∈ S, if b ^ 2 * a = m then f a b else 0) (fun _ _ ↦ by dsimp [f]; positivity) had)
    convert! single_le_sum (f := fun b ↦ if b ^ 2 * a = m then f a b else 0)
      (fun _ _ ↦ by dsimp [f]; positivity) hbS using 1
    rw [ite_eq_left heq]
  have hH : Real.log (R + 1 : ℕ) ≤ ∑ k ∈ S, (1 : ℝ) / k := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div, S]
      using log_add_one_le_harmonic R
  apply (hH.trans (sum_le_sum h)).trans
  rw [sum_comm]
  conv_lhs => arg 2; ext a; rw [sum_comm]
  have hinner (a b : ℕ) : (∑ m ∈ S, if b ^ 2 * a = m then f a b else 0) ≤ f a b := by
    classical
    by_cases hmem : b ^ 2 * a ∈ S
    · simp [hmem]
    · simp only [sum_ite_eq, hmem, ite_false]
      exact mul_nonneg (by positivity) (by positivity)
  calc
    _ ≤ ∑ a ∈ d, ∑ b ∈ S, f a b := sum_le_sum (fun a _ ↦ sum_le_sum fun b _ ↦ hinner a b)
    _ = squarefreeHarmonic R * ∑ b ∈ S, 1 / (b : ℝ) ^ 2 := by
      rw [squarefreeHarmonic, sum_mul_sum]
    _ ≤ squarefreeHarmonic R * 2 := by
      apply mul_le_mul_of_nonneg_left (sum_inv_sq_le_two R)
      exact sum_nonneg (fun _ _ ↦ by positivity)
    _ = _ := mul_comm _ _


theorem four_mul_squarefreeHarmonic_sqrt (n : ℕ) :
    Real.log n ≤ 4 * squarefreeHarmonic n.sqrt := by
  have hs : (n : ℝ) ≤ ((n.sqrt + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' n).le
  by_cases hn : n = 0
  · simp [hn, squarefreeHarmonic]
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < n) hs
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  exact hlog.trans (by linarith only [log_le_two_mul_squarefreeHarmonic n.sqrt])

/-- The total von Mangoldt weight in a sufficiently long interval of length `H` is at most
`100 * H` when the left endpoint is at least `H` and the right endpoint is at most `H ^ 6`. -/
theorem eventually_mangoldt_Ioc_le :
    ∀ᶠ H : ℕ in Filter.atTop, ∀ A : ℕ, H ≤ A → A + H ≤ H ^ 6 →
      (∑ m ∈ Finset.Ioc A (A + H), ArithmeticFunction.vonMangoldt m) ≤ 100 * (H : ℝ) := by
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 16
  filter_upwards [hlog, Filter.eventually_ge_atTop 1] with H hH hH1
  intro A hA hsize
  classical
  let R := H.sqrt
  let G := squarefreeHarmonic R
  let I := Ioc A (A + H)
  let T := I.filter (fun m ↦ R < m.minFac)
  let U := I.filter (fun m ↦ ¬ R < m.minFac)
  let S := U.filter IsPrimePow
  have hR : 1 ≤ R := Nat.le_sqrt'.mpr (by simpa using hH1)
  have hRsq : (R : ℝ) ^ 2 ≤ H := by exact_mod_cast Nat.sqrt_le' H
  have hG : Real.log H ≤ 4 * G := four_mul_squarefreeHarmonic_sqrt H
  change (16 : ℝ) ≤ Real.log H at hH
  have hG4 : 4 ≤ G := by linarith only [hH, hG]
  have hG0 : 0 < G := by linarith only [hG4]
  have hT := card_mul_squarefreeHarmonic_sq_le hR (filter_subset (fun m ↦ R < m.minFac) I)
    (fun m hm ↦ (mem_filter.mp hm).2)
  change (T.card : ℝ) * G ^ 2 ≤ H * G + (2 * (R : ℝ)) ^ 2 at hT
  have hTlog : (T.card : ℝ) * Real.log H ≤ 8 * H := by
    apply (mul_le_mul_iff_left₀ hG0).mp
    have hmargin := mul_le_mul_of_nonneg_left hG4 (Nat.cast_nonneg (α := ℝ) H)
    have htransfer := mul_le_mul_of_nonneg_left hG
      (mul_nonneg hG0.le (Nat.cast_nonneg (α := ℝ) T.card))
    nlinarith only [hT, hRsq, hmargin, htransfer]
  have hTsum : (∑ m ∈ T, vonMangoldt m) ≤ 48 * (H : ℝ) := calc
    _ ≤ ∑ _m ∈ T, 6 * Real.log H := by
      apply sum_le_sum
      intro m hm
      have hi := mem_Ioc.mp (mem_filter.mp hm).1
      have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m from Nat.zero_lt_of_lt hi.1)
      have hmpow : (m : ℝ) ≤ (H : ℝ) ^ 6 := by exact_mod_cast hi.2.trans hsize
      simpa only [Real.log_pow, Nat.cast_ofNat] using
        vonMangoldt_le_log.trans (Real.log_le_log hmpos hmpow)
    _ = 6 * ((T.card : ℝ) * Real.log H) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by linarith only [hTlog]
  have eq_of_dvd (x y : ℕ) (hx : x ∈ I) (hy : y ∈ I) (hxy : x ∣ y) : x = y := by
    have hxl := (mem_Ioc.mp hx).1
    have hy' := mem_Ioc.mp hy
    have hle := Nat.le_of_dvd (by omega : 0 < y) hxy
    by_contra hne
    have h := Nat.le_of_dvd (by omega : 0 < y - x) (Nat.dvd_sub hxy (dvd_refl x))
    omega
  have hS : S.card ≤ R := by
    calc
      _ ≤ (Icc 1 R).card := by
        apply card_le_card_of_injOn Nat.minFac
        · intro m hm
          exact mem_Icc.mpr ⟨Nat.minFac_pos m, not_lt.mp (mem_filter.mp (mem_filter.mp hm).1).2⟩
        · intro x hx y hy hxy
          obtain ⟨hxU, hxp⟩ := mem_filter.mp hx
          obtain ⟨hyU, hyp⟩ := mem_filter.mp hy
          have hxI := (mem_filter.mp hxU).1
          have hyI := (mem_filter.mp hyU).1
          rcases le_total (x.factorization x.minFac) (y.factorization y.minFac) with h | h
          · apply eq_of_dvd x y hxI hyI
            calc
              x = x.minFac ^ x.factorization x.minFac := hxp.minFac_pow_factorization_eq.symm
              _ ∣ x.minFac ^ y.factorization y.minFac := Nat.pow_dvd_pow _ h
              _ = y := by rw [hxy, hyp.minFac_pow_factorization_eq]
          · symm
            apply eq_of_dvd y x hyI hxI
            calc
              y = y.minFac ^ y.factorization y.minFac := hyp.minFac_pow_factorization_eq.symm
              _ ∣ y.minFac ^ x.factorization x.minFac := Nat.pow_dvd_pow _ h
              _ = x := by rw [← hxy, hxp.minFac_pow_factorization_eq]
      _ = R := by simp
  have hUsum : (∑ m ∈ U, vonMangoldt m) ≤ (H : ℝ) := by
    simp_rw [vonMangoldt_apply, ← sum_filter]
    change (∑ m ∈ S, Real.log (m.minFac : ℝ)) ≤ _
    calc
      _ ≤ ∑ _m ∈ S, (R : ℝ) := by
        apply sum_le_sum
        intro m hm
        have hle : (m.minFac : ℝ) ≤ R := by
          exact_mod_cast (not_lt.mp (mem_filter.mp (mem_filter.mp hm).1).2)
        have hp : (0 : ℝ) < m.minFac := by exact_mod_cast Nat.minFac_pos m
        linarith only [hle, Real.log_le_sub_one_of_pos hp]
      _ ≤ (R : ℝ) ^ 2 := by
        rw [sum_const, nsmul_eq_mul, sq]
        gcongr
      _ ≤ _ := hRsq
  rw [← sum_filter_add_sum_filter_not I (fun m ↦ R < m.minFac)]
  change (∑ m ∈ T, vonMangoldt m) + (∑ m ∈ U, vonMangoldt m) ≤ _
  linarith only [hTsum, hUsum, Nat.cast_nonneg (α := ℝ) H]

end LegendreConjecture

/-- info: 'LegendreConjecture.eventually_mangoldt_Ioc_le' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.eventually_mangoldt_Ioc_le
