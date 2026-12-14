module

public import LegendreConjecture.ShortMoments
public import LegendreConjecture.Frontier.FiniteChecks
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Local variance between consecutive squares

A finite threshold for the local second moment in Gou, Wang and Xu,
arXiv:2611.18825v1, Proposition A.4, and an eventual criterion from the
two-term variance asymptotic in Chan, arXiv:math/0206292, assertion (a).
The variance estimates are explicit hypotheses. For integer lengths the integrand
is constant on each half-open unit interval.
-/

set_option autoImplicit false

@[expose] public section

namespace LegendreConjecture.LocalVariance

open Finset Filter Asymptotics
open ArithmeticFunction (vonMangoldt)
open scoped Asymptotics Topology

private theorem dyadic_bound {k : ℕ} (hk : 12 ≤ k) :
    7 * k * (k + 1) * 50 ≤ 15 * 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      rw [pow_succ]
      nlinarith

/-- In the entire range beyond the verified prefix, higher prime powers account
for at most 2 percent of the weight required in a window of length n. -/
theorem power_budget {n : ℕ} (hn : 4096 ≤ n) :
    squarePrimePowerBudget n ≤ (n : ℝ) / 50 := by
  let k := Nat.log 2 n
  let B := n ^ 2 + 2 * n
  let S := (Nat.log 2 B).primesLE.erase 2
  have hn0 : 0 < n := by omega
  have hB : B ≠ 0 := by
    dsimp [B]
    positivity
  have htop : B < 2 ^ (2 * (k + 1)) := by
    rw [mul_comm 2, pow_mul]
    have h : n + 1 ≤ 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) n
    exact lt_of_lt_of_le (by dsimp [B]; nlinarith : B < (n + 1) ^ 2)
      (Nat.pow_le_pow_left h 2)
  have hr (r : ℕ) (h : r ∈ S) : 3 ≤ r ∧ r < 2 * (k + 1) ∧ Odd r := by
    obtain ⟨hne, hm⟩ := mem_erase.mp h
    obtain ⟨hle, hp⟩ := Nat.mem_primesLE.mp hm
    have hr₂ := hp.two_le
    exact ⟨by omega, hle.trans_lt (Nat.log_lt_of_lt_pow hB htop),
      hp.odd_of_ne_two hne⟩
  have hcard : S.card ≤ k := by
    suffices S.card ≤ (Icc 1 k).card by simpa [Nat.card_Icc] using this
    refine card_le_card_of_injOn (fun r ↦ r / 2) ?_ ?_
    · intro r h
      obtain ⟨h₁, h₂, _⟩ := hr r h
      exact mem_Icc.mpr (show 1 ≤ r / 2 ∧ r / 2 ≤ k by omega)
    · intro r h s h' he
      obtain ⟨a, ha⟩ := (hr r h).2.2
      obtain ⟨b, hb⟩ := (hr s h').2.2
      dsimp only at he
      omega
  have hlog : Real.log B ≤ (2 * ((k : ℝ) + 1)) * (7 / 10) := by
    have hp : (B : ℝ) ≤ 2 ^ (2 * (k + 1)) := by exact_mod_cast htop.le
    apply (Real.log_le_log (by positivity) hp).trans
    rw [Real.log_pow]
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity)
  have hk : 12 ≤ k := Nat.le_log_of_pow_le (by decide) hn
  have hnum : 7 * (k : ℝ) * (k + 1) * 50 ≤ 15 * (n : ℝ) := by
    exact_mod_cast (dyadic_bound hk).trans
      (Nat.mul_le_mul_left 15 (Nat.pow_log_le_self 2 (by omega : n ≠ 0)))
  change (∑ r ∈ S, Real.log B / r) ≤ _
  calc
    _ ≤ ∑ _ ∈ S, (2 * ((k : ℝ) + 1)) * (7 / 10) / 3 := by
      refine sum_le_sum fun r h ↦ ?_
      exact div_le_div₀ (by positivity) hlog (by norm_num) (by exact_mod_cast (hr r h).1)
    _ = (S.card : ℝ) * (2 * ((k : ℝ) + 1) * (7 / 10) / 3) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ (k : ℝ) * (2 * ((k : ℝ) + 1) * (7 / 10) / 3) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ ≤ (n : ℝ) / 50 := by linarith only [hnum]

/-- For h = n and X = n² this is J(X,h) in §5 of Gou, Wang and Xu. -/
noncomputable def localSecondMoment (n : ℕ) : ℝ :=
  ∑ x ∈ Ico (n ^ 2) (n ^ 2 + n), shortDev vonMangoldt x n ^ 2

theorem empty_cost {n : ℕ} (hn : 4096 ≤ n) (he : primesBetweenSquares n = ∅) :
    (2401 / 2500 : ℝ) * (n : ℝ) ^ 3 ≤ localSecondMoment n := by
  calc
    _ = ∑ _ ∈ Ico (n ^ 2) (n ^ 2 + n), ((49 / 50 : ℝ) * n) ^ 2 := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.add_sub_cancel_left]
      ring
    _ ≤ _ := by
      refine sum_le_sum fun x hx ↦ ?_
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp hx
      have hd := shortDev_vonMangoldt_le_of_empty he hlo hhi.le (le_refl n)
      rw [← neg_sq (shortDev _ _ _)]
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hd, power_budget hn]) 2

theorem prime_of_local_bound {n : ℕ} (hn : 4096 ≤ n)
    (h : localSecondMoment n ≤ (24 / 25 : ℝ) * (n : ℝ) ^ 3) :
    ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), p.Prime := by
  by_contra he
  have hempty : primesBetweenSquares n = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
    obtain ⟨hi, hpr⟩ := mem_primesBetweenSquares.mp hp
    exact he ⟨p, hi, hpr⟩
  have hn0 : 0 < n := by omega
  have hp : 0 < (n : ℝ) ^ 3 := by positivity
  linarith only [empty_cost hn hempty, h, hp]

theorem legendre_of_local_bound
    (h : ∀ n : ℕ, 4096 < n → localSecondMoment n ≤ (24 / 25 : ℝ) * (n : ℝ) ^ 3) :
    LegendreConjecture :=
  legendre_of_prefix_and_tail legendreThrough_4096 fun n hn ↦
    prime_of_local_bound hn.le (h n hn)

/-- The integral from 1 to X of the squared deviation at integer length h.
The sum ranges over unit intervals starting at `1 ≤ x < X`. -/
noncomputable def variance (h X : ℕ) : ℝ :=
  ∑ x ∈ Ico 1 X, shortDev vonMangoldt x h ^ 2

theorem variance_split {n : ℕ} (hn : 1 ≤ n) :
    variance n (n ^ 2) + localSecondMoment n = variance n (n ^ 2 + n) := by
  exact sum_Ico_consecutive (fun x ↦ shortDev vonMangoldt x n ^ 2)
    (hn.trans (Nat.le_self_pow (by decide : 2 ≠ 0) n))
    (Nat.le_add_right _ _)

/-- Two one-sided bounds suffice. The constant B may be any real number. -/
theorem legendre_of_two_endpoints (B : ℝ)
    (h : ∀ n : ℕ, 4096 < n →
      (Real.log n + B - 12 / 25) * (n : ℝ) ^ 3 ≤ variance n (n ^ 2) ∧
      variance n (n ^ 2 + n) ≤ (Real.log n + B + 12 / 25) * (n : ℝ) ^ 3) :
    LegendreConjecture := by
  apply legendre_of_local_bound
  intro n hn
  obtain ⟨hl, hu⟩ := h n hn
  linarith only [hl, hu, variance_split (n := n) (by omega)]

open MeasureTheory intervalIntegral
open Chebyshev (psi)

/-- Exact conversion from the integral to the sum for all integer endpoints and lengths. -/
theorem integral_eq_sum {a b : ℕ} (hab : a ≤ b) (h : ℕ) :
    (∫ x in (a : ℝ)..(b : ℝ), (psi (x + h) - psi x - h) ^ 2) =
      ∑ k ∈ Ico a b, shortDev vonMangoldt k h ^ 2 := by
  let f (x : ℝ) := (psi (x + h) - psi x - h) ^ 2
  have hconst (k : ℕ) : Set.EqOn f (fun _ ↦ shortDev vonMangoldt k h ^ 2)
      (Set.Ico (k : ℝ) ↑(k + 1)) := by
    intro x hx
    have hx0 := (Nat.cast_nonneg k).trans hx.1
    have hfloor : ⌊x⌋₊ = k := (Nat.floor_eq_iff hx0).mpr ⟨hx.1, by simpa using hx.2⟩
    dsimp [f]
    rw [shortDev_vonMangoldt, Chebyshev.psi_eq_psi_coe_floor (x + h),
      Chebyshev.psi_eq_psi_coe_floor x, Nat.floor_add_natCast hx0, hfloor]
  have hi (k : ℕ) : IntervalIntegrable f volume k ↑(k + 1) := by
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le (by simp),
      integrableOn_congr_fun (hconst k) measurableSet_Ico]
    exact integrableOn_const (by simp)
  rw [← sum_integral_adjacent_intervals_Ico (a := (↑·)) (f := f) hab (fun k _ ↦ hi k)]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [integral_congr_Ioo_of_le (by simp) ((hconst k).mono Set.Ioo_subset_Ico_self)]
  simp

/-- The sum defining `variance` is the integral from 1 at integer endpoints. -/
theorem variance_eq_integral (h : ℕ) {X : ℕ} (hX : 1 ≤ X) :
    variance h X = ∫ x in (1 : ℝ)..(X : ℝ), (psi (x + h) - psi x - h) ^ 2 := by
  simpa only [variance, Nat.cast_one] using (integral_eq_sum hX h).symm

/-- The paper's local integral, restricted to a single interval for each square. -/
noncomputable def J (n : ℕ) : ℝ :=
  ∫ x in (n : ℝ) ^ 2..(n : ℝ) ^ 2 + n, (psi (x + n) - psi x - n) ^ 2

theorem J_eq (n : ℕ) : J n = localSecondMoment n := by
  unfold J localSecondMoment
  rw [← integral_eq_sum (Nat.le_add_right (n ^ 2) n), Nat.cast_add, Nat.cast_pow]

theorem J_eq_variance_sub {n : ℕ} (hn : 1 ≤ n) :
    J n = variance n (n ^ 2 + n) - variance n (n ^ 2) := by
  rw [J_eq, ← variance_split hn, add_sub_cancel_left]

theorem legendre_of_integral
    (h : ∀ n : ℕ, 4096 < n → J n ≤ (24 / 25 : ℝ) * (n : ℝ) ^ 3) :
    LegendreConjecture := by
  exact legendre_of_local_bound fun n hn ↦ (J_eq n).symm.trans_le (h n hn)

theorem eventual_of_qualitative_estimate
    (h : J =o[atTop] fun n ↦ (n : ℝ) ^ 3) : EventuallyLegendre := by
  filter_upwards [eventually_ge_atTop (4096 : ℕ), h.def (by norm_num : (0 : ℝ) < 24 / 25)]
    with n hn hJ
  rw [J_eq, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 3)] at hJ
  exact prime_of_local_bound hn ((le_abs_self _).trans hJ)

/-- The two main terms of Chan's additive variance asymptotic. -/
noncomputable def varianceMain (B : ℝ) (h X : ℕ) : ℝ :=
  (h : ℝ) * X * (Real.log ((X : ℝ) / h) + B)

private theorem varianceMain_sub_isLittleO (B : ℝ) :
    (fun n : ℕ ↦ varianceMain B n (n ^ 2 + n) - varianceMain B n (n ^ 2))
      =o[atTop] fun n ↦ (n : ℝ) ^ 3 := by
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hnat
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n / n) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto hnat).tendsto_div_nhds_zero
  have hB : Tendsto (fun n : ℕ ↦ B / n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul B
  have hratio : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero] using hinv.const_add 1
  have hlogratio : Tendsto (fun n : ℕ ↦ Real.log (1 + (n : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
  refine isLittleO_of_tendsto' ((eventually_gt_atTop (0 : ℕ)).mono fun n hn h ↦ ?_) ?_
  · exact ((by positivity : 0 < (n : ℝ) ^ 3).ne' h).elim
  · have hsum := (hlog.add hB).add (hratio.mul hlogratio)
    simp only [zero_add, mul_zero] at hsum
    apply hsum.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hX : ((n : ℝ) ^ 2 + n) / n = (n : ℝ) * (1 + (n : ℝ)⁻¹) := by
      field_simp
    have hY : (n : ℝ) ^ 2 / n = (n : ℝ) := by
      field_simp
    unfold varianceMain
    push_cast
    rw [hX, hY, Real.log_mul hn'.ne' (by positivity)]
    field_simp
    ring

/-- Two endpoint remainders of order `o(n³)` imply the same bound for the local variance. -/
theorem J_isLittleO_of_two_term_asymptotic (B : ℝ)
    (hlower : (fun n : ℕ ↦ variance n (n ^ 2) - varianceMain B n (n ^ 2))
      =o[atTop] fun n ↦ (n : ℝ) ^ 3)
    (hupper : (fun n : ℕ ↦ variance n (n ^ 2 + n) - varianceMain B n (n ^ 2 + n))
      =o[atTop] fun n ↦ (n : ℝ) ^ 3) :
    J =o[atTop] fun n ↦ (n : ℝ) ^ 3 := by
  refine ((hupper.sub hlower).add (varianceMain_sub_isLittleO B)).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [J_eq_variance_sub hn]
  ring

/-- The two square-endpoint specializations of Chan's assertion (a) suffice. -/
theorem eventual_of_two_term_asymptotic (B : ℝ)
    (hlower : (fun n : ℕ ↦ variance n (n ^ 2) - varianceMain B n (n ^ 2))
      =o[atTop] fun n ↦ (n : ℝ) ^ 3)
    (hupper : (fun n : ℕ ↦ variance n (n ^ 2 + n) - varianceMain B n (n ^ 2 + n))
      =o[atTop] fun n ↦ (n : ℝ) ^ 3) :
    EventuallyLegendre :=
  eventual_of_qualitative_estimate (J_isLittleO_of_two_term_asymptotic B hlower hupper)

/-- The additive variance asymptotic along the diagonal `h = ⌊√X⌋`
at natural endpoints suffices. -/
theorem eventual_of_diagonal_asymptotic (B : ℝ)
    (h : (fun X : ℕ ↦ variance X.sqrt X - varianceMain B X.sqrt X)
      =o[atTop] fun X ↦ (X.sqrt : ℝ) * X) :
    EventuallyLegendre := by
  have hpow : Tendsto (fun n : ℕ ↦ n ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_self_pow (by decide) n) tendsto_id
  have hadd : Tendsto (fun n : ℕ ↦ n ^ 2 + n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_right (n ^ 2) n) hpow
  have hsqrtUpper (n : ℕ) : (n ^ 2 + n).sqrt = n :=
    Nat.sqrt_add_eq' n (Nat.le_add_right n n)
  apply eventual_of_two_term_asymptotic B
  · refine (h.comp_tendsto hpow).congr ?_ ?_
    · intro n
      simp only [Function.comp_apply, Nat.sqrt_eq']
    · intro n
      simp only [Function.comp_apply, Nat.sqrt_eq', Nat.cast_pow]
      ring
  · refine ((h.comp_tendsto hadd).trans_isBigO (IsBigO.of_bound 2 ?_)).congr_left ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
      simp only [Function.comp_apply, hsqrtUpper, Nat.cast_add, Nat.cast_pow,
        Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) * ((n : ℝ) ^ 2 + n)),
        Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 3)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hn') (sq_nonneg (n : ℝ))]
    · intro n
      simp only [Function.comp_apply, hsqrtUpper]

end LegendreConjecture.LocalVariance

/-- info: 'LegendreConjecture.LocalVariance.legendre_of_integral' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.LocalVariance.legendre_of_integral

/-- info: 'LegendreConjecture.LocalVariance.eventual_of_qualitative_estimate' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.LocalVariance.eventual_of_qualitative_estimate

/-- info: 'LegendreConjecture.LocalVariance.legendre_of_two_endpoints' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.LocalVariance.legendre_of_two_endpoints

/-- info: 'LegendreConjecture.LocalVariance.eventual_of_two_term_asymptotic' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.LocalVariance.eventual_of_two_term_asymptotic

/-- info: 'LegendreConjecture.LocalVariance.eventual_of_diagonal_asymptotic' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.LocalVariance.eventual_of_diagonal_asymptotic
