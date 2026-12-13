module

public import LegendreConjecture.Overshoot
public import LegendreConjecture.DensityTransfer
public import LegendreConjecture.ExteriorBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform upper bound for the average at every sufficiently large square center. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter Real Finset

/-- The contribution of primes strictly between the two squares. -/
@[expose] noncomputable def centralPrimeMass (n : ℕ) : ℝ :=
  log n / n * ∑ p ∈ primesBetweenSquares n, fullKernel (linearOffset n p)

private theorem linear_inside {n p : ℕ} (hn : 1 ≤ n) :
    (|linearOffset n p| ≤ 1 ↔ p ∈ Set.Ioo (n^2) ((n+1)^2)) ∧
    (p ∈ Set.Ioo (n^2) ((n+1)^2) → |linearOffset n p| < 1) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h (hp : p ∈ Set.Ioo (n^2) ((n+1)^2)) : |linearOffset n p| < 1 := by
    have h1 : (n : ℝ)^2 + 1 ≤ p := by exact_mod_cast Nat.succ_le_of_lt hp.1
    have h2 : (p : ℝ) + 1 ≤ ((n : ℝ)+1)^2 := by exact_mod_cast Nat.succ_le_of_lt hp.2
    rw [linearOffset,abs_div,abs_of_pos hn0,div_lt_iff₀ hn0,squareCenter,abs_lt]
    constructor <;> linarith
  refine ⟨⟨fun hp ↦ ?_, fun hp ↦ (h hp).le⟩,h⟩
  rw [linearOffset,abs_div,abs_of_pos hn0,div_le_iff₀ hn0,squareCenter,abs_le] at hp
  exact ⟨by exact_mod_cast (show (n : ℝ)^2 < p by linarith),
    by exact_mod_cast (show (p : ℝ) < ((n : ℝ)+1)^2 by linarith)⟩

theorem centralPrimeMass_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ centralPrimeMass n := by
  apply mul_nonneg (div_nonneg (log_natCast_nonneg n) (Nat.cast_nonneg n))
  apply sum_nonneg
  intro p hp
  have hu := (linear_inside hn).2 (mem_primesBetweenSquares.mp hp).1
  have hs := (sq_lt_one_iff_abs_lt_one _).mpr hu
  by_cases hz : linearOffset n p = 0
  · rw [hz,fullKernel]
    apply intervalIntegral.integral_nonneg (by positivity)
    intro t ht
    simpa [kernel] using mul_nonneg (weight_bounds ht.1).1 (div_nonneg ht.1 pi_pos.le)
  have he : fullKernel (linearOffset n p) = _ := integral_oneSidedKernel_eq_of_ne hz hs.ne
  rw [he]
  exact div_nonneg (sub_nonneg.mpr (cos_le_one _))
    (mul_nonneg (by positivity) (sub_nonneg.mpr hs.le))

private theorem score_comparison {D B : ℝ} (hd : 1 ≤ D) (hB : 0 ≤ B)
    (h : LinearDensityBound B) :
    ∀ᶠ n : ℕ in atTop,
      2 * centralPrimeMass n - B / 1024 * (50013 / 800) ≤
        2 * log n / n * localPrimeScore n (D * log n) ∧
      2 * log n / n * localPrimeScore n (D * log n) ≤ 2 * centralPrimeMass n := by
  filter_upwards [exterior_budget hB h,eventual_log_window hd,eventually_ge_atTop (1 : ℕ)]
    with n hb hs hn
  let H := D * log n
  have hH : 2 ≤ H := by unfold H; linarith [hs.2.1]
  have hwidth : 100 * H ≤ n := hs.2.2
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  let S := (localTerms n H).filter Nat.Prime
  let T := S.filter (fun p ↦ ¬ |linearOffset n p| ≤ 1)
  have he : S.filter (fun p ↦ |linearOffset n p| ≤ 1) = primesBetweenSquares n := by
    ext p
    rw [mem_filter,mem_primesBetweenSquares,(linear_inside hn).1]
    constructor
    · exact fun h ↦ ⟨h.2,(mem_filter.mp h.1).2⟩
    · rintro ⟨hi,hp⟩
      have hu := (linear_inside hn).1.mpr hi
      rw [linearOffset, abs_div, abs_of_pos hn0, div_le_iff₀ hn0] at hu
      exact ⟨mem_filter.mpr ⟨(mem_localTerms hH hwidth).mpr
        ⟨hp.pos,hu.trans (mul_le_mul_of_nonneg_right (by linarith) hn0.le)⟩,hp⟩,hi⟩
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime ∧ n^2 ≤ 2 * p ∧ p ≤ 2 * n^2 := by
    obtain ⟨hmem,hpr⟩ := mem_filter.mp (mem_filter.mp hp).1
    have h := ((mem_localTerms hH hwidth).mp hmem).2
    rw [squareCenter,abs_le] at h
    refine ⟨hpr,?_,?_⟩
    · exact_mod_cast (show (n : ℝ)^2 ≤ 2 * p by nlinarith)
    · exact_mod_cast (show (p : ℝ) ≤ 2 * (n : ℝ)^2 by nlinarith)
  have hu (p : ℕ) (hp : p ∈ T) : 1 < |linearOffset n p| := lt_of_not_ge (mem_filter.mp hp).2
  have ht := hb T hT hu
  let w := 2 * log n / n
  have h0 : 0 ≤ w := by have := hs.1; unfold w; positivity
  have hnon : (∑ p ∈ T, w * fullKernel (linearOffset n p)) ≤ 0 :=
    sum_nonpos fun p hp ↦ mul_nonpos_of_nonneg_of_nonpos h0 (fullKernel_nonpos (hu p hp))
  simp_rw [mul_neg, sum_neg_distrib] at ht
  have hsplit : w * localPrimeScore n H =
      2 * centralPrimeMass n + ∑ p ∈ T, w * fullKernel (linearOffset n p) := by
    unfold localPrimeScore
    rw [mul_sum,← sum_filter_add_sum_filter_not S (fun p ↦ |linearOffset n p| ≤ 1),he]
    congr 1
    rw [← mul_sum,centralPrimeMass]
    unfold w
    ring
  change 2 * centralPrimeMass n - B / 1024 * (50013 / 800) ≤ w * localPrimeScore n H ∧
    w * localPrimeScore n H ≤ 2 * centralPrimeMass n
  unfold w at *
  constructor <;> linarith only [ht,hsplit,hnon]

/-- The signed tail enforces a positive gap even after the change to linear offsets. -/
theorem pointwise_margin_with_mass (rh : RiemannHypothesis) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      1/2 + c / (log n)^3 ≤ cutoffAverage n + centralPrimeMass n := by
  obtain ⟨c,hc,hg⟩ := local_score_gap rh (D := 1) le_rfl
  refine ⟨c/2, by positivity, ?_⟩
  filter_upwards [hg,score_comparison (D := 1) le_rfl (by norm_num) linear_density_bound]
    with n h hs
  dsimp only at h
  linarith only [h.1, hs.2, show c / (log n)^3 = 2 * (c/2 / (log n)^3) by ring]

/-- Uniformly in the index, even on the exceptional set. -/
theorem pointwise_average_of_density (rh : RiemannHypothesis)
    {B : ℝ} (hB : 0 ≤ B) (h : LinearDensityBound B) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      cutoffAverage n + centralPrimeMass n ≤ 1/2 + B * (50013 / 1638400) + ε / (log n)^3 := by
  obtain ⟨D,hd,ha⟩ := exists_score_scale he
  obtain ⟨_,_,hg⟩ := local_score_gap rh hd
  filter_upwards [hg,score_comparison hd hB h,eventual_log_window hd] with n hn h hs
  have hl : 0 < log n := by linarith [hs.1]
  dsimp only at hn
  have hb := hn.2.trans (div_le_div_of_nonneg_right ha (pow_nonneg hl.le 3))
  linarith only [hb,h.1,show 0 < ε / (log n)^3 by positivity]

/-- The fully local sieve gives a uniform cap of 0.622225 up to a vanishing error. -/
theorem pointwise_average_with_mass (rh : RiemannHypothesis) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      cutoffAverage n + centralPrimeMass n ≤ 622225/1000000 + ε / (log n)^3 := by
  filter_upwards [pointwise_average_of_density rh (by norm_num) linear_density_bound he] with n h
  linarith only [h]

theorem pointwise_average_lt (rh : RiemannHypothesis) :
    ∀ᶠ n : ℕ in atTop, cutoffAverage n < 6223 / 10000 := by
  filter_upwards [pointwise_average_with_mass rh (show (0:ℝ) < 1/20000 by norm_num),
    eventual_log_window (D := 1) le_rfl, eventually_ge_atTop (1 : ℕ)] with n h hs hn
  have hu := div_le_self (by norm_num : (0:ℝ) ≤ 1/20000) (one_le_pow₀ hs.1 (n := 3))
  linarith only [h,hu,centralPrimeMass_nonneg hn]

/-- This sharper numerical conclusion requires an additional short-interval
sieve input. Its deduction from Iwaniec's Theorem 14 is given in the research note. -/
theorem pointwise_average_lt_three_fifths (rh : RiemannHypothesis)
    {θ : ℝ} (ht : 0 < θ) (ht' : θ < 1 / 2)
    (hshort : ∀ᶠ a : ℕ in atTop, ∀ T : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧ a ≤ p ∧ (p : ℝ) ≤ a + (a : ℝ) ^ θ) →
      (T.card : ℝ) * log a ≤ (32729 / 10000) * (a : ℝ) ^ θ) :
    ∀ᶠ n : ℕ in atTop, cutoffAverage n + centralPrimeMass n < 3 / 5 := by
  have h := linear_density_of_short_intervals ht ht' hshort
  filter_upwards [pointwise_average_of_density rh (by norm_num) h
    (show (0:ℝ) < 1/20000 by norm_num), eventual_log_window (D := 1) le_rfl] with n ha hs
  have hu := div_le_self (by norm_num : (0:ℝ) ≤ 1/20000) (one_le_pow₀ hs.1 (n := 3))
  linarith only [ha,hu]

/-- A quantitative consequence of the proposed overshoot bound. -/
theorem central_mass_of_small_overshoot (rh : RiemannHypothesis)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      cutoffAverage n ≤ 1 / 2 + ε / (log n)^3) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c / (log n)^3 ≤ centralPrimeMass n := by
  obtain ⟨c,hc,hg⟩ := pointwise_margin_with_mass rh
  refine ⟨c/2, by positivity, ?_⟩
  filter_upwards [hg,h (c/2) (by positivity)] with n hn hs
  linarith only [hn, hs, show c / (log n)^3 = 2 * (c/2 / (log n)^3) by ring]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.pointwise_average_with_mass' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.pointwise_average_with_mass

/-- info: 'LegendreConjecture.OneSidedZeros.pointwise_average_lt' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.pointwise_average_lt

/-- info: 'LegendreConjecture.OneSidedZeros.pointwise_margin_with_mass' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.pointwise_margin_with_mass

/-- info: 'LegendreConjecture.OneSidedZeros.central_mass_of_small_overshoot' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.central_mass_of_small_overshoot

/-- info: 'LegendreConjecture.OneSidedZeros.pointwise_average_of_density' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.pointwise_average_of_density

/-- info: 'LegendreConjecture.OneSidedZeros.pointwise_average_lt_three_fifths' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.pointwise_average_lt_three_fifths
