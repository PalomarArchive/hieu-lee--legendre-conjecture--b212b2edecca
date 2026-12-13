module

public import LegendreConjecture.AverageCancellation
public import LegendreConjecture.DyadicCancellation
public import LegendreConjecture.PairedZero
public import LegendreConjecture.FullCutoff
import all LegendreConjecture.OneSidedZeros
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A full-window alternative: an empty interval forces either a large zero
sum or a positive discrepancy in the smooth explicit formula. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter Real Finset MeasureTheory

theorem exists_smoothBump : ∃ η : ℝ → ℝ, SmoothBump η := by
  let f : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨f, ⟨⟨f.nonneg', fun _ ↦ f.le_one, ?_⟩, f.contDiff, f.eventuallyEq_one.eq_of_nhds,
    f.neg⟩⟩
  intro x hx
  exact f.zero_of_le_dist (by simpa [Real.dist_eq, f] using hx)

/-- The local explicit formula with critical-line phases. This identity is a hypothesis
in the prime-count consequence below. -/
@[expose] def LocalExplicitFormula (η : ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) (2 * π),
    primeSignal η n t + (∑' z : ℂ, pairedZero η n t z) =
      poleContribution (poleProfile η) n t - trivialContribution η n t

theorem smoothResidual_eq_zero {η : ℝ → ℝ} (hη : SmoothBump η) {n : ℕ}
    (hf : LocalExplicitFormula η n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (2 * π)) :
    smoothResidual η n t = 0 := by
  rw [smoothResidual, ← (pairedZero_sum hη n ht.1).2]
  linarith only [hf t ht]

theorem sharpResidual_eq (η : ℝ → ℝ) (n : ℕ) {t : ℝ} (ht : t ≤ 2 * π) :
    sharpResidual η n t = 1 - primeSignal η n t - 2 * zeroSignal n t := by
  rw [zeroSignal, zeroSignalThrough_eq_raw n ht]
  rfl

/-- A small smooth error gives both the sharp error and the moment estimate
used by the original fixed-cutoff criterion. -/
theorem eventually_fixed_estimates {η : ℝ → ℝ} (hη : SmoothBump η) :
    ∀ᶠ n : ℕ in atTop, (∀ t ∈ window, |smoothResidual η n t| ≤ 1 / 8000) →
      (∀ t ∈ window, |1 - primeSignal η n t - 2 * zeroSignal n t| ≤ 1 / 4000) ∧
      (∫ t in window, zeroSignal n t ^ 2) ≤ 10000 * 2000 ^ 2 := by
  filter_upwards [eventually_sharp_smooth_error hη (show (0 : ℝ) < 1 / 8000 by norm_num),
    eventually_cutoff_moment] with n herr hm
  intro hs
  have hsharp (t : ℝ) (ht : t ∈ window) :
      |1 - primeSignal η n t - 2 * zeroSignal n t| ≤ 1 / 4000 := by
    have hlo : 1 / 2 < t := ht.1
    have h := herr t ⟨by linarith, ht.2⟩ 1 zero_le_one le_rfl (by linarith)
    rw [one_mul, sharpResidual_eq η n ht.2] at h
    have hh := abs_le.mp (hs t ht)
    have he := abs_le.mp h
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨hsharp, hm η hη.toBumpBounds fun t ht ↦ (hsharp t ht).trans (by norm_num)⟩

theorem weight_bounds {t : ℝ} (ht0 : 0 ≤ t) :
    0 ≤ weight t ∧ weight t ≤ 1 ∧ weight t ≤ 2 * t := by
  have hw := weight_nonnegative t
  have hw1 := (weight_le t).trans (div_le_self zero_le_one (by linarith [pi_gt_three]))
  have hwt : weight t ≤ 2 * t := by
    have hc := abs_cos_sub_cos_le 0 t
    rw [cos_zero, zero_sub, abs_neg, abs_of_nonneg ht0] at hc
    have hu := (le_abs_self _).trans hc
    unfold weight
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pi_gt_three]
  exact ⟨hw,hw1,hwt⟩

/-- The weight vanishes at zero. This permits a uniform error estimate
without cutting away the low heights or estimating their prime mass. -/
theorem eventually_prime_mass {η : ℝ → ℝ} (hη : SmoothBump η)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∀ t ∈ Set.Icc (0 : ℝ) (2 * π), weight t * smoothResidual η n t ≤ ε / 32) →
      1 - ε < 2 * cutoffAverage n + (∑ p ∈ primesBetweenSquares n, log p) / n := by
  filter_upwards [eventually_sharp_smooth_error hη (show 0 < ε / 32 by positivity),
    squarePrimePowerBudget_isLittleO.def (show 0 < ε / 4 by positivity),
    eventually_ge_atTop (1 : ℕ)] with n herr hp hn
  intro hs
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : properPowerBound n ≤ ε / 4 := by
    rw [Real.norm_of_nonneg hn0.le] at hp
    exact (div_le_iff₀ hn0).mpr ((le_abs_self _).trans hp)
  suffices hl : 1 - properPowerBound n - 2 * π * (ε / 16) ≤
      2 * cutoffAverage n + (∑ p ∈ primesBetweenSquares n, log p) / n by
    linarith only [hb, hl, hε, mul_lt_mul_of_pos_right pi_lt_four hε]
  apply cutoffAverage_prime_mass hn hη.toBumpBounds (sum_vonMangoldt_nonprime_between_squares_le n)
  intro t ht
  obtain ⟨hw,hw1,hwt⟩ := weight_bounds ht.1
  have h := herr t ht _ hw hw1 hwt
  have h' := (mul_le_mul_of_nonneg_left (le_abs_self _) hw).trans h
  rw [sharpResidual_eq η n ht.2, mul_sub] at h'
  linarith only [h', hs t ht]

theorem eventually_cutoffAverage_lower {η : ℝ → ℝ} (hη : SmoothBump η)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, emptyInterval n →
      (∀ t ∈ Set.Icc (0 : ℝ) (2 * π), weight t * smoothResidual η n t ≤ ε / 32) →
      1 / 2 - ε < cutoffAverage n := by
  filter_upwards [eventually_prime_mass hη hε] with n h
  intro he hs
  have hm := h hs
  rw [he.primes_eq_empty, sum_empty, zero_div, add_zero] at hm
  linarith only [hm, hε]

/-- The only empty square intervals compatible with a small smooth discrepancy
belong to a set of at most O(log² N) anchors per dyadic block. -/
theorem sparse_empty_with_small_residual {η : ℝ → ℝ} (hη : SmoothBump η) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ S ⊆ Ico N (2 * N),
      (∀ n ∈ S, emptyInterval n ∧
        ∀ t ∈ Set.Icc (0 : ℝ) (2 * π), weight t * smoothResidual η n t ≤ 1 / 128) →
      (S.card : ℝ) ≤ K * (log N)^2 := by
  have hd := show (0 : ℝ) < 1 / 4 by norm_num
  obtain ⟨K,hK,h⟩ := average_exception_count hd
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (eventually_cutoffAverage_lower hη hd)
  refine ⟨K,hK,?_⟩
  filter_upwards [h, eventually_ge_atTop N₀] with N hh hn
  intro S hS hsmall
  apply hh S hS
  intro n hnS
  obtain ⟨he,hs⟩ := hsmall n hnS
  have hlow := hN₀ n (hn.trans (mem_Ico.mp (hS hnS)).1) he
    (fun t ht ↦ (hs t ht).trans (by norm_num))
  exact le_trans (by linarith only [hlow] : 1 / 4 ≤ cutoffAverage n) (le_abs_self _)

open scoped Classical in
/-- With the local explicit formula, the exceptional count applies directly
to prime-free square intervals. -/
theorem empty_count_of_local_formula {η : ℝ → ℝ} (hη : SmoothBump η)
    (hf : ∀ᶠ n : ℕ in atTop, LocalExplicitFormula η n) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      (((Ico N (2 * N)).filter emptyInterval).card : ℝ) ≤ K * (log N)^2 := by
  obtain ⟨K,hK,h⟩ := sparse_empty_with_small_residual hη
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hf
  refine ⟨K,hK,?_⟩
  filter_upwards [h, eventually_ge_atTop N₀] with N hh hn
  apply hh _ (filter_subset _ _)
  intro n hmem
  obtain ⟨hblock,he⟩ := mem_filter.mp hmem
  refine ⟨he, fun t ht ↦ ?_⟩
  rw [smoothResidual_eq_zero hη (hN₀ n (hn.trans (mem_Ico.mp hblock).1)) ht, mul_zero]
  norm_num

/-- A fixed saving below one half in one signed average per anchor suffices. -/
theorem eventually_legendre_of_cutoffAverage {η : ℝ → ℝ} (hη : SmoothBump η)
    {ε : ℝ} (hε : 0 < ε)
    (hs : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) (2 * π),
      weight t * smoothResidual η n t ≤ ε / 32)
    (hz : ∀ᶠ n : ℕ in atTop, cutoffAverage n ≤ 1 / 2 - ε) :
    EventuallyLegendre := by
  filter_upwards [eventually_cutoffAverage_lower hη hε, hs, hz] with n h hn hu
  by_contra he
  exact (h he hn).not_ge hu

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_fixed_estimates' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_fixed_estimates

/-- info: 'LegendreConjecture.OneSidedZeros.empty_count_of_local_formula' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.empty_count_of_local_formula

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_legendre_of_cutoffAverage' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_legendre_of_cutoffAverage
