module

public import LegendreConjecture.SineDomination
public import LegendreConjecture.SineLeakage
public import LegendreConjecture.SineSignal
import LegendreConjecture.ExceptionalTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer the sine-probe bound to the prime mass between consecutive squares. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter Finset MeasureTheory Real

private theorem central_sum_le_prime_mass {η f : ℝ → ℝ} (hη : BumpBounds η)
    (hf : ∀ u, f u ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    (∑ m ∈ primeTerms n with |logOffset n m| ≤ 1, primeWeight η n m * f (logOffset n m)) ≤
      squarePrimePowerBudget n / n + (∑ p ∈ primesBetweenSquares n, log p) / n := by
  let S := (primeTerms n).filter fun m ↦ |logOffset n m| ≤ 1
  let I := Ioc (n ^ 2) (n ^ 2 + 2 * n)
  have htop : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  have hS : S ⊆ I := by
    intro m hm
    obtain ⟨hm, hlog⟩ := mem_filter.mp hm
    obtain ⟨hlo, hhi⟩ := mem_square_interval_of_logOffset hn (mem_Icc.mp hm).1 hlog
    rw [htop] at hhi
    exact mem_Ioc.mpr ⟨hlo, by omega⟩
  have hupper (m : ℕ) : m < (n + 1) ^ 2 ↔ m ≤ n ^ 2 + 2 * n := by
    rw [htop]
    omega
  have hprimes : I.filter Nat.Prime = primesBetweenSquares n := by
    ext m
    simp only [I, mem_filter, mem_Ioc, mem_primesBetweenSquares, Set.mem_Ioo, hupper]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc
    _ ≤ ∑ m ∈ S, ArithmeticFunction.vonMangoldt m / n := by
      refine sum_le_sum fun m hm ↦ ?_
      have hsqrt : (n : ℝ) ≤ sqrt m :=
        le_sqrt_of_sq_le (by exact_mod_cast (mem_Ioc.mp (hS hm)).1.le)
      have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt m := ArithmeticFunction.vonMangoldt_nonneg
      calc
        _ ≤ primeWeight η n m * 1 := mul_le_mul_of_nonneg_left (hf _) (hη.weight_nonneg n m)
        _ ≤ ArithmeticFunction.vonMangoldt m / sqrt m := by
          rw [mul_one, primeWeight]
          exact div_le_div_of_nonneg_right
            (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hη.le_one _) hΛ)
            (sqrt_nonneg _)
        _ ≤ _ := div_le_div_of_nonneg_left hΛ hnR hsqrt
    _ ≤ ∑ m ∈ I, ArithmeticFunction.vonMangoldt m / n :=
      sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦
        div_nonneg ArithmeticFunction.vonMangoldt_nonneg hnR.le
    _ ≤ _ := by
      rw [← sum_filter_add_sum_filter_not I Nat.Prime, hprimes, ← sum_div, ← sum_div]
      have hmass : (∑ p ∈ primesBetweenSquares n, ArithmeticFunction.vonMangoldt p) =
          ∑ p ∈ primesBetweenSquares n, log p :=
        sum_congr rfl fun _ hp ↦
          ArithmeticFunction.vonMangoldt_apply_prime (mem_primesBetweenSquares.mp hp).2
      rw [hmass, add_comm]
      exact add_le_add
        (div_le_div_of_nonneg_right (sum_vonMangoldt_nonprime_between_squares_le n) hnR.le) le_rfl

/-- Under RH the sine probe and the normalized prime mass together bound the
pole contribution after paying for exterior positive leakage. -/
theorem sineProbe_prime_mass (rh : RiemannHypothesis) {β ε : ℝ}
    (hβ : 0 < β) (hu : β < π) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      sin β * (4 * β / π - 3) ≤ 2 * sineProbe β n +
        (∑ p ∈ primesBetweenSquares n, log p) / n + ε := by
  obtain ⟨η, hη⟩ := exists_smoothBump
  have herror : 0 < ε / 3 := by positivity
  have houter := probe_exterior_le hη (probeKernel_integrable hβ hu)
    (probeKernel_lipschitz hβ hu) (fun _ hx ↦ probeKernel_tail hβ hu hx) herror
  rw [probeKernel_leakage hβ hu] at houter
  filter_upwards [sineProbe_formula rh hη hβ hu herror, houter,
    squarePrimePowerBudget_isLittleO.def herror, eventually_ge_atTop (1 : ℕ)]
    with n hformula houter hpower hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.norm_of_nonneg hnR.le] at hpower
  have hbudget : squarePrimePowerBudget n / n ≤ ε / 3 :=
    (div_le_iff₀ hnR).mpr ((le_abs_self _).trans hpower)
  have hcentral := central_sum_le_prime_mass hη.toBumpBounds
    (fun u ↦ (le_abs_self _).trans (probeKernel_abs_le hβ hu u)) hn
  rw [← sum_filter_add_sum_filter_not (primeTerms n) (fun m ↦ |logOffset n m| ≤ 1)] at hformula
  simp only [not_le] at hformula
  calc
    _ = sin β - 4 * ((1 - β / π) * sin β) := by ring
    _ ≤ _ := by linarith only [(le_abs_self _).trans hformula, hcentral, houter, hbudget]

/-- The asymptotic lower threshold for the sine probe on empty square intervals. -/
@[expose] noncomputable def sineProbeThreshold (β : ℝ) : ℝ :=
  sin β * (4 * β / π - 3) / 2

/-- An empty square interval forces the sine probe to reach its bandwidth threshold
up to any prescribed positive error. -/
theorem sineProbe_lower_of_empty (rh : RiemannHypothesis) {β ε : ℝ}
    (hβ : 0 < β) (hu : β < π) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, emptyInterval n → sineProbeThreshold β - ε ≤ sineProbe β n := by
  filter_upwards [sineProbe_prime_mass rh hβ hu (show 0 < 2 * ε by positivity)]
    with n hmass hempty
  rw [hempty.primes_eq_empty, sum_empty, zero_div, add_zero] at hmass
  unfold sineProbeThreshold
  linarith only [hmass]

/-- At bandwidth `5 * π / 6`, the threshold on empty intervals is exactly `1 / 12`. -/
theorem sineProbe_five_pi_div_six_lower_of_empty (rh : RiemannHypothesis) {ε : ℝ}
    (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, emptyInterval n → 1 / 12 - ε ≤ sineProbe (5 * π / 6) n := by
  have hsin : sin (5 * π / 6) = 1 / 2 := by
    rw [show 5 * π / 6 = π - π / 6 by ring, sin_pi_sub, sin_pi_div_six]
  have hthreshold : sineProbeThreshold (5 * π / 6) = 1 / 12 := by
    rw [sineProbeThreshold, hsin]
    field_simp [pi_ne_zero]
    ring
  simpa only [hthreshold] using
    sineProbe_lower_of_empty rh (by positivity : 0 < 5 * π / 6)
      (by linarith only [pi_pos]) he

/-- A fixed saving below the sine-probe threshold implies a prime in every
sufficiently large square interval. -/
theorem eventually_legendre_of_sineProbe (rh : RiemannHypothesis) {β δ : ℝ}
    (hβ : 0 < β) (hu : β < π) (hδ : 0 < δ)
    (hz : ∀ᶠ n : ℕ in atTop, sineProbe β n ≤ sineProbeThreshold β - δ) :
    EventuallyLegendre := by
  filter_upwards [sineProbe_lower_of_empty rh hβ hu (show 0 < δ / 2 by positivity), hz]
    with n hlow hzero
  by_contra hempty
  linarith only [hlow hempty, hzero, hδ]

/-- The same fixed saving gives a lower bound of order `n / log (n + 1)`
for the prime count at every sufficiently large anchor. -/
theorem sineProbe_prime_count_of_upper (rh : RiemannHypothesis) {β δ : ℝ}
    (hβ : 0 < β) (hu : β < π) (hδ : 0 < δ)
    (hz : ∀ᶠ n : ℕ in atTop, sineProbe β n ≤ sineProbeThreshold β - δ) :
    ∀ᶠ n : ℕ in atTop,
      δ * n / (2 * log ((n : ℝ) + 1)) ≤ (primesBetweenSquares n).card := by
  filter_upwards [sineProbe_prime_mass rh hβ hu hδ, hz, eventually_ge_atTop (1 : ℕ)]
    with n hmass hzero hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog : 0 < log ((n : ℝ) + 1) := log_pos (by linarith only [hnR])
  unfold sineProbeThreshold at hzero
  have hlower : δ * n ≤ ∑ p ∈ primesBetweenSquares n, log p :=
    (le_div_iff₀ hnR).mp (by linarith only [hmass, hzero])
  apply (div_le_iff₀ (by positivity : 0 < 2 * log ((n : ℝ) + 1))).mpr
  calc
    _ ≤ ∑ p ∈ primesBetweenSquares n, log p := hlower
    _ ≤ ∑ _ ∈ primesBetweenSquares n, 2 * log ((n : ℝ) + 1) := by
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨hmem, hprime⟩ := mem_primesBetweenSquares.mp hp
      have hle : (p : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by exact_mod_cast hmem.2.le
      simpa only [log_pow, Nat.cast_ofNat] using log_le_log (Nat.cast_pos.mpr hprime.pos) hle
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.sineProbe_prime_mass' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.sineProbe_prime_mass

/-- info: 'LegendreConjecture.OneSidedZeros.sineProbe_five_pi_div_six_lower_of_empty'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.sineProbe_five_pi_div_six_lower_of_empty

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_legendre_of_sineProbe' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_legendre_of_sineProbe

/-- info: 'LegendreConjecture.OneSidedZeros.sineProbe_prime_count_of_upper' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.sineProbe_prime_count_of_upper
