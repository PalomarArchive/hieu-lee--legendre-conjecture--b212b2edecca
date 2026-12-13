module

public import LegendreConjecture.UniformWindows
import all LegendreConjecture.OneSidedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Mean-square decay of the prime signal on long windows of arbitrary location. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter Real MeasureTheory intervalIntegral

private theorem prime_energy_bound {η : ℝ → ℝ} {K n D : ℕ} {a L R ε : ℝ}
    (habc : AbcNineEighths K) (hn : 1 ≤ n) (hDpos : 0 < D)
    (hD : K * 2 ^ 9 * 3 ^ 9 * D ^ 9 ≤ 2 * n)
    (herr : |4 * squarePrimePowerBudget n / (D : ℝ)| ≤ ε)
    (hη : BumpBounds η) (hw : WindowEstimates η n) (hempty : emptyInterval n)
    (hR : 1 ≤ R) (hr : R ^ 2 ≤ n) (hL : R ≤ L) :
    (∫ t in a..a + L, primeSignal η n t ^ 2) ≤
      (2 * ε ^ 2 + 1280000000 / R) * L := by
  let F (t : ℝ) := ∑ m ∈ exteriorPrimeTerms n,
    primeWeight η n m * sin (t * logOffset n m) / logOffset n m
  let I (t : ℝ) := ∑ m ∈ (primeTerms n).filter (fun m ↦ |logOffset n m| ≤ 1),
    primeWeight η n m * kernel (logOffset n m) t
  have hbound (t : ℝ) : primeSignal η n t ^ 2 ≤ 2 * ε ^ 2 + 2 * F t ^ 2 := by
    have hi : |I t| ≤ ε :=
      (abs_interior_prime_signal_le_of_abc habc hn hDpos hD hη.nonneg hη.le_one hempty t).trans
        ((le_abs_self _).trans herr)
    have hf : |F t / π| ≤ |F t| := by
      rw [abs_div, abs_of_pos pi_pos]
      exact div_le_self (abs_nonneg _) (by linarith [pi_gt_three])
    have hi2 := pow_le_pow_left₀ (abs_nonneg _) hi 2
    have hf2 := pow_le_pow_left₀ (abs_nonneg _) hf 2
    rw [sq_abs] at hi2
    rw [sq_abs, sq_abs] at hf2
    rw [primeSignal_split]
    change (I t + F t / π) ^ 2 ≤ _
    nlinarith only [hi2, hf2, sq_nonneg (I t - F t / π)]
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hc : IntervalIntegrable (fun _ : ℝ ↦ 2 * ε ^ 2) volume a (a + L) :=
    continuous_const.intervalIntegrable _ _
  have he : IntervalIntegrable (fun t ↦ 2 * F t ^ 2) volume a (a + L) :=
    ((hF.pow 2).const_mul _).intervalIntegrable _ _
  have hh : a ≤ a + L := by linarith
  calc
    _ ≤ ∫ t in a..a + L, 2 * ε ^ 2 + 2 * F t ^ 2 :=
      integral_mono_on hh (((continuous_primeSignal η n).pow 2).intervalIntegrable _ _)
        (hc.add he) (fun t _ ↦ hbound t)
    _ = L * (2 * ε ^ 2) + 2 * (∫ t in a..a + L, F t ^ 2) := by
      rw [integral_add hc he, intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul]
      ring
    _ ≤ L * (2 * ε ^ 2) + 2 * (L * (40 * 2000 / R) * (4 * 2000)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (hw.sine_energy hη a L R hR hr hL) (by norm_num))
    _ = _ := by ring

/-- No explicit formula or zero estimates are used here. Beyond a common length
and anchor, every prime-free interval has small relative prime-signal energy on
every translated window, uniformly over the supported bumps. -/
theorem eventually_prime_signal_energy {K : ℕ} (habc : AbcNineEighths K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ᶠ n : ℕ in atTop, emptyInterval n →
      ∀ η : ℝ → ℝ, BumpBounds η → ∀ a L : ℝ, L₀ ≤ L →
        (∫ t in a..a + L, primeSignal η n t ^ 2) ≤ δ * L := by
  let R := 1 + 2560000000 / δ
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hR' : 0 < R := by linarith
  have hc : 1280000000 / R ≤ δ / 2 := by
    rw [div_le_iff₀ hR']
    dsimp [R]
    field_simp
    nlinarith
  refine ⟨R, hR, ?_⟩
  have hnR := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (R ^ 2)
  filter_upwards [eventually_window_estimates, eventually_ge_atTop (1 : ℕ), hnR,
    eventually_distance_scale K (show 0 < sqrt (δ / 4) by positivity)] with n hw hn hr hd
  obtain ⟨D, hDpos, hD, herr⟩ := hd
  intro hempty η hη a L hL
  apply (prime_energy_bound habc hn hDpos hD herr hη (hw η hη) hempty hR hr hL).trans
  apply mul_le_mul_of_nonneg_right _ (hR'.le.trans hL)
  rw [sq_sqrt (by positivity)]
  linarith

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_prime_signal_energy' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_prime_signal_energy
