module

public import LegendreConjecture.SineSignal
public import LegendreConjecture.AnchorEnergy
import all LegendreConjecture.AverageEnergy
import all LegendreConjecture.DyadicCancellation
import all LegendreConjecture.OneSidedZeros
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Dyadic energy of sine probes with independently chosen taper endpoints. -/

public section

namespace LegendreConjecture.OneSidedZeros

open ExactCosineCriterion Filter Finset MeasureTheory Real intervalIntegral

private theorem sineProbe_sq_le {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    sineProbe β n ^ 2 ≤ β * ∫ t in (0 : ℝ)..β, zeroSignalThrough n β t ^ 2 := by
  obtain ⟨hi, hp⟩ := sineProbe_eq_integral hβ n
  rcases hβ.eq_or_lt with rfl | hβpos
  · rw [← hp, integral_same, zero_pow (by decide), zero_mul]
  have hsq := signal_sq_integrable n β hβ
  have hbound :
      (∫ t in (0 : ℝ)..β, (2 * β * sineProbe β n) *
        (cos (β - t) * zeroSignalThrough n β t)) ≤
      ∫ t in (0 : ℝ)..β, β ^ 2 * zeroSignalThrough n β t ^ 2 + sineProbe β n ^ 2 := by
    apply integral_mono_on hβ (hi.const_mul _) ((hsq.const_mul _).add intervalIntegrable_const)
    intro t _
    have hprod := mul_le_mul_of_nonneg_left (Real.cos_sq_le_one (β - t))
      (sq_nonneg (β * zeroSignalThrough n β t))
    nlinarith only [hprod,
      sq_nonneg (β * (cos (β - t) * zeroSignalThrough n β t) - sineProbe β n)]
  rw [intervalIntegral.integral_const_mul, hp,
    intervalIntegral.integral_add (hsq.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    at hbound
  apply le_of_mul_le_mul_left _ hβpos
  nlinarith only [hbound]

private theorem sineProbe_energy {N n : ℕ} (hN : 1 ≤ N) (hn : n ∈ Ico N (2 * N))
    {β : ℝ} (hβ : β ∈ Set.Icc 0 π) :
    (N : ℝ) ^ 3 * sineProbe β n ^ 2 ≤ π * ∫ v in (0 : ℝ)..32 * N, C n v ^ 2 := by
  obtain ⟨hnLower, hnUpper⟩ := mem_Ico.mp hn
  have hheight : 0 < height n := by unfold height; positivity
  have hNReal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hnLowerReal : (N : ℝ) ≤ n := by exact_mod_cast hnLower
  have hnUpperReal : (n : ℝ) < 2 * (N : ℝ) := by exact_mod_cast hnUpper
  have hheightLower : (N : ℝ) ≤ height n := by unfold height; linarith only [hnLowerReal]
  have hheightUpper : height n ≤ 4 * (N : ℝ) := by
    unfold height
    linarith only [hnUpperReal, hNReal]
  have hcutoff : β * height n ≤ 32 * (N : ℝ) := by
    calc
      _ ≤ 4 * height n := mul_le_mul_of_nonneg_right (hβ.2.trans pi_lt_four.le) hheight.le
      _ ≤ _ := by linarith only [hheightUpper, hNReal]
  have hchange : (∫ t in (0 : ℝ)..β, zeroSignalThrough n β t ^ 2) =
      (∫ v in (0 : ℝ)..β * height n, C n v ^ 2) / height n ^ 3 := by
    calc
      _ = ∫ t in (0 : ℝ)..β, C n (t * height n) ^ 2 / height n ^ 2 := by
        apply integral_congr
        rw [Set.uIcc_of_le hβ.1]
        intro t ht
        dsimp only
        rw [zeroSignalThrough_eq_raw n ht.2, div_pow]
      _ = _ := by
        rw [intervalIntegral.integral_div,
          integral_comp_mul_right (fun v ↦ C n v ^ 2) hheight.ne', zero_mul, smul_eq_mul]
        ring
  have hraw_nonneg : 0 ≤ ∫ v in (0 : ℝ)..β * height n, C n v ^ 2 :=
    integral_nonneg (mul_nonneg hβ.1 hheight.le) (fun _ _ ↦ sq_nonneg _)
  calc
    _ ≤ height n ^ 3 * sineProbe β n ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hheightLower 3) (sq_nonneg _)
    _ ≤ β * ∫ v in (0 : ℝ)..β * height n, C n v ^ 2 := by
      have hproj := sineProbe_sq_le hβ.1 n
      rw [hchange, ← mul_div_assoc] at hproj
      exact (mul_comm _ _).trans_le ((le_div_iff₀ (pow_pos hheight _)).mp hproj)
    _ ≤ π * ∫ v in (0 : ℝ)..β * height n, C n v ^ 2 :=
      mul_le_mul_of_nonneg_right hβ.2 hraw_nonneg
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (integral_mono_interval le_rfl (mul_nonneg hβ.1 hheight.le) hcutoff
        (ae_of_all _ fun _ ↦ sq_nonneg _) (raw_sq_integrable n _ (by positivity))) pi_pos.le

private theorem sineProbe_block_energy {N : ℕ} (hN : 1 ≤ N) {B : ℝ} (hB : 0 ≤ B)
    (h : UnitMass (32 * N) B) (β : ℕ → ℝ) (hβ : ∀ n ∈ Ico N (2 * N), β n ∈ Set.Icc 0 π) :
    (∑ n ∈ Ico N (2 * N), sineProbe (β n) n ^ 2) ≤ 44800000 * π * B ^ 2 := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have ht : (0 : ℝ) ≤ 32 * N := by positivity
  have hi := fun n ↦ raw_sq_integrable n _ ht
  apply le_of_mul_le_mul_left _ (pow_pos hn 3)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ n ∈ Ico N (2 * N), π * ∫ v in (0 : ℝ)..32 * N, C n v ^ 2 :=
      sum_le_sum fun n hn ↦ sineProbe_energy hN hn (hβ n hn)
    _ = π * ∫ v in (0 : ℝ)..32 * N, ∑ n ∈ Ico N (2 * N), C n v ^ 2 := by
      rw [← Finset.mul_sum, intervalIntegral.integral_finsetSum (fun n _ ↦ hi n)]
    _ ≤ π * ∫ _ in (0 : ℝ)..32 * N, 1400000 * (N : ℝ) ^ 2 * B ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ pi_pos.le
      apply integral_mono_on ht _ intervalIntegrable_const
      · exact fun _ hv ↦ anchor_energy hN hB h hv.1 hv.2
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
        exact integrable_finsetSum _ fun n _ ↦ (hi n).1
    _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

/-- The dyadic energy bound is uniform over independent endpoint choices at every anchor. -/
theorem sineProbe_energy_log_sq :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ β : ℕ → ℝ,
      (∀ n ∈ Ico N (2 * N), β n ∈ Set.Icc 0 π) →
        (∑ n ∈ Ico N (2 * N), sineProbe (β n) n ^ 2) ≤ K * (log N) ^ 2 := by
  obtain ⟨A, hA, ha⟩ := eventually_unitMass
  have hApos : 0 < A := by linarith
  refine ⟨44800000 * π * A ^ 2, by positivity, ?_⟩
  filter_upwards [ha, eventually_ge_atTop (1 : ℕ)] with N h hn
  intro β hβ
  exact (sineProbe_block_energy hn (zero_le_one.trans h.1) h.2 β hβ).trans_eq (by ring)

/-- Each exceptional anchor can use its own endpoint to attain the threshold. -/
theorem sineProbe_exception_count {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ S ⊆ Ico N (2 * N),
      (∀ n ∈ S, ∃ β ∈ Set.Icc 0 π, δ ≤ |sineProbe β n|) →
        (S.card : ℝ) ≤ K * (log N) ^ 2 := by
  obtain ⟨A, hA, ha⟩ := sineProbe_energy_log_sq
  refine ⟨A / δ ^ 2, by positivity, ?_⟩
  filter_upwards [ha] with N h
  intro S hS hlarge
  have hex (n : ℕ) : ∃ β ∈ Set.Icc 0 π, n ∈ S → δ ≤ |sineProbe β n| := by
    by_cases hn : n ∈ S
    · obtain ⟨β, hβ, hlarge⟩ := hlarge n hn
      exact ⟨β, hβ, fun _ ↦ hlarge⟩
    · exact ⟨0, ⟨le_rfl, pi_pos.le⟩, fun hm ↦ (hn hm).elim⟩
  choose β hβ hthreshold using hex
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc
    _ = ∑ _ ∈ S, δ ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ S, sineProbe (β n) n ^ 2 := by
      apply sum_le_sum
      intro n hn
      exact sq_le_sq.mpr (by rw [abs_of_pos hd]; exact hthreshold n hn)
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ ↦ sq_nonneg _)).trans
      (h β fun n _ ↦ hβ n)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.sineProbe_energy_log_sq' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.sineProbe_energy_log_sq

/-- info: 'LegendreConjecture.OneSidedZeros.sineProbe_exception_count' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.sineProbe_exception_count
