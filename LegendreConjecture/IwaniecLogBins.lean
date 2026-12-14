module

public import LegendreConjecture.IwaniecBins
public import LegendreConjecture.LocalPrimeWeight
import LegendreConjecture.BroadMass
import LegendreConjecture.LinearOffset
import LegendreConjecture.LocalPowers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer the Iwaniec bound from linear bins to weighted logarithmic bins. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter Finset Real

/-- The linear-bin count bounds logarithmic bin mass on every fixed window.
The change of offset, the weight approximation, and the nonprime terms
each contribute a vanishing error. -/
theorem iwaniec_log_bin_mass (hi : IwaniecShortIntervals) {η : ℝ → ℝ} (hη : SmoothBump η)
    {D w ε : ℝ} (hD : 2 ≤ D) (hw : 0 < w) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ S ⊆ primeTerms n, ∀ x : ℝ,
      (∀ m ∈ S, |logOffset n m| ≤ D ∧ x ≤ logOffset n m ∧ logOffset n m ≤ x + w) →
      (∑ m ∈ S, primeWeight η n m) ≤ (36 / 11) * w + ε := by
  classical
  obtain ⟨C, hC, hweight⟩ := local_prime_weight hη
  let H := 8 * D
  let δ := ε / 10
  let A := (36 / 11) * (w + 2 * δ) + δ
  have hH : 2 ≤ H := by dsimp [H]; linarith only [hD]
  have hH0 : 0 < H := by linarith only [hH]
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [iwaniec_linear_bins hi (show 0 < w + 2 * δ by positivity) hδ,
    hweight, hnat.eventually_ge_atTop (100 * H), hnat.eventually_ge_atTop (100 * H ^ 2 / δ),
    hnat.eventually_ge_atTop (A * C * H / (2 * δ)),
    eventually_log_power_le 2 (show 0 < 1000 * H / δ by positivity)]
    with n hcount hweight hn hlinear hweightErr hpowerErr
  intro S hS x hbin
  have hn0 : 0 < (n : ℝ) := by linarith only [hn, hH]
  have hsmall : 100 * H ^ 2 / (n : ℝ) ≤ δ :=
    (div_le_iff₀ hn0).mpr (by
      simpa only [mul_comm (n : ℝ) δ] using (div_le_iff₀ hδ).mp hlinear)
  have hclose (m : ℕ) (hm : m ∈ S) :
      |(m : ℝ) - squareCenter n| ≤ H * n ∧ |logOffset n m - linearOffset n m| ≤ δ := by
    have hc := linear_offset_control (mem_Icc.mp (hS hm)).1 hH hn
    have hlin := hc.1 (by dsimp [H]; linarith only [(hbin m hm).1])
    refine ⟨?_, (hc.2 hlin).2.trans hsmall⟩
    rwa [linearOffset, abs_div, abs_of_pos hn0, div_le_iff₀ hn0] at hlin
  have hband (m : ℕ) (hm : m ∈ S) : (n : ℝ)^2 / 2 ≤ m ∧ (m : ℝ) ≤ 2 * (n : ℝ)^2 := by
    have hlo := mul_le_mul_of_nonneg_right (show H ≤ (n : ℝ) / 2 by linarith only [hn, hH]) hn0.le
    have hhi := mul_le_mul_of_nonneg_right (show H + 2 ≤ (n : ℝ) by linarith only [hn, hH]) hn0.le
    have hdist := abs_le.mp (hclose m hm).1
    rw [squareCenter] at hdist
    constructor
    · nlinarith only [hdist.1, hlo, hn0]
    · nlinarith only [hdist.2, hhi, hn, hH]
  have hpowers : (∑ m ∈ S.filter (fun m ↦ ¬ m.Prime), primeWeight η n m) ≤ δ := by
    refine (local_nonprime_weight hη.toBumpBounds hH hn _ (fun m hm ↦
      ⟨(mem_filter.mp hm).2, (hclose m (mem_filter.mp hm).1).1⟩)).trans ?_
    apply (div_le_iff₀ hn0).mpr
    calc
      1000 * H * (log n)^2 = δ * (1000 * H / δ * (log n)^2) := by
        field_simp [hδ.ne']
      _ ≤ δ * n := mul_le_mul_of_nonneg_left hpowerErr hδ.le
  let T := S.filter Nat.Prime
  have hmain : (T.card : ℝ) * (2 * log n / n) ≤ A := by
    refine hcount T (x - δ) (fun p hp ↦ ?_)
    obtain ⟨hpS, hpPrime⟩ := mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := hband p hpS
    obtain ⟨_, hx, hxw⟩ := hbin p hpS
    obtain ⟨hel, her⟩ := abs_le.mp (hclose p hpS).2
    exact ⟨hpPrime, hlo, hhi, by linarith only [hx, her], by linarith only [hxw, hel]⟩
  let r := C * H / (2 * (n : ℝ))
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hErr : A * r ≤ δ := by
    rw [show A * r = (A * C * H) / (2 * (n : ℝ)) by dsimp [r]; ring]
    apply (div_le_iff₀ (show 0 < 2 * (n : ℝ) by positivity)).mpr
    calc
      A * C * H ≤ (n : ℝ) * (2 * δ) :=
        (div_le_iff₀ (show 0 < 2 * δ by positivity)).mp hweightErr
      _ = δ * (2 * (n : ℝ)) := by ring
  have hprimes : (∑ p ∈ T, primeWeight η n p) ≤ A + δ := calc
    _ ≤ ∑ _ ∈ T, (2 * log n / n) * (1 + r) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpS, hpPrime⟩ := mem_filter.mp hp
      have hoff : |logOffset n p| ≤ 8 * H :=
        (hbin p hpS).1.trans (by dsimp [H]; linarith only [hD])
      have hbound := hweight p H hpPrime hH hn (hclose p hpS).1 hoff
      rw [show (2 * log n / n) * (1 + r) = 2 * log n / n + C * H * log n / (n : ℝ)^2 by
        dsimp [r]; field_simp [hn0.ne']]
      linarith only [(abs_le.mp hbound).2]
    _ = (T.card : ℝ) * (2 * log n / n) * (1 + r) := by
      rw [sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ A * (1 + r) := mul_le_mul_of_nonneg_right hmain (by positivity)
    _ ≤ A + δ := by rw [mul_add, mul_one]; exact add_le_add le_rfl hErr
  rw [← sum_filter_add_sum_filter_not S Nat.Prime]
  change (∑ p ∈ T, primeWeight η n p) + _ ≤ _
  dsimp [A, δ] at hprimes hpowers
  linarith only [hprimes, hpowers, he]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.iwaniec_log_bin_mass' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.iwaniec_log_bin_mass
