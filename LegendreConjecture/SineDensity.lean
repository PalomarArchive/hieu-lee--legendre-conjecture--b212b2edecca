module

public import LegendreConjecture.ExplicitFormulaError
import LegendreConjecture.BroadMass
import LegendreConjecture.HarmonicSieve
import LegendreConjecture.LinearOffset
import LegendreConjecture.LocalPowers
import LegendreConjecture.LocalPrimeWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform upper bounds for the prime-side mass of bounded logarithmic bins. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter Finset Real

private theorem sieve_bin_count {n A L : ℕ} {T : Finset ℕ} {b δ : ℝ}
    (hn : 1 ≤ n) (hA : n ≤ A) (hδ : 0 < δ)
    (hlog : 8 / δ ≤ log n) (hL : (L : ℝ) ≤ b * n)
    (hT : T ⊆ (Ioc A (A + L)).filter Nat.Prime) :
    (T.card : ℝ) * (2 * log n / n) ≤ 4 * (b + δ) := by
  let G := sieveHarmonic n.sqrt
  have hG : log n ≤ 2 * G := log_le_twice_sieveHarmonic n
  have hG0 : 0 < G := by linarith only [hG, hlog, div_pos (by norm_num : (0:ℝ) < 8) hδ]
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hR : 1 ≤ n.sqrt := Nat.le_sqrt'.mpr (by simpa using hn)
  have hRA : n.sqrt ≤ A := (Nat.sqrt_le_self n).trans hA
  have hsieve := card_primes_Ioc_mul_harmonic_sq_le (H := L) hR hRA
  change _ ≤ (L : ℝ) * G + (2 * (n.sqrt : ℝ)) ^ 2 at hsieve
  have hcard : (T.card : ℝ) ≤ ((Ioc A (A + L)).filter Nat.Prime).card := by
    exact_mod_cast card_le_card hT
  have hleft := (mul_le_mul_of_nonneg_right hcard (sq_nonneg G)).trans hsieve
  have hsquare : (n.sqrt : ℝ) ^ 2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  have hround : 4 ≤ δ * G := by
    have hmul := mul_le_mul_of_nonneg_left hG hδ.le
    linarith only [hmul, (div_le_iff₀ hδ).mp hlog]
  have hcount : (T.card : ℝ) * G ≤ (b + δ) * n := by
    apply (mul_le_mul_iff_right₀ hG0).mp
    nlinarith only [hleft, hsquare, mul_le_mul_of_nonneg_right hL hG0.le,
      mul_le_mul_of_nonneg_right hround hn0.le]
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hn0).mpr
  have htransfer := mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg (α := ℝ) T.card)
  nlinarith only [hcount, htransfer]

/-- For any fixed bounded logarithmic window, a bin of width `w` has prime-side weight
at most `4 * w + ε` for all sufficiently large square centers. -/
theorem probe_bin_mass {η : ℝ → ℝ} (hη : SmoothBump η) {D w ε : ℝ}
    (hD : 2 ≤ D) (hw : 0 < w) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ S ⊆ primeTerms n, ∀ x : ℝ,
      (∀ m ∈ S, |logOffset n m| ≤ D ∧ x ≤ logOffset n m ∧ logOffset n m ≤ x + w) →
      (∑ m ∈ S, primeWeight η n m) ≤ 4 * w + ε := by
  classical
  obtain ⟨C, hC, hweight⟩ := local_prime_weight hη
  let H := 8 * D
  let δ := ε / 20
  have hH : 2 ≤ H := by dsimp [H]; linarith only [hD]
  have hH0 : 0 < H := by linarith only [hH]
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hweight, hnat.eventually_ge_atTop (100 * H),
    hnat.eventually_ge_atTop (100 * H ^ 2 / δ), hnat.eventually_ge_atTop (1 / δ),
    (tendsto_log_atTop.comp hnat).eventually_ge_atTop (8 / δ),
    eventually_log_power_le 1 (show 0 < 3 * C * H ^ 2 / δ by positivity),
    eventually_log_power_le 2 (show 0 < 1000 * H / δ by positivity)]
    with n hweight hn hlinear hround hlog hprimeErr hpowerErr
  intro S hS x hbin
  have hn1 : (1 : ℝ) ≤ n := by linarith only [hn, hH]
  have hn1' : 1 ≤ n := by exact_mod_cast hn1
  have hn0 : 0 < (n : ℝ) := by linarith only [hn1]
  have hsmall : 100 * H ^ 2 / (n : ℝ) ≤ δ :=
    (div_le_iff₀ hn0).mpr (by
      simpa only [mul_comm (n : ℝ) δ] using (div_le_iff₀ hδ).mp hlinear)
  have hδn : 1 ≤ δ * (n : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hδ).mp hround
  have hclose (m : ℕ) (hm : m ∈ S) :
      |(m : ℝ) - squareCenter n| ≤ H * n ∧ |logOffset n m - linearOffset n m| ≤ δ := by
    have hm1 : 1 ≤ m := (mem_Icc.mp (hS hm)).1
    have hc := linear_offset_control hm1 hH hn
    have hlin := hc.1 (by dsimp [H]; linarith only [(hbin m hm).1])
    refine ⟨?_, (hc.2 hlin).2.trans hsmall⟩
    rwa [linearOffset, abs_div, abs_of_pos hn0, div_le_iff₀ hn0] at hlin
  have hpowers : (∑ m ∈ S.filter (fun m ↦ ¬ m.Prime), primeWeight η n m) ≤ δ := by
    refine (local_nonprime_weight hη.toBumpBounds hH hn _ (fun m hm ↦
      ⟨(mem_filter.mp hm).2, (hclose m (mem_filter.mp hm).1).1⟩)).trans ?_
    apply (div_le_iff₀ hn0).mpr
    calc
      1000 * H * (log n)^2 = δ * (1000 * H / δ * (log n)^2) := by
        field_simp [hδ.ne']
      _ ≤ δ * n := mul_le_mul_of_nonneg_left hpowerErr hδ.le
  have hprimes : (∑ m ∈ S.filter Nat.Prime, primeWeight η n m) ≤ 4 * (w + 4 * δ) + δ := by
    let T := S.filter Nat.Prime
    change (∑ m ∈ T, primeWeight η n m) ≤ _
    by_cases hT : T.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hT, sum_empty]
      positivity
    let a := T.min' hT
    let A := a - 1
    let v := min (w + 2 * δ) (2 * H)
    let L := ⌊v * (n : ℝ)⌋₊ + 1
    have ha : a ∈ S := (mem_filter.mp (min'_mem T hT)).1
    have hv : 0 ≤ v := le_min (by positivity) (by positivity)
    have hA : n ≤ A := by
      have hr := mul_le_mul_of_nonneg_right
        (show H ≤ (n : ℝ) - 1 by linarith only [hn, hH]) hn0.le
      have hdist := (abs_le.mp (hclose a ha).1).1
      rw [squareCenter] at hdist
      have han : (n : ℝ) + 1 ≤ a := by nlinarith only [hr, hdist, hn1]
      have han' : n + 1 ≤ a := by exact_mod_cast han
      dsimp [A]
      omega
    have hsub : T ⊆ (Ioc A (A + L)).filter Nat.Prime := by
      intro p hp
      obtain ⟨hpS, hpPrime⟩ := mem_filter.mp hp
      have hap : a ≤ p := min'_le T p hp
      have hlin : linearOffset n p - linearOffset n a ≤ w + 2 * δ := by
        linarith only [(hbin a ha).2.1, (hbin p hpS).2.2,
          (abs_le.mp (hclose a ha).2).2, (abs_le.mp (hclose p hpS).2).1]
      have hspan : (p : ℝ) - a ≤ v * n := by
        rw [min_mul_of_nonneg _ _ hn0.le]
        apply le_min
        · rw [linearOffset, linearOffset, ← sub_div, sub_sub_sub_cancel_right] at hlin
          exact (div_le_iff₀ hn0).mp hlin
        · linarith only [(abs_le.mp (hclose a ha).1).1, (abs_le.mp (hclose p hpS).1).2]
      have hspan' : p - a ≤ ⌊v * (n : ℝ)⌋₊ := Nat.le_floor (by
        rwa [Nat.cast_sub hap])
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, hpPrime⟩
      · dsimp [A] at hA ⊢
        omega
      · dsimp [A] at hA
        dsimp [A, L]
        omega
    have hL : (L : ℝ) ≤ v * n + 1 := by
      simp only [L, Nat.cast_add, Nat.cast_one]
      exact add_le_add (Nat.floor_le (mul_nonneg hv hn0.le)) le_rfl
    have hLbin : (L : ℝ) ≤ (w + 3 * δ) * n := by
      have hvbin : v ≤ w + 2 * δ := min_le_left _ _
      nlinarith only [hL, hδn, mul_le_mul_of_nonneg_right hvbin hn0.le]
    have hcard : (T.card : ℝ) ≤ 3 * H * n := by
      have hc : T.card ≤ L := by
        simpa [Nat.card_Ioc] using card_le_card (hsub.trans (filter_subset _ _))
      have hc' : (T.card : ℝ) ≤ L := by exact_mod_cast hc
      have hHn := mul_le_mul_of_nonneg_right hH hn0.le
      have hvlocal : v ≤ 2 * H := min_le_right _ _
      nlinarith only [hc', hL, hHn, hn1, mul_le_mul_of_nonneg_right hvlocal hn0.le]
    have hmain := sieve_bin_count hn1' hA hδ hlog hLbin hsub
    calc
      (∑ m ∈ T, primeWeight η n m) ≤
          ∑ _ ∈ T, (2 * log n / n + C * H * log n / (n : ℝ)^2) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpS, hpPrime⟩ := mem_filter.mp hp
        have hoff : |logOffset n p| ≤ 8 * H := (hbin p hpS).1.trans
          (by dsimp [H]; linarith only [hD])
        have hbound := hweight p H hpPrime hH hn (hclose p hpS).1 hoff
        linarith only [(abs_le.mp hbound).2]
      _ = (T.card : ℝ) * (2 * log n / n) +
            (T.card : ℝ) * (C * H * log n / (n : ℝ)^2) := by
        rw [sum_const, nsmul_eq_mul, mul_add]
      _ ≤ 4 * ((w + 3 * δ) + δ) + 3 * H * n * (C * H * log n / (n : ℝ)^2) :=
        add_le_add hmain (mul_le_mul_of_nonneg_right hcard
          (by positivity [log_natCast_nonneg n]))
      _ ≤ 4 * (w + 4 * δ) + δ := by
        rw [show w + 3 * δ + δ = w + 4 * δ by ring,
          show 3 * H * n * (C * H * log n / (n : ℝ)^2) =
            3 * C * H ^ 2 * log n / n by field_simp [hn0.ne']]
        apply add_le_add le_rfl
        apply (div_le_iff₀ hn0).mpr
        simp only [pow_one] at hprimeErr
        calc
          3 * C * H ^ 2 * log n = δ * (3 * C * H ^ 2 / δ * log n) := by field_simp [hδ.ne']
          _ ≤ δ * n := mul_le_mul_of_nonneg_left hprimeErr hδ.le
  rw [← sum_filter_add_sum_filter_not S Nat.Prime]
  dsimp [δ] at hprimes hpowers
  linarith only [hprimes, hpowers, he]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.probe_bin_mass' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.probe_bin_mass
