module

public import LegendreConjecture.PointwiseAverage
public import Mathlib.NumberTheory.PrimeCounting
import all LegendreConjecture.DensityTransfer
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer the short-interval Brun–Titchmarsh estimate to linear offset bins. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter Real Finset

/-- External input from Iwaniec, *On the Brun–Titchmarsh theorem*, Theorem 14 and the
exponent pair `(1/2, 1/2)` on p. 121 (doi:10.2969/jmsj/03410095). We use the range
`1/3 < θ < 1/2`. Prime counts at real arguments use floors, so the interval is
open on the left and closed on the right. -/
@[expose] def IwaniecShortIntervals : Prop :=
  ∀ θ : ℝ, 1 / 3 < θ → θ < 1 / 2 → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ a : ℝ in atTop,
      (Nat.primeCounting ⌊a + a ^ θ⌋₊ : ℝ) - Nat.primeCounting ⌊a⌋₊ <
        ((2 + δ) / (5 * θ / 3 - 2 / 9)) * (a ^ θ / log a)

private theorem iwaniec_closed_short_intervals (hi : IwaniecShortIntervals) {b : ℝ}
    (hb : 36 / 11 < b) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 / 2 ∧ ∀ᶠ a : ℕ in atTop, ∀ T : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧ a ≤ p ∧ (p : ℝ) ≤ a + (a : ℝ) ^ θ) →
      (T.card : ℝ) * log a ≤ b * (a : ℝ) ^ θ := by
  let c : ℝ := (36 / 11 + b) / 2
  have hc : 36 / 11 < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  have hc₀ : 0 < c := by linarith
  have hcden : 0 < 1 + 5 / 3 * c := by positivity
  let d : ℝ := min (1 / 12) ((11 / 18 * c - 2) / (1 + 5 / 3 * c))
  have hd : 0 < d := lt_min (by norm_num) (div_pos (by linarith) hcden)
  have hdmax : d ≤ 1 / 12 := min_le_left _ _
  have hdc : d * (1 + 5 / 3 * c) ≤ 11 / 18 * c - 2 :=
    (le_div_iff₀ hcden).mp (min_le_right _ _)
  let θ : ℝ := 1 / 2 - d
  have hθ : 1 / 3 < θ := by dsimp [θ]; linarith
  have hθ' : θ < 1 / 2 := by dsimp [θ]; linarith
  have ht : 0 < θ := by linarith
  have hcoeff : (2 + d) / (5 * θ / 3 - 2 / 9) ≤ c := by
    apply (div_le_iff₀ (by linarith : 0 < 5 * θ / 3 - 2 / 9)).2
    dsimp [θ]
    nlinarith only [hdc]
  refine ⟨θ, ht, hθ', ?_⟩
  have hshort := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (hi θ hθ hθ' d hd)
  have hend := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_atTop ht).def (sub_pos.mpr hcb))
  filter_upwards [hshort, hend, eventually_ge_atTop (2 : ℕ)] with a ha hae ha₂
  intro T hT
  have halog : 0 < log (a : ℝ) := log_pos (by exact_mod_cast (show 1 < a by omega))
  have hpow : 0 ≤ (a : ℝ) ^ θ := rpow_nonneg (Nat.cast_nonneg _) _
  change ‖log (a : ℝ)‖ ≤ (b - c) * ‖(a : ℝ) ^ θ‖ at hae
  rw [Real.norm_of_nonneg halog.le, Real.norm_of_nonneg hpow] at hae
  rw [Nat.floor_natCast] at ha
  let upper := ⌊(a : ℝ) + (a : ℝ) ^ θ⌋₊
  have hau : a ≤ upper := Nat.le_floor (le_add_of_nonneg_right hpow)
  have hsubset : T.erase a ⊆ upper.primesLE \ a.primesLE := by
    intro p hp
    obtain ⟨hp', hpa, hpu⟩ := hT p (mem_of_mem_erase hp)
    have hap : a < p := lt_of_le_of_ne hpa (ne_of_mem_erase hp).symm
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hpu, hp'⟩,
      fun h ↦ (Nat.mem_primesLE.mp h).1.not_gt hap⟩
  have hcard : ((T.erase a).card : ℝ) ≤
      (Nat.primeCounting upper : ℝ) - Nat.primeCounting a := by
    have hsub := card_sdiff_add_card_eq_card (Nat.primesLE_mono hau)
    rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hsub
    have hle : ((T.erase a).card : ℝ) ≤ (upper.primesLE \ a.primesLE).card := by
      exact_mod_cast (card_le_card hsubset)
    have hsub' : ((upper.primesLE \ a.primesLE).card : ℝ) + Nat.primeCounting a =
        Nat.primeCounting upper := by exact_mod_cast hsub
    linarith only [hle, hsub']
  have hleft : (T.card : ℝ) ≤ ((T.erase a).card : ℝ) + 1 := by
    have hle : T.card ≤ (T.erase a).card + 1 := by
      simpa only [sdiff_singleton_eq_erase, card_singleton] using
        (card_le_card_sdiff_add_card (s := T) (t := {a}))
    exact_mod_cast hle
  change (Nat.primeCounting upper : ℝ) - Nat.primeCounting a < _ at ha
  have hopen := (mul_lt_mul_of_pos_right (lt_of_le_of_lt hcard ha) halog).le
  rw [← mul_div_assoc, div_mul_cancel₀ _ halog.ne'] at hopen
  calc
    (T.card : ℝ) * log a ≤ (((T.erase a).card : ℝ) + 1) * log a :=
      mul_le_mul_of_nonneg_right hleft halog.le
    _ = ((T.erase a).card : ℝ) * log a + log a := by ring
    _ ≤ c * (a : ℝ) ^ θ + (b - c) * (a : ℝ) ^ θ :=
      add_le_add (hopen.trans (mul_le_mul_of_nonneg_right hcoeff hpow)) hae
    _ = b * (a : ℝ) ^ θ := by ring

/-- For each fixed positive width the linear-bin mass is eventually at most
`(36/11) * w + ε`, uniformly in the bin's position. -/
theorem iwaniec_linear_bins (hi : IwaniecShortIntervals) {w ε : ℝ} (hw : 0 < w) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ, ∀ x : ℝ,
      (∀ p ∈ S, p.Prime ∧ (n : ℝ) ^ 2 / 2 ≤ p ∧ (p : ℝ) ≤ 2 * (n : ℝ) ^ 2 ∧
        x ≤ linearOffset n p ∧ linearOffset n p ≤ x + w) →
      (S.card : ℝ) * (2 * log n / n) ≤ (36 / 11) * w + ε := by
  let b : ℝ := 36 / 11 + ε / (2 * w)
  let c : ℝ := (36 / 11 + b) / 2
  have hb' : 36 / 11 < b := by
    exact lt_add_of_pos_right _ (by positivity : 0 < ε / (2 * w))
  have hc' : 36 / 11 < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  have hb : 0 < b := by linarith
  have hc : 0 < c := by linarith
  let d : ℝ := ε / (2 * b)
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨θ, ht, ht', hshort⟩ := iwaniec_closed_short_intervals hi hc'
  obtain ⟨N, hN⟩ := eventually_atTop.mp hshort
  have hlog := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (b / (2 * (b - c)))
  have hpow := ((tendsto_rpow_atTop (show 0 < 1 - 2 * θ by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop ((2 : ℝ) ^ θ / d)
  filter_upwards [eventually_ge_atTop (max N 2), hlog, hpow] with n hn hnlog hnpow
  intro S x hS
  have hn₂ : 2 ≤ n := (le_max_right N 2).trans hn
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (zero_lt_two.trans_le hn₂)
  change b / (2 * (b - c)) ≤ log n at hnlog
  change (2 : ℝ) ^ θ / d ≤ (n : ℝ) ^ (1 - 2 * θ) at hnpow
  have hwidth : (2 * (n : ℝ) ^ 2) ^ θ ≤ d * n := by
    have hsquare : ((n : ℝ) ^ 2) ^ θ = (n : ℝ) ^ (2 * θ) := by
      simpa only [Nat.cast_ofNat] using (rpow_natCast_mul hn0.le 2 θ).symm
    rw [mul_rpow (by norm_num) (sq_nonneg _), hsquare]
    calc
      (2 : ℝ) ^ θ * (n : ℝ) ^ (2 * θ) ≤
          (d * (n : ℝ) ^ (1 - 2 * θ)) * (n : ℝ) ^ (2 * θ) :=
        mul_le_mul_of_nonneg_right (by
          rw [mul_comm d]
          exact (div_le_iff₀ hd).mp hnpow) (rpow_nonneg hn0.le _)
      _ = d * n := by rw [mul_assoc, ← rpow_add hn0, sub_add_cancel, rpow_one]
  let L := squareCenter n + x * n
  let U := L + w * n + d * n
  have hlower (p : ℕ) (hp : p ∈ S) : L ≤ (p : ℝ) := by
    dsimp [L]
    linarith only [(le_div_iff₀ hn0).mp (hS p hp).2.2.2.1]
  have hupper (p : ℕ) (hp : p ∈ S) : (p : ℝ) ≤ L + w * n := by
    dsimp [L]
    nlinarith only [(div_le_iff₀ hn0).mp (hS p hp).2.2.2.2]
  have hLU : L ≤ U := by
    dsimp [U]
    linarith only [mul_nonneg hw.le hn0.le, mul_nonneg hd.le hn0.le]
  have hmass : (S.card : ℝ) * (2 * log n) ≤ b * (U - L) := by
    refine greedy_window_bound S (fun a ↦ (a : ℝ) ^ θ) hb.le hLU hlower ?_ ?_
    · intro a ha
      exact ⟨rpow_nonneg (Nat.cast_nonneg a) _,
        add_le_add (hupper a ha)
          ((rpow_le_rpow (Nat.cast_nonneg a) (hS a ha).2.2.1 ht.le).trans hwidth)⟩
    · intro a ha T hTS hT
      have halower := (hS a ha).2.1
      have hNa : N ≤ a := by
        have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
          nlinarith only [mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ n by exact_mod_cast hn₂)
            hn0.le]
        exact ((le_max_left N 2).trans hn).trans (by exact_mod_cast hnn.trans halower)
      have hloga := log_le_log (show 0 < (n : ℝ) ^ 2 / 2 by positivity) halower
      rw [log_div (pow_ne_zero _ hn0.ne') (by norm_num), log_pow] at hloga
      simp only [Nat.cast_ofNat] at hloga
      have hloglower : 2 * log n - 1 ≤ log a := by
        linarith only [hloga, log_le_sub_one_of_pos (x := 2) (by norm_num)]
      have hlogscale : c * (2 * log n) ≤ b * log a := by
        have hbudget := (div_le_iff₀ (mul_pos (by norm_num) (sub_pos.mpr hcb))).mp hnlog
        nlinarith only [hbudget, mul_le_mul_of_nonneg_left hloglower hb.le]
      have hcount := hN a hNa T (fun p hp ↦ ⟨(hS p (hTS hp)).1, hT p hp⟩)
      apply (mul_le_mul_iff_right₀ hc).mp
      nlinarith only [mul_le_mul_of_nonneg_left hlogscale (Nat.cast_nonneg (α := ℝ) T.card),
        mul_le_mul_of_nonneg_left hcount hb.le]
  have hbwidth : b * w = (36 / 11) * w + ε / 2 := by
    dsimp [b]
    have hnz : (2 * w) ≠ 0 := by positivity
    calc
      (36 / 11 + ε / (2 * w)) * w = (36 / 11) * w + (ε / (2 * w)) * (2 * w) / 2 := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hnz]
  have hdwidth : b * d = ε / 2 := by
    dsimp [d]
    have hnz : (2 * b) ≠ 0 := by positivity
    calc
      b * (ε / (2 * b)) = (ε / (2 * b)) * (2 * b) / 2 := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hnz]
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hn0).2
  calc
    (S.card : ℝ) * (2 * log n) ≤ b * (U - L) := hmass
    _ = (b * w + b * d) * n := by dsimp [U]; ring
    _ = ((36 / 11) * w + ε) * n := by rw [hbwidth, hdwidth]; ring

theorem iwaniec_linear_density_bound (hi : IwaniecShortIntervals) :
    LinearDensityBound (3273 / 1000) := by
  let ε : ℝ := (3273 / 1000 - 36 / 11) / 2048
  filter_upwards [iwaniec_linear_bins hi (show (0 : ℝ) < 1 / 2048 by norm_num)
    (show 0 < ε by norm_num [ε])] with n h
  intro S hS x
  let T := S.filter (fun p ↦ x ≤ linearOffset n p ∧ linearOffset n p ≤ x + 1 / 2048)
  have hT := h T x (fun p hp ↦ by
    obtain ⟨hpS, hp₁, hp₂⟩ := mem_filter.mp hp
    obtain ⟨hprime, hlower, hupper⟩ := hS p hpS
    refine ⟨hprime, ?_, by exact_mod_cast hupper, hp₁, hp₂⟩
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    rw [mul_comm]
    exact_mod_cast hlower)
  change (∑ _p ∈ T, 2 * log n / n) ≤ (3273 / 1000) / 2048
  rw [sum_const, nsmul_eq_mul]
  exact hT.trans (by norm_num [ε])

theorem iwaniec_pointwise_average_lt_three_fifths (rh : RiemannHypothesis)
    (hi : IwaniecShortIntervals) :
    ∀ᶠ n : ℕ in atTop, cutoffAverage n + centralPrimeMass n < 3 / 5 := by
  filter_upwards [pointwise_average_of_density rh (by norm_num) (iwaniec_linear_density_bound hi)
    (show (0 : ℝ) < 1 / 20000 by norm_num), eventual_log_window (D := 1) le_rfl] with n ha hs
  have hu := div_le_self (by norm_num : (0 : ℝ) ≤ 1 / 20000) (one_le_pow₀ hs.1 (n := 3))
  linarith only [ha, hu]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.iwaniec_linear_bins' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.iwaniec_linear_bins

/-- info: 'LegendreConjecture.OneSidedZeros.iwaniec_linear_density_bound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.iwaniec_linear_density_bound

/-- info: 'LegendreConjecture.OneSidedZeros.iwaniec_pointwise_average_lt_three_fifths' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.iwaniec_pointwise_average_lt_three_fifths
