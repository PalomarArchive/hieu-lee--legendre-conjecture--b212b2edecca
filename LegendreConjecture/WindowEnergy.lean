module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Second-moment bounds for finite sine sums from cosine row bounds. -/

@[expose] public section

namespace LegendreConjecture.OneSidedZeros

open Real Finset intervalIntegral

private theorem integral_cos_frequency (p q : ℝ) {v : ℝ} (hv : v ≠ 0) :
    (∫ t in p..q, cos (t * v)) = (sin (q * v) - sin (p * v)) / v := by
  rw [integral_comp_mul_right cos hv, integral_cos]
  ring

theorem abs_integral_cos_window_le (a L v : ℝ) (hL : 0 ≤ L) :
    |∫ t in a..a + L, cos (t * v)| ≤ L := by
  simpa [Real.norm_eq_abs, abs_of_nonneg hL] using
    (norm_integral_le_of_norm_le_const (a := a) (b := a + L)
      (f := fun t ↦ cos (t * v)) (C := 1)
      (fun t _ ↦ by simpa [Real.norm_eq_abs] using abs_cos_le_one (t * v)))

theorem abs_integral_cos_window_le_min (a L : ℝ) {v : ℝ} (hL : 0 ≤ L) (hv : v ≠ 0) :
    |∫ t in a..a + L, cos (t * v)| ≤ min L (2 / |v|) := by
  refine le_min (abs_integral_cos_window_le a L v hL) ?_
  rw [integral_cos_frequency _ _ hv, abs_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg v)
  calc
    |sin ((a + L) * v) - sin (a * v)| ≤ |sin ((a + L) * v)| + |sin (a * v)| :=
      abs_sub _ _
    _ ≤ 2 := by linarith [abs_sin_le_one ((a + L) * v), abs_sin_le_one (a * v)]

private theorem sum_cosine_rows {ι : Type*} (S : Finset ι) (b c : ι → ℝ)
    (K : ι → ι → ℝ) (R : ℝ) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hsym : ∀ i j, K i j = K j i) (hrow : ∀ i ∈ S, ∑ j ∈ S, b j * |K i j| ≤ R) :
    (∑ i ∈ S, ∑ j ∈ S, (b i * c i) * (b j * c j) * K i j) ≤
      R * ∑ i ∈ S, b i * c i ^ 2 := by
  let d i j := b i * c i ^ 2 * (b j * |K i j|)
  have hswap : (∑ i ∈ S, ∑ j ∈ S, d j i) = ∑ i ∈ S, ∑ j ∈ S, d i j :=
    sum_comm
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (d i j + d j i) / 2 := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      calc
        _ ≤ |(b i * c i) * (b j * c j) * K i j| := le_abs_self _
        _ = (b i * b j * |K i j|) * (|c i| * |c j|) := by
          simp only [abs_mul, abs_of_nonneg (hb i hi), abs_of_nonneg (hb j hj)]
          ring
        _ ≤ (b i * b j * |K i j|) * ((c i ^ 2 + c j ^ 2) / 2) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (hb i hi) (hb j hj))
            (abs_nonneg _))
          have h := sq_nonneg (|c i| - |c j|)
          rw [sub_sq, sq_abs, sq_abs] at h
          linarith only [h]
        _ = (d i j + d j i) / 2 := by
          dsimp [d]
          rw [← hsym i j]
          ring
    _ = ∑ i ∈ S, ∑ j ∈ S, d i j := by
      simp_rw [← sum_div, sum_add_distrib]
      rw [hswap]
      ring
    _ ≤ R * ∑ i ∈ S, b i * c i ^ 2 := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      simp only [d, ← mul_sum, mul_comm R]
      exact mul_le_mul_of_nonneg_left (hrow i hi) (mul_nonneg (hb i hi) (sq_nonneg _))

/-- Joint energy of the real and imaginary parts of a finite exponential sum. -/
theorem weighted_trig_moment_le {ι : Type*} (S : Finset ι) (b u d : ι → ℝ)
    {p q : ℝ} (w : ℝ → ℝ) (hw : Continuous w) (R : ℝ) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, b j * |∫ t in p..q, w t * cos (t * (u i - u j))| ≤ R) :
    (∫ t in p..q, w t * ((∑ i ∈ S, b i * d i * cos (t * u i)) ^ 2 +
      (∑ i ∈ S, b i * d i * sin (t * u i)) ^ 2)) ≤ R * ∑ i ∈ S, b i * d i ^ 2 := by
  let c i := b i * d i
  let f (t : ℝ) := ∑ i ∈ S, c i * sin (t * u i)
  let g (t : ℝ) := ∑ i ∈ S, c i * cos (t * u i)
  let F i j (t : ℝ) := c i * c j * (w t * cos (t * (u i - u j)))
  let K i j := ∫ t in p..q, w t * cos (t * (u i - u j))
  have hF (i j : ι) : Continuous (F i j) := by dsimp [F]; fun_prop
  have hsum : (fun t ↦ w t * (g t ^ 2 + f t ^ 2)) =
      fun t ↦ ∑ i ∈ S, ∑ j ∈ S, F i j t := by
    funext t
    simp only [f, g, pow_two, sum_mul_sum, ← sum_add_distrib]
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [F, mul_sub, cos_sub]
    ring
  have hsym (i j : ι) : K i j = K j i := by
    dsimp [K]
    rw [show u j - u i = -(u i - u j) by ring]
    simp only [mul_neg, cos_neg]
  change (∫ t in p..q, w t * (g t ^ 2 + f t ^ 2)) ≤ _
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, c i * c j * K i j := by
      rw [show (∫ t in p..q, w t * (g t ^ 2 + f t ^ 2)) =
        ∫ t in p..q, ∑ i ∈ S, ∑ j ∈ S, F i j t from congrArg
          (fun H : ℝ → ℝ ↦ ∫ t in p..q, H t) hsum]
      rw [integral_finsetSum (fun i _ ↦ (continuous_finsetSum S
        (fun j _ ↦ hF i j)).intervalIntegrable _ _)]
      apply sum_congr rfl
      intro i _
      rw [integral_finsetSum (fun j _ ↦ (hF i j).intervalIntegrable _ _)]
      exact sum_congr rfl fun j _ ↦ integral_const_mul _ _
    _ ≤ _ := sum_cosine_rows S b d K R hb hsym hrow

/-- A uniform bound on the weighted cosine rows controls the weighted sine second moment. -/
theorem weighted_sine_window_second_moment_le {ι : Type*} (S : Finset ι) (b u : ι → ℝ)
    {p q : ℝ} (hpq : p ≤ q) (w : ℝ → ℝ) (hw : Continuous w) (hw0 : ∀ t, 0 ≤ w t)
    (R : ℝ) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, b j * |∫ t in p..q, w t * cos (t * (u i - u j))| ≤ R) :
    (∫ t in p..q, w t * (∑ i ∈ S, b i * sin (t * u i) / u i) ^ 2) ≤
      R * ∑ i ∈ S, b i / u i ^ 2 := by
  let c i := b i * (u i)⁻¹
  let f (t : ℝ) := ∑ i ∈ S, c i * sin (t * u i)
  let g (t : ℝ) := ∑ i ∈ S, c i * cos (t * u i)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hterm (i : ι) (t : ℝ) : b i * sin (t * u i) / u i = c i * sin (t * u i) := by
    dsimp [c]
    ring
  simp only [hterm, div_eq_mul_inv]
  change (∫ t in p..q, w t * f t ^ 2) ≤ R * ∑ i ∈ S, b i * (u i ^ 2)⁻¹
  calc
    _ ≤ ∫ t in p..q, w t * (g t ^ 2 + f t ^ 2) := by
      apply integral_mono_on hpq ((hw.mul (hf.pow 2)).intervalIntegrable _ _)
        ((hw.mul ((hg.pow 2).add (hf.pow 2))).intervalIntegrable _ _)
      intro t _
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (hw0 t)
    _ ≤ _ := by
      simpa only [c, inv_pow] using
        weighted_trig_moment_le S b u (fun i ↦ (u i)⁻¹) w hw R hb hrow

theorem sine_window_second_moment_le {ι : Type*} (S : Finset ι) (b u : ι → ℝ)
    (a L M : ℝ) (hL : 0 < L) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, b j * |∫ t in a..a + L, cos (t * (u i - u j))| ≤ L * M) :
    (∫ t in a..a + L, (∑ i ∈ S, b i * sin (t * u i) / u i) ^ 2) ≤
      L * M * ∑ i ∈ S, b i / u i ^ 2 := by
  simpa only [one_mul] using
    weighted_sine_window_second_moment_le S b u (le_add_of_nonneg_right hL.le)
      (fun _ ↦ 1) continuous_const (fun _ ↦ zero_le_one) (L * M) hb
      (by simpa only [one_mul] using hrow)

/-- The triangle of height two, centered at `c`, with radius `L`. -/
noncomputable def tentWeight (c L t : ℝ) : ℝ :=
  2 * max 0 (1 - |t - c| / L)

private theorem continuous_tentWeight (c L : ℝ) : Continuous (tentWeight c L) := by
  unfold tentWeight
  fun_prop

private theorem tentWeight_nonneg (c L t : ℝ) : 0 ≤ tentWeight c L t :=
  mul_nonneg (by positivity) (le_max_left _ _)

theorem tentWeight_eq_zero_of_radius_le {c L t : ℝ} (hL : 0 < L) (ht : L ≤ |t - c|) :
    tentWeight c L t = 0 := by
  have h := (le_div_iff₀ hL).2 (by simpa using ht : 1 * L ≤ |t - c|)
  simp [tentWeight, max_eq_left (sub_nonpos.mpr h)]

theorem one_le_tentWeight {c L t : ℝ} (hL : 0 < L)
    (ht : t ∈ Set.Icc (c - L / 2) (c + L / 2)) : 1 ≤ tentWeight c L t := by
  have habs : |t - c| ≤ L / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hdiv : |t - c| / L ≤ 1 / 2 := (div_le_iff₀ hL).2 (by linarith)
  have hmax := le_max_right (0 : ℝ) (1 - |t - c| / L)
  unfold tentWeight
  linarith only [hdiv, hmax]

private theorem integral_tentWeight_mul (c L : ℝ) (hL : 0 < L) {f F G : ℝ → ℝ}
    (hf : Continuous f) (hF : ∀ t, HasDerivAt F (f t) t) (hG : ∀ t, HasDerivAt G (F t) t) :
    (∫ t in c - L..c + L, tentWeight c L t * f t) =
      (2 / L) * (G (c - L) + G (c + L) - 2 * G c) := by
  have hlin (d p q : ℝ) :
      (∫ t in p..q, (t - d) * f t) =
        ((q - d) * F q - G q) - ((p - d) * F p - G p) := by
    apply integral_eq_sub_of_hasDerivAt
    · intro t _
      convert (((hasDerivAt_id t).sub_const d).mul (hF t)).sub (hG t) using 1
      · funext x
        simp only [Pi.sub_apply, Pi.mul_apply, id_eq]
      · simp only [id_eq, one_mul]
        ring
    · exact (((continuous_id.sub continuous_const).mul hf).intervalIntegrable _ _)
  have hleft : c - L ≤ c := by linarith
  have hright : c ≤ c + L := by linarith
  have hwf : Continuous (fun t ↦ tentWeight c L t * f t) :=
    (continuous_tentWeight c L).mul hf
  rw [← integral_add_adjacent_intervals (hwf.intervalIntegrable (c - L) c)
    (hwf.intervalIntegrable c (c + L))]
  have h₁ : (∫ t in c - L..c, tentWeight c L t * f t) =
      (2 / L) * ∫ t in c - L..c, (t - (c - L)) * f t := by
    rw [← integral_const_mul]
    apply integral_congr
    rw [Set.uIcc_of_le hleft]
    intro t ht
    change tentWeight c L t * f t = (2 / L) * ((t - (c - L)) * f t)
    have ht' : 0 ≤ 1 - -(t - c) / L := by
      apply sub_nonneg.mpr
      exact (div_le_iff₀ hL).2 (by linarith [ht.1])
    rw [tentWeight, abs_of_nonpos (sub_nonpos.mpr ht.2), max_eq_right ht']
    field_simp
    ring
  have h₂ : (∫ t in c..c + L, tentWeight c L t * f t) =
      -(2 / L) * ∫ t in c..c + L, (t - (c + L)) * f t := by
    rw [← integral_const_mul]
    apply integral_congr
    rw [Set.uIcc_of_le hright]
    intro t ht
    change tentWeight c L t * f t = -(2 / L) * ((t - (c + L)) * f t)
    have ht' : 0 ≤ 1 - (t - c) / L := by
      apply sub_nonneg.mpr
      exact (div_le_iff₀ hL).2 (by linarith [ht.2])
    rw [tentWeight, abs_of_nonneg (sub_nonneg.mpr ht.1), max_eq_right ht']
    field_simp
    ring
  rw [h₁, h₂, hlin, hlin]
  ring

private theorem integral_tentWeight (c L : ℝ) (hL : 0 < L) :
    (∫ t in c - L..c + L, tentWeight c L t) = 2 * L := by
  have hG (t : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (id t) t := by
    convert ((hasDerivAt_id t).pow 2).div_const 2 using 1
    · rfl
    · simp only [id_eq]
      ring
  have h := integral_tentWeight_mul c L hL (f := fun _ ↦ 1) (F := id)
    continuous_const hasDerivAt_id hG
  simp only [mul_one] at h
  rw [h]
  field_simp
  ring

theorem abs_integral_tentWeight_cos_le (c L v : ℝ) (hL : 0 < L) :
    |∫ t in c - L..c + L, tentWeight c L t * cos (t * v)| ≤ 2 * L := by
  have hpq : c - L ≤ c + L := by linarith
  have hw := continuous_tentWeight c L
  have hcos : Continuous (fun t : ℝ ↦ cos (t * v)) := by fun_prop
  calc
    _ ≤ ∫ t in c - L..c + L, |tentWeight c L t * cos (t * v)| :=
      abs_integral_le_integral_abs hpq
    _ ≤ ∫ t in c - L..c + L, tentWeight c L t := by
      apply integral_mono_on hpq ((hw.mul hcos).abs.intervalIntegrable _ _)
        (hw.intervalIntegrable _ _)
      intro t _
      change |tentWeight c L t * cos (t * v)| ≤ tentWeight c L t
      rw [abs_mul, abs_of_nonneg (tentWeight_nonneg c L t)]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (abs_cos_le_one (t * v)) (tentWeight_nonneg c L t)
    _ = 2 * L := integral_tentWeight c L hL

theorem abs_integral_tentWeight_cos_le_decay (c L : ℝ) {v : ℝ} (hL : 0 < L) (hv : v ≠ 0) :
    |∫ t in c - L..c + L, tentWeight c L t * cos (t * v)| ≤ 8 / (L * v ^ 2) := by
  have hcos : Continuous (fun t : ℝ ↦ cos (t * v)) := by fun_prop
  have hF (t : ℝ) : HasDerivAt (fun t : ℝ ↦ sin (t * v) / v) (cos (t * v)) t := by
    have h := ((hasDerivAt_sin (t * v)).comp t ((hasDerivAt_id t).mul_const v)).div_const v
    simpa [Function.comp_def, hv] using h
  have hG (t : ℝ) : HasDerivAt (fun t : ℝ ↦ -cos (t * v) / v ^ 2) (sin (t * v) / v) t := by
    have h := (((hasDerivAt_cos (t * v)).comp t ((hasDerivAt_id t).mul_const v)).neg).div_const
      (v ^ 2)
    convert h using 1
    · rfl
    · field_simp [hv]
  rw [integral_tentWeight_mul c L hL hcos hF hG]
  have hformula :
      (2 / L) * (-cos ((c - L) * v) / v ^ 2 + -cos ((c + L) * v) / v ^ 2 -
        2 * (-cos (c * v) / v ^ 2)) =
      (2 * (2 * cos (c * v) - cos ((c - L) * v) - cos ((c + L) * v))) / (L * v ^ 2) := by
    ring
  rw [hformula, abs_div, abs_of_nonneg (by positivity : 0 ≤ L * v ^ 2)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply abs_le.mpr
  constructor <;> linarith [neg_one_le_cos (c * v), cos_le_one (c * v),
    neg_one_le_cos ((c - L) * v), cos_le_one ((c - L) * v),
    neg_one_le_cos ((c + L) * v), cos_le_one ((c + L) * v)]

/-- Cosine rows for the triangle control the sine second moment on the central window. -/
theorem sine_window_second_moment_le_of_tent_rows {ι : Type*} (S : Finset ι) (b u : ι → ℝ)
    (a L M : ℝ) (hL : 0 < L) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, b j *
      |∫ t in a + L / 2 - L..a + L / 2 + L, tentWeight (a + L / 2) L t *
        cos (t * (u i - u j))| ≤ L * M) :
    (∫ t in a..a + L, (∑ i ∈ S, b i * sin (t * u i) / u i) ^ 2) ≤
      L * M * ∑ i ∈ S, b i / u i ^ 2 := by
  let c := a + L / 2
  let E (t : ℝ) := (∑ i ∈ S, b i * sin (t * u i) / u i) ^ 2
  have hE : Continuous E := by dsimp [E]; fun_prop
  have hwE : Continuous (fun t ↦ tentWeight c L t * E t) :=
    (continuous_tentWeight c L).mul hE
  have ha : a ≤ a + L := by linarith
  change (∫ t in a..a + L, E t) ≤ _
  calc
    _ ≤ ∫ t in a..a + L, tentWeight c L t * E t := by
      apply integral_mono_on ha (hE.intervalIntegrable _ _) (hwE.intervalIntegrable _ _)
      intro t ht
      have hw : 1 ≤ tentWeight c L t :=
        one_le_tentWeight hL ⟨by dsimp [c]; linarith [ht.1], by dsimp [c]; linarith [ht.2]⟩
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    _ ≤ ∫ t in c - L..c + L, tentWeight c L t * E t := by
      apply integral_mono_interval (by dsimp [c]; linarith) ha (by dsimp [c]; linarith)
      · exact Filter.Eventually.of_forall fun t ↦ mul_nonneg (tentWeight_nonneg c L t) (sq_nonneg _)
      · exact hwE.intervalIntegrable _ _
    _ ≤ _ := weighted_sine_window_second_moment_le S b u (by linarith)
      (tentWeight c L) (continuous_tentWeight c L) (tentWeight_nonneg c L) (L * M) hb hrow

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.abs_integral_cos_window_le' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.abs_integral_cos_window_le

/-- info: 'LegendreConjecture.OneSidedZeros.abs_integral_cos_window_le_min' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.abs_integral_cos_window_le_min

/-- info: 'LegendreConjecture.OneSidedZeros.weighted_sine_window_second_moment_le' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.weighted_sine_window_second_moment_le

/-- info: 'LegendreConjecture.OneSidedZeros.sine_window_second_moment_le' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.sine_window_second_moment_le

/-- info: 'LegendreConjecture.OneSidedZeros.abs_integral_tentWeight_cos_le' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.abs_integral_tentWeight_cos_le

/-- info: 'LegendreConjecture.OneSidedZeros.abs_integral_tentWeight_cos_le_decay' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.abs_integral_tentWeight_cos_le_decay

/-- info: 'LegendreConjecture.OneSidedZeros.sine_window_second_moment_le_of_tent_rows' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.sine_window_second_moment_le_of_tent_rows
