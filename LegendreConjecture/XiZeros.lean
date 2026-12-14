module

public import LegendreConjecture.ZetaTrapHadamard
import LegendreConjecture.ZeroBands
import LegendreConjecture.ZetaHalfValue
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The zeros of ξ, their multiplicities, and absolute summability of the genus-one terms. -/

public section

noncomputable section

namespace ZetaPrimeTrap

open Complex Filter Finset LegendreConjecture.OneSidedZeros
open scoped ComplexConjugate Topology

private theorem xi_eq_zeta_mul {z : ℂ} (hz : 0 < z.re) (h1 : z ≠ 1) :
    xi z = (z * (z - 1) * Gammaℝ z / 2) * riemannZeta z := by
  have h0 : z ≠ 0 := by rintro rfl; simp at hz
  rw [xi_eq_completed h0 h1, riemannZeta_def_of_ne_zero h0]
  have hg := Gammaℝ_ne_zero_of_re_pos hz
  field_simp

private theorem xi_one_ne_zero : xi 1 ≠ 0 := by norm_num [xi]

theorem xi_zero_iff (rh : RiemannHypothesis) (z : ℂ) :
    xi z = 0 ↔ riemannZeta z = 0 ∧ (¬ ∃ n : ℕ, z = -2 * (n + 1)) ∧ z ≠ 1 := by
  constructor
  · intro hx
    have h1 : z ≠ 1 := fun h ↦ xi_one_ne_zero (h ▸ hx)
    have hr : 0 < z.re := by
      by_contra! hr
      have hz : 1 ≤ (1 - z).re := by simpa using hr
      by_cases h0 : z = 0
      · exact xi_one_ne_zero (by simpa [h0] using (xi_one_sub z).trans hx)
      have hn : 1 - z ≠ 1 := by simpa using h0
      exact xi_ne_zero_of_zeta_ne_zero (zero_lt_one.trans_le hz) hn
        (riemannZeta_ne_zero_of_one_le_re hz) ((xi_one_sub z).trans hx)
    exact ⟨by_contra fun hz ↦ xi_ne_zero_of_zeta_ne_zero hr h1 hz hx, by
      rintro ⟨n, rfl⟩
      norm_num [mul_re] at hr
      linarith [Nat.cast_nonneg (α := ℝ) n], h1⟩
  · rintro ⟨hz, ht, h1⟩
    rw [xi_eq_zeta_mul (by linarith [rh z hz ht h1]) h1, hz, mul_zero]

private theorem critical_re (rh : RiemannHypothesis) (ρ : NontrivialZero) :
    ρ.val.re = 1 / 2 :=
  rh ρ.val ρ.property.1 ρ.property.2.1 ρ.property.2.2

theorem xi_order (rh : RiemannHypothesis) (ρ : NontrivialZero) :
    analyticOrderNatAt xi ρ.val = analyticOrderNatAt riemannZeta ρ.val := by
  let z : ℂ := ρ.val
  have hr : 0 < z.re := by linarith [critical_re rh ρ]
  have h0 : z ≠ 0 := by rintro h; simp [h] at hr
  have h1 : z ≠ 1 := ρ.property.2.2
  let A (w : ℂ) := w * (w - 1) * Gammaℝ w / 2
  have hγ := Gammaℝ_ne_zero_of_re_pos hr
  have hΓ : AnalyticAt ℂ Gammaℝ z := by
    have h : AnalyticAt ℂ (fun w ↦ ((Gammaℝ w)⁻¹)⁻¹) z :=
      (differentiable_Gammaℝ_inv.analyticAt z).inv (inv_ne_zero hγ)
    simpa only [inv_inv] using h
  have hA : AnalyticAt ℂ A z := by unfold A; fun_prop
  have hA0 : A z ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) hγ) (by norm_num)
  have he : xi =ᶠ[𝓝 z] (fun w ↦ A w * riemannZeta w) := by
    have hp : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hr
    filter_upwards [hp, eventually_ne_nhds h1] with w hw hw1 using xi_eq_zeta_mul hw hw1
  have hζ := analyticOn_riemannZeta z (by simpa using h1)
  change (analyticOrderAt xi z).toNat = (analyticOrderAt riemannZeta z).toNat
  rw [analyticOrderAt_congr he, analyticOrderAt_fun_mul hA hζ,
    hA.analyticOrderAt_eq_zero.mpr hA0, zero_add]

private def reflectedZero (rh : RiemannHypothesis) (ρ : NontrivialZero) : NontrivialZero :=
  ⟨1 - ρ.val, (xi_zero_iff rh _).mp ((xi_one_sub ρ.val).trans
    ((xi_zero_iff rh _).mpr ρ.property))⟩

private theorem reflected_order (rh : RiemannHypothesis) (ρ : NontrivialZero) :
    analyticOrderNatAt riemannZeta (reflectedZero rh ρ).val =
      analyticOrderNatAt riemannZeta ρ.val := by
  rw [← xi_order rh (reflectedZero rh ρ), ← xi_order rh ρ]
  let f (w : ℂ) := 1 - w
  have h : xi ∘ f = xi := funext xi_one_sub
  have hd : HasDerivAt f (-1) ρ.val := by
    simpa [f] using (hasDerivAt_id' ρ.val).const_sub (1 : ℂ)
  have ho := analyticOrderAt_comp_of_deriv_ne_zero
    (g := f) (f := xi) (z₀ := ρ.val) (by unfold f; fun_prop) (by rw [hd.deriv]; norm_num)
  rw [h] at ho
  exact congrArg ENat.toNat ho.symm

private theorem zero_im_ne_zero (rh : RiemannHypothesis) (ρ : NontrivialZero) :
    ρ.val.im ≠ 0 := by
  intro h
  have he : ρ.val = 1 / 2 := Complex.ext (by simpa using critical_re rh ρ) (by simpa using h)
  exact zeta_half_ne_zero (he ▸ ρ.property.1)

private theorem half_le_norm (rh : RiemannHypothesis) (ρ : NontrivialZero) :
    (1 / 2 : ℝ) ≤ ‖ρ.val‖ := by
  simpa [critical_re rh ρ, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
    Complex.abs_re_le_norm ρ.val

private def zeroWeight (ρ : NontrivialZero) : ℝ := zeroMass ρ.val / ‖ρ.val‖^2

private theorem zeroWeight_nonneg (ρ : NontrivialZero) : 0 ≤ zeroWeight ρ :=
  div_nonneg (zeroMass_nonneg _) (sq_nonneg _)

private theorem zeroWeight_reflected (rh : RiemannHypothesis) (ρ : NontrivialZero) :
    zeroWeight (reflectedZero rh ρ) = zeroWeight ρ := by
  have hc : (reflectedZero rh ρ).val = conj ρ.val := by
    apply Complex.ext
    · change (1 - ρ.val).re = (conj ρ.val).re
      rw [sub_re, one_re, conj_re, critical_re rh ρ]
      norm_num
    · change (1 - ρ.val).im = (conj ρ.val).im
      simp
  rw [zeroWeight, zeroWeight, hc, norm_conj]
  dsimp only [zeroMass]
  rw [← hc, reflected_order]

private def PositiveZero := {ρ : NontrivialZero | 0 < ρ.val.im}

private theorem summable_positive_zeroWeight (rh : RiemannHypothesis) :
    Summable (fun ρ : PositiveZero ↦ zeroWeight ρ.val) := by
  classical
  obtain ⟨K, hK, hcount⟩ := unitMass_logarithmic
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  let C : ℝ := 18 * K * (11 : ℝ) ^ (1 / 2 : ℝ)
  let majorant (i : ℕ) : ℝ := C * ((i : ℝ) + 1) ^ (-(3 / 2) : ℝ)
  have hmajor : Summable majorant := by
    have hp := Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)
    simpa only [majorant, Nat.cast_add, Nat.cast_one] using
      ((summable_nat_add_iff 1).2 hp).mul_left C
  refine summable_of_sum_le (c := ∑' i, majorant i) (fun ρ ↦ zeroWeight_nonneg ρ.val) fun S ↦ ?_
  let bin (ρ : PositiveZero) : ℕ := ⌊ρ.val.val.im⌋₊
  have hbin (i : ℕ) : (∑ ρ ∈ S.filter (fun ρ ↦ bin ρ = i), zeroWeight ρ.val) ≤ majorant i := by
    let U := S.filter (fun ρ ↦ bin ρ = i)
    have hi {ρ : PositiveZero} (hρ : ρ ∈ U) :
        (i : ℝ) ≤ ρ.val.val.im ∧ ρ.val.val.im < (i : ℝ) + 1 :=
      (Nat.floor_eq_iff ρ.property.le).mp (mem_filter.mp hρ).2
    let e : PositiveZero ↪ ℂ :=
      ⟨fun ρ ↦ ρ.val.val, fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩
    have hsub : U.map e ⊆ positiveZeros ((i : ℝ) + 1) := by
      intro w hw
      obtain ⟨ρ, hρ, rfl⟩ := mem_map.mp hw
      exact mem_positiveZeros.mpr ⟨ρ.val.property.1, ρ.property, (hi hρ).2.le⟩
    have hfilter : (U.map e).filter (fun w ↦ (i : ℝ) ≤ w.im ∧ w.im ≤ (i : ℝ) + 1) =
        U.map e := by
      apply filter_eq_self.mpr
      intro w hw
      obtain ⟨ρ, hρ, rfl⟩ := mem_map.mp hw
      exact ⟨(hi hρ).1, (hi hρ).2.le⟩
    have htotal : (∑ ρ ∈ U, zeroMass ρ.val.val) ≤ K * Real.log ((i : ℝ) + 11) := by
      have h := hcount ((i : ℝ) + 1) (by positivity) (U.map e) hsub (i : ℝ)
      rw [hfilter, sum_map] at h
      change (∑ ρ ∈ U, zeroMass ρ.val.val) ≤ K * Real.log ((i : ℝ) + 1 + 10) at h
      simpa only [add_assoc, show (1 + 10 : ℝ) = 11 by norm_num] using h
    have hlog : Real.log ((i : ℝ) + 11) ≤
        2 * (11 : ℝ) ^ (1 / 2 : ℝ) * ((i : ℝ) + 1) ^ (1 / 2 : ℝ) := by
      calc
        _ ≤ ((i : ℝ) + 11) ^ (1 / 2 : ℝ) / (1 / 2) :=
          Real.log_le_rpow_div (by positivity) (by norm_num)
        _ ≤ (11 * ((i : ℝ) + 1)) ^ (1 / 2 : ℝ) / (1 / 2) :=
          div_le_div_of_nonneg_right
            (Real.rpow_le_rpow (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) i])
              (by norm_num)) (by norm_num)
        _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
    calc
      _ ≤ ∑ ρ ∈ U, 9 * zeroMass ρ.val.val / ((i : ℝ) + 1)^2 := by
        apply sum_le_sum
        intro ρ hρ
        have hn := half_le_norm rh ρ.val
        have hnpos : 0 < ‖ρ.val.val‖ := lt_of_lt_of_le (by norm_num) hn
        have hb : (i : ℝ) ≤ ‖ρ.val.val‖ :=
          (hi hρ).1.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
        have hsq : ((i : ℝ) + 1)^2 ≤ (3 * ‖ρ.val.val‖)^2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        unfold zeroWeight
        rw [div_le_div_iff₀ (pow_pos hnpos _) (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_left hsq (zeroMass_nonneg ρ.val.val)]
      _ = 9 * (∑ ρ ∈ U, zeroMass ρ.val.val) / ((i : ℝ) + 1)^2 := by
        rw [mul_sum, sum_div]
      _ ≤ 9 * (K * Real.log ((i : ℝ) + 11)) / ((i : ℝ) + 1)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htotal (by norm_num)) (by positivity)
      _ ≤ 9 * (K * (2 * (11 : ℝ) ^ (1 / 2 : ℝ) * ((i : ℝ) + 1) ^ (1 / 2 : ℝ))) /
          ((i : ℝ) + 1)^2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hK₀) (by norm_num))
          (by positivity)
      _ = majorant i := by
        dsimp only [majorant, C]
        rw [show (-(3 / 2) : ℝ) = 1 / 2 - (2 : ℕ) by norm_num,
          Real.rpow_sub_natCast (by positivity)]
        ring
  rw [← sum_fiberwise_of_maps_to (t := S.image bin) (fun ρ hρ ↦ mem_image_of_mem bin hρ)]
  exact (sum_le_sum fun i _ ↦ hbin i).trans
    (hmajor.sum_le_tsum _ fun i _ ↦ by dsimp [majorant, C]; positivity)

private theorem summable_zeroWeight (rh : RiemannHypothesis) : Summable zeroWeight := by
  let p : Set NontrivialZero := {ρ | 0 < ρ.val.im}
  have hp := summable_positive_zeroWeight rh
  refine (summable_subtype_and_compl (s := p) (f := zeroWeight)).mp ⟨hp, ?_⟩
  let reflect (ρ : ↑(pᶜ : Set NontrivialZero)) : PositiveZero :=
    ⟨reflectedZero rh ρ.val, by
      have hn : ¬ 0 < ρ.val.val.im := ρ.property
      have hneg : ρ.val.val.im < 0 :=
        lt_of_le_of_ne (le_of_not_gt hn) (zero_im_ne_zero rh ρ.val)
      change 0 < (1 - ρ.val.val).im
      simpa using neg_pos.mpr hneg⟩
  have hinj : Function.Injective reflect := by
    intro a b h
    have he := congrArg (fun ρ : PositiveZero ↦ ρ.val.val) h
    change 1 - a.val.val = 1 - b.val.val at he
    exact Subtype.ext (Subtype.ext (sub_right_injective he))
  exact (hp.comp_injective hinj).congr (fun ρ ↦ zeroWeight_reflected rh ρ.val)

private theorem canonical_correction_bound {s z : ℂ} (hz : 0 < ‖z‖)
    (hs : 2 * ‖s‖ < ‖z‖) :
    ‖(s - z)⁻¹ + z⁻¹‖ ≤ 2 * ‖s‖ / ‖z‖^2 := by
  have ht : ‖z‖ / 2 ≤ ‖s - z‖ := by linarith [norm_sub_norm_le z s, norm_sub_rev s z]
  have hd : 0 < ‖s - z‖ := by linarith
  rw [show (s - z)⁻¹ + z⁻¹ = s / ((s - z) * z) by
    have hz' := norm_pos_iff.mp hz
    have hd' := norm_pos_iff.mp hd
    field_simp
    ring, norm_div, norm_mul]
  calc
    _ ≤ ‖s‖ / ((‖z‖ / 2) * ‖z‖) :=
      div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_right ht hz.le)
    _ = _ := by rw [show ‖z‖ / 2 * ‖z‖ = ‖z‖^2 / 2 by ring, div_div_eq_mul_div]; ring

/-- Absolute summability holds at every fixed point for the totalized canonical terms. -/
theorem summable_hadamardTerm (rh : RiemannHypothesis) (s : ℂ) :
    Summable (hadamardTerm s) := by
  have hnorm : Tendsto (fun ρ : NontrivialZero ↦ ‖ρ.val‖) cofinite atTop := by
    let embed : NontrivialZero → riemannZetaZeros := fun ρ ↦ ⟨ρ.val, ρ.property.1⟩
    have hi : Function.Injective embed := fun _ _ h ↦
      Subtype.ext (congrArg (fun z : riemannZetaZeros ↦ z.val) h)
    exact (tendsto_norm_cocompact_atTop.comp tendsto_riemannZeta_cofinite_cocompact).comp
      hi.tendsto_cofinite
  refine ((summable_zeroWeight rh).mul_left (2 * ‖s‖)).of_norm_bounded_eventually ?_
  filter_upwards [hnorm.eventually_gt_atTop (2 * ‖s‖)] with ρ hρ
  have h := canonical_correction_bound (by linarith [half_le_norm rh ρ]) hρ
  change ‖hadamardTerm s ρ‖ ≤ (2 * ‖s‖) * zeroWeight ρ
  rw [hadamardTerm, norm_mul, Complex.norm_natCast, zeroWeight, zeroMass]
  calc
    _ ≤ (analyticOrderNatAt riemannZeta ρ.val : ℝ) * (2 * ‖s‖ / ‖ρ.val‖^2) :=
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = _ := by ring

end ZetaPrimeTrap

/-- info: 'ZetaPrimeTrap.xi_zero_iff' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZetaPrimeTrap.xi_zero_iff

/-- info: 'ZetaPrimeTrap.xi_order' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZetaPrimeTrap.xi_order

/-- info: 'ZetaPrimeTrap.summable_hadamardTerm' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZetaPrimeTrap.summable_hadamardTerm
