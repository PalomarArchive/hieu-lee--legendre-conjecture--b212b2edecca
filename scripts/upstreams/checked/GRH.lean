module

-- Both solution exports include shared arithmetic proofs. Reuse their checked declarations.
public import ABC
public import LegendreConjecture.ZetaHalfPlane
meta import Replay

set_option maxHeartbeats 0 in
-- Check the classical and primitive Dirichlet parts of the ERH export.
run_cmd CheckedInputs.replay "ExtendedRiemannHypothesis.ndjson" `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

public section

namespace LegendreConjecture.Checked

theorem rh : RiemannHypothesis :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

theorem zeta_half_plane : ZetaZeroFree (1 / 2) :=
  zetaZeroFree_of_riemannHypothesis rh

theorem quasi_riemann : OpenAIQuasiRiemann :=
  openAIQuasiRiemann_of_riemannHypothesis rh

theorem normalized_zero_phase {z : ℂ} (hz : riemannZeta z = 0)
    (him : 0 < z.im) {x : ℝ} (hx : 0 < x) :
    ((x : ℂ) ^ (z - 1 / 2)).re = Real.cos (z.im * Real.log x) := by
  have hre : z.re = 1 / 2 := by
    apply rh z hz
    · rintro ⟨n, rfl⟩
      simp [Complex.mul_im] at him
    · rintro rfl
      simp at him
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le, Complex.exp_re, hhalf]
  simp [Complex.mul_re, Complex.mul_im, hre, mul_comm]

theorem dirichlet_half_plane : DirichletLNonvanishingRightOfHalf := by
  apply dirichletLNonvanishingRightOfHalf_of_primitive
  intro q hq χ hχ s hs hz
  apply hs.ne'
  apply OAI.NumberTheory.GRH.generalized_riemann_hypothesis q χ hχ s hz
  rintro ⟨z, htriv, rfl⟩
  have hz' : z ≤ 0 := by
    unfold OAI.NumberTheory.GRH.trivialZeros at htriv
    split_ifs at htriv <;> obtain ⟨k, rfl⟩ := htriv <;> omega
  have hle : (z : ℂ).re ≤ 0 := by simpa using hz'
  linarith

end LegendreConjecture.Checked

/-- info: 'LegendreConjecture.Checked.zeta_half_plane' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.zeta_half_plane

/-- info: 'LegendreConjecture.Checked.dirichlet_half_plane' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.dirichlet_half_plane

/-- info: 'LegendreConjecture.Checked.normalized_zero_phase' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.normalized_zero_phase
