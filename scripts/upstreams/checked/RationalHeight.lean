module

public import Mathlib

public section

namespace LegendreConjecture.Checked

theorem rational_height_le (a : Fin 4 → ℚ) (b c : ℕ) (hb : 0 < b) (hc : 0 < c)
    (h0 : a 0 = b) (h3 : a 3 = -(c : ℚ)) :
    Real.log (b : ℝ) ≤ Height.logHeight a / Module.finrank ℚ ℚ + Real.log (c : ℝ) := by
  let : NeZero b := ⟨hb.ne'⟩
  let : NeZero c := ⟨hc.ne'⟩
  have hcq : -(c : ℚ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast hc.ne')
  let indices : Fin 2 → Fin 4 := ![0, 3]
  have hprojection : a ∘ indices = ![(b : ℚ), -(c : ℚ)] := by
    funext i
    fin_cases i <;> simp [indices, h0, h3]
  have hratio : Height.logHeight₁ ((b : ℚ) / -(c : ℚ)) ≤ Height.logHeight a := by
    rw [Height.logHeight₁_div_eq_logHeight, ← hprojection]
    exact Height.logHeight_comp_le indices a
  simp only [Module.finrank_self, Nat.cast_one, div_one]
  rw [← Rat.logHeight₁_natCast b, ← Rat.logHeight₁_natCast c]
  calc
    Height.logHeight₁ (b : ℚ) =
        Height.logHeight₁ (((b : ℚ) / -(c : ℚ)) * -(c : ℚ)) := by
      rw [div_mul_cancel₀ _ hcq]
    _ ≤ Height.logHeight₁ ((b : ℚ) / -(c : ℚ)) + Height.logHeight₁ (-(c : ℚ)) :=
      Height.logHeight₁_mul_le _ _
    _ ≤ Height.logHeight a + Height.logHeight₁ (c : ℚ) := by
      rw [Height.logHeight₁_neg]
      exact add_le_add hratio le_rfl

end LegendreConjecture.Checked

/-- info: 'LegendreConjecture.Checked.rational_height_le' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.rational_height_le
