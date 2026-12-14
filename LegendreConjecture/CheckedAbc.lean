module

public import LegendreConjecture.AbcSpecialization
import OAI.NumberTheory.ABC.Main

/-! Classical abc from the Lean 4.36 source port of OpenAI's proof. -/

public section

namespace LegendreConjecture.Checked

/-- The same constant-multiple inequality as in the independent Lean 4.34.1 replay. -/
theorem classicalAbc : ClassicalAbc :=
  OAI.NumberTheory.ABC.abc.variants.lt_constant_mul

end LegendreConjecture.Checked

/-- info: 'LegendreConjecture.Checked.classicalAbc' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.classicalAbc
