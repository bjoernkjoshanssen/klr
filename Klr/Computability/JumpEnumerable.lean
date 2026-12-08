module

public import Klr.RelativizedEffectiveOpen
public import Klr.Computability.OracleEnumeration

/-!
# Relative enumerability of the actual halting jump

The single-valued universal evaluator has precisely the halting domain used
to define the existing jump. Its genuine relative computation therefore gives
an enumerable presentation of that jump, also in every stronger base oracle.
-/

@[expose] public section

namespace Klr.Computability.OracleJump

/-- The halting jump is computably enumerable in its base oracle. -/
theorem rePredRelative_jump (A : Oracle) :
    REPredRelative A (fun n => jump A n = true) := by
  classical
  have hd : REPredRelative A (fun p =>
      (OracleEnumeration.eval A (Nat.unpair p).1 (Nat.unpair p).2).Dom) :=
    REPredRelative.dom (RecursiveIn.iff_nat.mpr (OracleEnumeration.eval_recursive A))
  apply hd.of_eq
  intro p
  rw [OracleEnumeration.eval_dom]
  change Halts A (Nat.unpair p).1 (Nat.unpair p).2 ↔
    decide (Halts A (Nat.unpair p).1 (Nat.unpair p).2) = true
  exact (iff_of_eq (decide_eq_true_eq
    (p := Halts A (Nat.unpair p).1 (Nat.unpair p).2))).symm

/-- A stronger oracle can enumerate the original base oracle's jump. -/
theorem rePredRelative_jump_of_reduces {A E : Oracle} (hAE : Reduces A E) :
    REPredRelative E (fun n => jump A n = true) :=
  (rePredRelative_jump A).transfer hAE

end Klr.Computability.OracleJump
