module

public import Klr.BelowFirstJump
public import Klr.EffectiveSeparation

/-!
# The first- and fifth-jump bounds for a separating sequence

The existing effective separation supplies a sequence below `0^(5)`.
The first-jump collapse now proves that this same sequence is not below `0'`.
This asserts nonreducibility to the first jump, not comparability with it.
-/

@[expose] public section

namespace Klr

open _root_.Klr.Computability

theorem exists_separating_sequence_below_fifth_not_below_firstJump :
    ∃ R : Cantor, KolmogorovLovelandRandom R ∧ ¬MartinLofRandom R ∧
      Reduces R (OracleJump.zeroJump 5) ∧ ¬Reduces R (OracleJump.zeroJump 1) := by
  obtain ⟨R, hKL, hNR, hbound⟩ :=
    exists_kolmogorovLovelandRandom_not_martinLofRandom_below_fifthJump
  exact ⟨R, hKL, hNR, hbound, hKL.not_reduces_firstJump_of_not_martinLofRandom hNR⟩

end Klr
