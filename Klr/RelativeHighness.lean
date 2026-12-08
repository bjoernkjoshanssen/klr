module

public import Klr.RandomnessDomination
public import Klr.Computability.Highness

/-!
# Relative highness of computably random, non-ML-random sequences

The randomness argument supplies a function computable in `A ⊕ X` that
dominates every total `A`-computable function. The degree-theoretic highness
theorem then computes the actual second jump of `A` from the jump of the join.
Both ingredients are proved, including the oracle computations behind the
second-jump reduction.
-/

@[expose] public section

namespace Klr.ComputablyRandomRelative

open _root_.Klr.Computability

/-- The fully relativized highness implication for computable randomness. -/
theorem high_of_not_martinLofRandom {A : Oracle} {X : Cantor}
    (hCR : ComputablyRandomRelative A X) (hNR : ¬MartinLofRandomRelative A X) :
    Reduces (OracleJump.jump (OracleJump.jump A)) (OracleJump.jump (join A X)) := by
  obtain ⟨f, hf, hdom⟩ := hCR.exists_dominating hNR
  exact OracleJump.doubleJump_reduces_jump_of_dominating
    (reduces_join_left A X) hf hdom

/-- Computable randomness agrees with ML randomness when the relative join
does not have a high jump over the base oracle. -/
theorem martinLofRandom_of_not_high {A : Oracle} {X : Cantor}
    (hCR : ComputablyRandomRelative A X)
    (hnot : ¬Reduces (OracleJump.jump (OracleJump.jump A))
      (OracleJump.jump (join A X))) :
    MartinLofRandomRelative A X := by
  by_contra hNR
  exact hnot (hCR.high_of_not_martinLofRandom hNR)

end Klr.ComputablyRandomRelative
