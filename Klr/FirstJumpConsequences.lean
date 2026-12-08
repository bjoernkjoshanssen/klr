module

public import Klr.FillerRandomness
public import Klr.RelativeHighness
public import Klr.Computability.JumpObstruction

/-!
# Highness and ML-random fillers below the first jump

For a hypothetical relatively KL-random, non-ML-random input below `A'`,
the adaptive source makes `E = A ⊕ S` high over `A`. The filler is computably
random relative to `E`. If it were not ML-random there, a second highness
application would contradict jump strictness and `E ⊕ Z ≤ A'`.

This completes the two highness applications. `BelowFirstJump` combines these
conclusions with the relative DNC and completeness theorems to prove the collapse.
-/

@[expose] public section

namespace Klr.AdaptiveSplitting

open _root_.Klr.Computability OracleJump

variable {A : Oracle} {R : Cantor}

/-- The concrete source join is high over the base oracle. -/
theorem source_join_high (hKL : KolmogorovLovelandRandomRelative A R)
    (hNR : ¬MartinLofRandomRelative A R) :
    Reduces (jump (jump A)) (jump (join A (source A R))) :=
  (source_computablyRandom hKL).high_of_not_martinLofRandom
    (source_not_martinLofRandom hNR)

/-- Below the first jump, the source join has jump exactly of degree `A''`. -/
theorem source_jump_equivalent_doubleJump (hKL : KolmogorovLovelandRandomRelative A R)
    (hNR : ¬MartinLofRandomRelative A R) (hR : Reduces R (jump A)) :
    Reduces (jump (join A (source A R))) (jump (jump A)) ∧
      Reduces (jump (jump A)) (jump (join A (source A R))) := by
  apply jump_equivalent_doubleJump_of_high_below_jump
    (hhigh := source_join_high hKL hNR)
  exact reduces_trans (reduces_join_left _ _)
    (source_filler_join_reduces_firstJump hNR hR)

/-- The first-jump bound upgrades the filler from relative computable
randomness to relative Martin-Löf randomness. -/
theorem filler_martinLofRandom (hKL : KolmogorovLovelandRandomRelative A R)
    (hNR : ¬MartinLofRandomRelative A R) (hR : Reduces R (jump A)) :
    MartinLofRandomRelative (join A (source A R)) (filler hNR) :=
  (filler_computablyRandom hKL hNR).martinLofRandom_of_not_high
    (doubleJump_not_reduces_join_jump (source_join_high hKL hNR)
      (source_filler_join_reduces_firstJump hNR hR))

/-- The high source and ML-random filler remain jointly below the original
first-jump bound. These are the hypotheses used by the DNC/completeness step. -/
theorem exists_high_source_martinLof_filler_below_firstJump
    (hKL : KolmogorovLovelandRandomRelative A R)
    (hNR : ¬MartinLofRandomRelative A R) (hR : Reduces R (jump A)) :
    ∃ S Z : Cantor, ComputablyRandomRelative A S ∧ ¬MartinLofRandomRelative A S ∧
      MartinLofRandomRelative (join A S) Z ∧
      Reduces (join (join A S) Z) (jump A) ∧
      Reduces (jump (join A S)) (jump (jump A)) ∧
      Reduces (jump (jump A)) (jump (join A S)) :=
  ⟨source A R, filler hNR, source_computablyRandom hKL,
    source_not_martinLofRandom hNR, filler_martinLofRandom hKL hNR hR,
    source_filler_join_reduces_firstJump hNR hR,
    source_jump_equivalent_doubleJump hKL hNR hR⟩

end Klr.AdaptiveSplitting
