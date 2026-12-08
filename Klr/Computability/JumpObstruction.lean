module

public import Klr.Computability.Join

/-!
# The degree obstruction below the first jump

These are the unconditional degree calculations from Section 2.4 of the
manuscript communicated by Keshav Srinivasan. They use the repository's actual
oracle reductions and halting jumps, with jump strictness proved in
`JumpProperties`.

Suppose `A'' ≤ E'` and `E ⊕ Z ≤ A'`. Then `E'` has exactly the degree of `A''`,
and `Z` cannot satisfy the second relative-highness inequality
`E'' ≤ (E ⊕ Z)'`: the chain `E'' ≤ (E ⊕ Z)' ≤ A'' ≤ E'` would collapse
the jump of `E'`. Separately,
`E' ≤ A'` is impossible, so a completeness criterion producing that reduction
would give a contradiction as well.

These facts do not assert the randomness, highness, DNC, or completeness
theorems needed to establish either reduction in a particular application.
-/

@[expose] public section

namespace Klr.Computability.OracleJump

/-- Below `A'`, the relative-highness inequality identifies the jump degree. -/
theorem jump_equivalent_doubleJump_of_high_below_jump {A E : Oracle}
    (hbound : Reduces E (jump A))
    (hhigh : Reduces (jump (jump A)) (jump E)) :
    Reduces (jump E) (jump (jump A)) ∧
      Reduces (jump (jump A)) (jump E) :=
  ⟨jump_mono hbound, hhigh⟩

/-- If `E'` computes `A''`, no oracle below `A'` can have a jump computing
`E''`: the three inequalities would collapse `E''` to `E'`. -/
theorem doubleJump_not_reduces_jump_of_high_below_jump {A E C : Oracle}
    (hhigh : Reduces (jump (jump A)) (jump E))
    (hbound : Reduces C (jump A)) :
    ¬ Reduces (jump (jump E)) (jump C) := by
  intro h
  exact jump_not_reduces (jump E)
    (reduces_trans h (reduces_trans (jump_mono hbound) hhigh))

/-- The second highness inequality in the manuscript's splitting argument is
incompatible with the join lying below `A'`. -/
theorem doubleJump_not_reduces_join_jump {A E Z : Oracle}
    (hhigh : Reduces (jump (jump A)) (jump E))
    (hbound : Reduces (join E Z) (jump A)) :
    ¬ Reduces (jump (jump E)) (jump (join E Z)) :=
  doubleJump_not_reduces_jump_of_high_below_jump hhigh hbound

/-- The first highness inequality also rules out `E' ≤ A'`, the conclusion
that the relative completeness criterion would supply in Section 2.4. -/
theorem jump_not_reduces_firstJump_of_high {A E : Oracle}
    (hhigh : Reduces (jump (jump A)) (jump E)) :
    ¬ Reduces (jump E) (jump A) := by
  intro h
  exact jump_not_reduces (jump A) (reduces_trans hhigh h)

/-- All degree conclusions needed after the first highness step. The two
negative conclusions discharge the second-highness and completeness cases. -/
theorem high_join_below_jump_obstruction {A E Z : Oracle}
    (hhigh : Reduces (jump (jump A)) (jump E))
    (hbound : Reduces (join E Z) (jump A)) :
    (Reduces (jump E) (jump (jump A)) ∧
      Reduces (jump (jump A)) (jump E)) ∧
    (¬ Reduces (jump (jump E)) (jump (join E Z))) ∧
    (¬ Reduces (jump E) (jump A)) := by
  refine ⟨jump_equivalent_doubleJump_of_high_below_jump ?_ hhigh,
    doubleJump_not_reduces_join_jump hhigh hbound,
    jump_not_reduces_firstJump_of_high hhigh⟩
  exact reduces_trans (reduces_join_left E Z) hbound

end Klr.Computability.OracleJump
