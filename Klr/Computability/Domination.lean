module

public import Klr.Computability.RelativeComputable

/-!
# Eventual domination relative to an oracle

The bound is non-strict: every total function computable in `A` is eventually
at most the dominating function. The dominating function's own oracle is kept
separate, as in the relative highness theorem.
-/

@[expose] public section

namespace Klr.Computability

/-- Eventual domination of every total `A`-computable numerical function. -/
def DominatesRelative (A : Oracle) (f : ℕ → ℕ) : Prop :=
  ∀ g : ℕ → ℕ, ComputableIn {oracleFunction A} g →
    ∃ N, ∀ n, N ≤ n → g n ≤ f n

/-- Domination relative to a stronger oracle includes all functions computable
in a weaker oracle. -/
theorem DominatesRelative.of_reduces {A B : Oracle} {f : ℕ → ℕ}
    (h : DominatesRelative B f) (hAB : Reduces A B) : DominatesRelative A f :=
  fun g hg => h g (RelativeComputable.transfer hg hAB)

end Klr.Computability
