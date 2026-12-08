module

public import Klr.Computability.ArslanovWaiting
public import Klr.Computability.OracleFixedPoint
public import Klr.Computability.DNC
public import Klr.Computability.CEApproximation

/-!
# Relative completeness from diagonal noncomputability

The parameterized relative fixed-point theorem gives the actual indices of
the waiting computations used in the completeness argument. A total DNC
function avoids their diagonal values, so any approximation with a modulus
computable in the stronger oracle yields a reduction of the base jump.
For a c.e. extension of the base oracle, the required approximation and
modulus are constructed from the actual computation of the DNC function.
-/

@[expose] public section

namespace Klr.Computability.Arslanov

/-- The relative completeness argument for a DNC function with a computable
approximation and a stronger-oracle-computable eventual modulus. -/
theorem jump_reduces_of_dnc_approximation {A C : Oracle}
    {a : ℕ → ℕ → Option ℕ} {h m : ℕ → ℕ}
    (hAC : Reduces A C) (ha : ComputableIn₂ {oracleFunction A} a)
    (hm : ComputableIn {oracleFunction C} m)
    (hmod : ∀ n s, m n ≤ s → a n s = some (h n))
    (hDNC : DNCRelative A h) : Reduces (OracleJump.jump A) C := by
  obtain ⟨b, hb, hfixed⟩ :=
    OracleEnumeration.exists_diagonal_fixed_point (waiting_recursive ha)
  apply jump_reduces_of_avoiding_wait hAC hm hb hmod
  intro e he
  apply hDNC (b e)
  rw [hfixed e]
  exact he

/-- The DNC form of the relativized Arslanov completeness criterion. A c.e.
extension computing a DNC function relative to the base computes its jump. -/
theorem relative_complete {A C : Oracle} {h : ℕ → ℕ}
    (hAC : Reduces A C) (hCE : Klr.REPredRelative A (fun n => C n = true))
    (hh : ComputableIn {oracleFunction C} h) (hDNC : DNCRelative A h) :
    Reduces (OracleJump.jump A) C := by
  obtain ⟨a, m, ha, hm, hmod⟩ := CEApproximation.exists_approximation hAC hCE hh
  exact jump_reduces_of_dnc_approximation hAC ha hm hmod hDNC

end Klr.Computability.Arslanov
