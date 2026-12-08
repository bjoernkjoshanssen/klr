module

public import Klr.Computability.OracleEnumeration

/-!
# Relative diagonally noncomputable functions

The diagonal uses the genuine single-valued partial evaluation of the
acceptable oracle-program enumeration. Divergent diagonal computations place
no restriction on the total function.
-/

@[expose] public section

namespace Klr.Computability

/-- A total function differs from every defined diagonal value in the oracle
enumeration. -/
def DNCRelative (A : Oracle) (f : ℕ → ℕ) : Prop :=
  ∀ e, f e ∉ OracleEnumeration.eval A e e

/-- Completeness of the enumeration rules out a DNC function computed by
the same base oracle. -/
theorem DNCRelative.not_computableIn {A : Oracle} {f : ℕ → ℕ}
    (hf : DNCRelative A f) : ¬ ComputableIn {oracleFunction A} f := by
  intro hc
  obtain ⟨e, he⟩ := OracleEnumeration.exists_code (RecursiveIn.iff_nat.mp hc)
  apply hf e
  rw [he]
  exact Part.mem_some _

end Klr.Computability
