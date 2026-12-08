module

public import Klr.Computability.Join

/-!
# Boolean computation and relative decidable predicates

These bridges identify the hierarchy's numerical characteristic functions with
the typed Boolean computations used by finite searches and approximations.
-/

@[expose] public section

namespace Klr.Computability.ArithmeticHierarchy

theorem recursivePred_iff_computableIn (A : Oracle) (P : ℕ → Prop) :
    RecursivePred A P ↔ ComputableIn {oracleFunction A} (predicateOracle P) :=
  (recursivePred_iff_reduces A P).trans (reduces_iff_computableIn _ _)

theorem RecursivePred.computableIn {A : Oracle} {P : ℕ → Prop}
    (h : RecursivePred A P) : ComputableIn {oracleFunction A} (predicateOracle P) :=
  (recursivePred_iff_computableIn A P).mp h

theorem RecursivePred.congr {A : Oracle} {P Q : ℕ → Prop}
    (h : RecursivePred A P) (he : ∀ n, P n ↔ Q n) : RecursivePred A Q :=
  Form.congr (n := 0) (s := true) h he

/-- A computed Boolean value decides its truth predicate in the same oracle. -/
theorem recursivePred_of_computableIn_bool {A : Oracle} {r : ℕ → Bool}
    (hr : ComputableIn {oracleFunction A} r) : RecursivePred A (fun n => r n = true) := by
  apply (recursivePred_iff_computableIn _ _).mpr
  apply RelativeComputable.of_eq hr
  intro n
  classical
  cases h : r n <;> simp [predicateOracle, h]

end Klr.Computability.ArithmeticHierarchy
