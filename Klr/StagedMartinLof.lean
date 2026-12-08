module

public import Klr.RelativizedMartinLof

/-!
# Universal tests with finite oracle-computable stages

The stage interface used by the adaptive router records actual finite lists of
cylinders. Membership witnesses persist at later stages. Universality concerns
the existing Martin-Löf randomness predicate and is an explicit proved field,
not a new randomness convention.
-/

@[expose] public section

namespace Klr

open MeasureTheory
open _root_.Klr.Computability
open scoped ENNReal

/-- A universal relative Martin-Löf test, together with increasing finite
cylinder enumerations that are computable uniformly in the level and stage. -/
structure UniversalMartinLofTestRelative (A : Oracle) where
  test : MartinLofTestRelative A
  stage : ℕ → ℕ → List (List Bool)
  computable_stage : ComputableIn₂ {oracleFunction A} stage
  stage_mono : ∀ n {s t}, s ≤ t → stage n s ⊆ stage n t
  level_eq : ∀ n, test.level n = ⋃ s, cylinderUnion (fun σ => σ ∈ stage n s)
  universal : ∀ X, ¬MartinLofRandomRelative A X ↔ test.Fails X

namespace UniversalMartinLofTestRelative

variable {A : Oracle}

theorem mem_level_iff (U : UniversalMartinLofTestRelative A) (n : ℕ) (X : Cantor) :
    X ∈ U.test.level n ↔ ∃ s σ, σ ∈ U.stage n s ∧ X ∈ cylinder σ := by
  rw [U.level_eq]
  simp only [Set.mem_iUnion, cylinderUnion, Set.mem_ofPred_eq]

theorem stage_subset_level (U : UniversalMartinLofTestRelative A) (n s : ℕ) :
    cylinderUnion (fun σ => σ ∈ U.stage n s) ⊆ U.test.level n := by
  intro X hX
  exact (U.mem_level_iff n X).mpr ⟨s, hX⟩

theorem stage_measure_le (U : UniversalMartinLofTestRelative A) (n s : ℕ) :
    fairCoin (cylinderUnion (fun σ => σ ∈ U.stage n s)) ≤ (1 / 2 : ℝ≥0∞) ^ n :=
  (measure_mono (U.stage_subset_level n s)).trans (U.test.measure_le n)

theorem not_random_iff_mem_stages (U : UniversalMartinLofTestRelative A) (X : Cantor) :
    ¬MartinLofRandomRelative A X ↔
      ∀ n, ∃ s σ, σ ∈ U.stage n s ∧ X ∈ cylinder σ := by
  rw [U.universal]
  exact forall_congr' fun n => U.mem_level_iff n X

end UniversalMartinLofTestRelative

end Klr
