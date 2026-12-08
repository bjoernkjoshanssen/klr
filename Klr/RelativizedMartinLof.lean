module

public import Klr.RelativizedEffectiveOpen
public import Klr.MartinLof
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Martin-Löf tests and randomness relative to an oracle

Test levels are numbered from zero. The bound is `(1/2)^n`; shifting the paper's
positive numbering by one gives the same randomness notion. Every test carries
one actual finite oracle-program code, enforcing uniform effectiveness across levels.
-/

@[expose] public section

namespace Klr

open MeasureTheory
open _root_.Klr.Computability

variable {A B : Oracle}
open scoped ENNReal

/-- A Martin-Löf test is one program enumerating all its levels, with the usual bounds. -/
structure MartinLofTestRelative (A : Oracle) where
  code : ℕ
  measure_le : ∀ n, fairCoin (programOpenRelative A code n) ≤ (1 / 2 : ℝ≥0∞) ^ n

namespace MartinLofTestRelative

/-- Every uniformly effectively open family satisfying the bounds is represented by a test. -/
theorem exists_of_uniform {U : ℕ → Set Cantor} (hU : IsUniformlyEffectivelyOpenRelative A U)
    (hbound : ∀ n, fairCoin (U n) ≤ (1 / 2 : ℝ≥0∞) ^ n) :
    ∃ T : MartinLofTestRelative A, ∀ n, programOpenRelative A T.code n = U n := by
  obtain ⟨c, hc⟩ := (isUniformlyEffectivelyOpenRelative_iff_exists_program).mp hU
  exact ⟨⟨c, fun n => by rw [← hc n]; exact hbound n⟩, fun n => (hc n).symm⟩

/-- The `n`th open level of a test. -/
def level (T : MartinLofTestRelative A) (n : ℕ) : Set Cantor := programOpenRelative A T.code n

theorem uniform (T : MartinLofTestRelative A) : IsUniformlyEffectivelyOpenRelative A T.level :=
  programOpenRelative_uniform A T.code

theorem measurableSet_level (T : MartinLofTestRelative A) (n : ℕ) : MeasurableSet (T.level n) :=
  (T.uniform.level n).measurableSet

/-- A sequence fails a test when it belongs to all of its levels. -/
def Fails (T : MartinLofTestRelative A) (X : Cantor) : Prop := ∀ n, X ∈ T.level n

theorem measure_failure (T : MartinLofTestRelative A) : fairCoin {X | T.Fails X} = 0 := by
  apply ENNReal.eq_zero_of_le_mul_pow (ε := 1) (r := (1 / 2 : ℝ≥0∞)) (by norm_num)
  intro n
  simpa using (measure_mono (show {X | T.Fails X} ⊆ T.level n from fun _ h => h n)).trans
    (T.measure_le n)

theorem ae_not_fails (T : MartinLofTestRelative A) : ∀ᵐ X ∂fairCoin, ¬T.Fails X := by
  simpa only [ae_iff, not_not] using T.measure_failure

instance : Countable (MartinLofTestRelative A) :=
  Function.Injective.countable (f := (MartinLofTestRelative.code (A := A))) (by
    intro T S h
    cases T
    cases S
    cases h
    rfl)

end MartinLofTestRelative

/-- Martin-Löf randomness for the fair-coin measure. -/
def MartinLofRandomRelative (A : Oracle) (X : Cantor) : Prop :=
  ∀ T : MartinLofTestRelative A, ¬T.Fails X

theorem not_martinLofRandomRelative_iff (X : Cantor) :
    ¬MartinLofRandomRelative A X ↔ ∃ T : MartinLofTestRelative A, T.Fails X := by
  simp [MartinLofRandomRelative]

theorem not_martinLofRandomRelative_of_mem (T : MartinLofTestRelative A) {X : Cantor}
    (hX : ∀ n, X ∈ T.level n) : ¬MartinLofRandomRelative A X :=
  fun h => h T hX

/-- The usual set-based formulation can be used without manipulating program codes. -/
theorem not_martinLofRandomRelative_of_uniform {U : ℕ → Set Cantor}
    (hU : IsUniformlyEffectivelyOpenRelative A U)
    (hbound : ∀ n, fairCoin (U n) ≤ (1 / 2 : ℝ≥0∞) ^ n)
    {X : Cantor} (hX : ∀ n, X ∈ U n) : ¬MartinLofRandomRelative A X := by
  obtain ⟨T, hT⟩ := MartinLofTestRelative.exists_of_uniform hU hbound
  apply not_martinLofRandomRelative_of_mem T
  intro n
  change X ∈ programOpenRelative A T.code n
  rw [hT n]
  exact hX n

/-- Equivalence with the standard definition using uniformly effectively open sets. -/
theorem martinLofRandomRelative_iff (X : Cantor) :
    MartinLofRandomRelative A X ↔
      ∀ U : ℕ → Set Cantor, IsUniformlyEffectivelyOpenRelative A U →
        (∀ n, fairCoin (U n) ≤ (1 / 2 : ℝ≥0∞) ^ n) → ∃ n, X ∉ U n := by
  classical
  constructor
  · intro h U hU hb
    by_contra hfail
    have hX : ∀ n, X ∈ U n := by simpa using hfail
    exact not_martinLofRandomRelative_of_uniform hU hb hX h
  · intro h T hf
    obtain ⟨n, hn⟩ := h T.level T.uniform T.measure_le
    exact hn (hf n)

/-- Every individual effective test has a null failure set, and there are countably many codes. -/
theorem ae_martinLofRandomRelative : ∀ᵐ X ∂fairCoin, MartinLofRandomRelative A X :=
  ae_all_iff.mpr fun T => T.ae_not_fails

theorem exists_martinLofRandomRelative : ∃ X : Cantor, MartinLofRandomRelative A X :=
  ae_martinLofRandomRelative.exists

/-- Strengthening the oracle can only strengthen Martin-Löf randomness. -/
theorem MartinLofRandomRelative.of_reduces {X : Cantor}
    (hX : MartinLofRandomRelative B X) (hAB : Reduces A B) :
    MartinLofRandomRelative A X := by
  rw [martinLofRandomRelative_iff] at hX ⊢
  intro U hU hbound
  exact hX U (hU.transfer hAB) hbound

/-- Relative randomness always implies ordinary Martin-Löf randomness. -/
theorem MartinLofRandomRelative.martinLofRandom {X : Cantor}
    (hX : MartinLofRandomRelative A X) : MartinLofRandom X := by
  rw [martinLofRandomRelative_iff] at hX
  rw [martinLofRandom_iff]
  intro U hU hbound
  exact hX U (IsUniformlyEffectivelyOpenRelative.relative hU) hbound

/-- A computable oracle gives exactly the existing ordinary randomness notion. -/
theorem martinLofRandomRelative_iff_of_computable (hA : Computable A) (X : Cantor) :
    MartinLofRandomRelative A X ↔ MartinLofRandom X := by
  constructor
  · exact MartinLofRandomRelative.martinLofRandom
  · intro hX
    rw [martinLofRandom_iff] at hX
    rw [martinLofRandomRelative_iff]
    intro U hU hbound
    exact hX U ((IsUniformlyEffectivelyOpenRelative.iff_of_computable hA).mp hU) hbound

@[simp] theorem martinLofRandomRelative_zeroOracle_iff (X : Cantor) :
    MartinLofRandomRelative zeroOracle X ↔ MartinLofRandom X :=
  martinLofRandomRelative_iff_of_computable computable_zeroOracle X

end Klr
