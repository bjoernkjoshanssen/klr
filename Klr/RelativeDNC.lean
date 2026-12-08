module

public import Klr.RelativePartialGraph
public import Klr.UniversalMartinLof
public import Klr.StagedTestHitting
public import Klr.Computability.DNC

/-!
# Relative ML randomness computes a diagonal-avoiding function

For any partial numerical function `d` recursive in the base oracle, the
`n`th test level forbids agreement of `d e` with the code of the random
sequence's prefix of length `n + e + 1`, for every `e`. At each index there
is at most one forbidden cylinder, of measure `2^(-(n+e+1))`; their geometric
sum is at most `2^(-n)`.

An avoided test level therefore gives a single prefix-length offset whose
prefix-code function disagrees with `d` at every input. That function is
computable from the random sequence alone. The finite offset is a constant
in its program; no effective procedure to select that offset is claimed.
This shifted-prefix argument avoids a separate finite-correction step.
-/

@[expose] public section

namespace Klr

open MeasureTheory Encodable
open _root_.Klr.Computability
open scoped ENNReal

namespace DiagonalAvoidanceTest

variable (d : ℕ →. ℕ)

/-- The forbidden cylinder at one index, or the empty event if the returned
value is not a code for a word of the prescribed length. -/
def component (n e : ℕ) : Set Cantor :=
  cylinderUnion (fun σ => σ.length = n + e + 1 ∧ encode σ ∈ d e)

/-- The level simultaneously forbids agreement at every numerical input. -/
def level (n : ℕ) : Set Cantor := ⋃ e, component d n e

theorem component_measure_le (n e : ℕ) :
    fairCoin (component d n e) ≤ (1 / 2 : ℝ≥0∞) ^ (n + e + 1) := by
  by_cases h : ∃ σ : List Bool, σ.length = n + e + 1 ∧ encode σ ∈ d e
  · obtain ⟨σ, hlen, hσ⟩ := h
    have hsub : component d n e ⊆ cylinder σ := by
      rintro X ⟨τ, hτ, hX⟩
      have he : τ = σ := encode_injective (Part.mem_unique hτ.2 hσ)
      simpa only [he] using hX
    exact (measure_mono hsub).trans_eq (by rw [fairCoin_cylinder, hlen])
  · have he : component d n e = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro X ⟨σ, hσ, _⟩
      exact h ⟨σ, hσ⟩
    rw [he, measure_empty]
    exact zero_le

theorem level_measure_le (n : ℕ) :
    fairCoin (level d n) ≤ (1 / 2 : ℝ≥0∞) ^ n := by
  calc
    fairCoin (level d n) ≤ ∑' e, fairCoin (component d n e) := measure_iUnion_le _
    _ ≤ ∑' e : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + e + 1) :=
      tsum_le_tsum fun e => component_measure_le d n e
    _ = _ := UniversalMartinLof.tsum_budget n

/-- Single-valuedness supplies the measure bound; actual relative computation
supplies the uniform enumeration of all forbidden cylinders. -/
theorem uniform {A : Oracle} (hd : Nat.RecursiveIn {oracleFunction A} d) :
    IsUniformlyEffectivelyOpenRelative A (level d) := by
  have hg : REPredRelative A (fun p : (ℕ × List Bool) × ℕ =>
      encode p.1.2 ∈ d p.2) :=
    (REPredRelative.graph hd).comp
      (Primrec.snd.pair (Primrec.encode.comp (Primrec.snd.comp Primrec.fst))).computableIn
  have hl : REPredRelative A (fun p : (ℕ × List Bool) × ℕ =>
      p.1.2.length = p.1.1 + p.2 + 1) := by
    have hc : Primrec (fun p : (ℕ × List Bool) × ℕ =>
        decide (p.1.2.length = p.1.1 + p.2 + 1)) :=
      Primrec.eq.decide.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
    exact (REPredRelative.of_computableIn hc.computableIn).of_eq fun _ => by simp
  refine ⟨fun p => ∃ e, p.2.length = p.1 + e + 1 ∧ encode p.2 ∈ d e,
    (hl.and hg).exists_projection, ?_⟩
  intro n
  ext X
  simp only [level, component, Set.mem_iUnion, cylinderUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e, σ, hσ, hX⟩
    exact ⟨σ, ⟨e, hσ⟩, hX⟩
  · rintro ⟨σ, ⟨e, hσ⟩, hX⟩
    exact ⟨e, σ, hσ, hX⟩

/-- Agreement of the coded prefix with the partial output places the sequence
in the corresponding test level. -/
theorem mem_level_of_prefix_code {X : Cantor} {n e : ℕ}
    (h : encode (ScanRule.inputPrefix X (n + e + 1)) ∈ d e) : X ∈ level d n := by
  apply Set.mem_iUnion.mpr
  exact ⟨e, ScanRule.inputPrefix X (n + e + 1),
    ⟨ScanRule.length_inputPrefix _ _, h⟩, ScanRule.mem_cylinder_inputPrefix _ _⟩

end DiagonalAvoidanceTest

namespace MartinLofRandomRelative

/-- A relative ML-random sequence computes, by coding suitably shifted
prefixes, a total function avoiding every value of a fixed relative partial
recursive function. The output function needs only the sequence as oracle. -/
theorem exists_computableIn_avoiding {A : Oracle} {X : Cantor}
    (hX : MartinLofRandomRelative A X) {d : ℕ →. ℕ}
    (hd : Nat.RecursiveIn {oracleFunction A} d) :
    ∃ f : ℕ → ℕ, ComputableIn {oracleFunction X} f ∧ ∀ e, f e ∉ d e := by
  obtain ⟨n, hn⟩ := (martinLofRandomRelative_iff X).mp hX
    (DiagonalAvoidanceTest.level d) (DiagonalAvoidanceTest.uniform d hd)
    (DiagonalAvoidanceTest.level_measure_le d)
  refine ⟨fun e => encode (ScanRule.inputPrefix X (n + e + 1)), ?_, ?_⟩
  · exact RelativeComputable.comp Primrec.encode.computableIn
      (RelativeComputable.comp
        (ScanRule.inputPrefix_computableIn (computableIn_oracle X))
        (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.const n) Primrec.id)).computableIn)
  · intro e he
    exact hn (DiagonalAvoidanceTest.mem_level_of_prefix_code d he)

/-- Relative ML randomness computes a DNC function for the actual
single-valued oracle-program enumeration. -/
theorem exists_dnc {A : Oracle} {X : Cantor}
    (hX : MartinLofRandomRelative A X) :
    ∃ f : ℕ → ℕ, ComputableIn {oracleFunction X} f ∧ DNCRelative A f :=
  hX.exists_computableIn_avoiding (OracleEnumeration.diagonal_recursive A)

end MartinLofRandomRelative

end Klr
