module

public import Klr.FiniteClopen
public import Klr.StagedMartinLof
public import Klr.Computability.Join
public import Klr.Computability.RelativeWitness

/-!
# Computing finite stages that cover a nonrandom sequence

Membership in a finite union of cylinders is decidable from a finite prefix of
the sequence. Searching the finite stages of a failed universal test therefore
uses only the join of the base oracle and the sequence. The selected stage need
not be least; persistence of the finite enumeration is all the later domination
argument uses.
-/

@[expose] public section

namespace Klr

open _root_.Klr.Computability

namespace ScanRule

/-- Finite prefixes are computable in any oracle computing the sequence. -/
theorem inputPrefix_computableIn {A : Oracle} {X : Cantor}
    (hX : ComputableIn {oracleFunction A} X) :
    ComputableIn {oracleFunction A} (inputPrefix X) := by
  have hb : ComputableIn₂ {oracleFunction A} (fun (_ : Unit) (n : ℕ) => X n) :=
    RelativeComputable.comp (f := X) (g := fun p : Unit × ℕ => p.2)
      hX ComputableIn.snd
  exact RelativeComputable.comp
    (f := fun p : Unit × ℕ => (List.range p.2).map X)
    (g := fun n : ℕ => ((), n)) (RelativeComputable.tabulate hb)
    ((Primrec.const ()).pair Primrec.id).computableIn

end ScanRule

namespace UniversalMartinLofTestRelative

variable {A : Oracle}

/-- The finite membership check reads enough bits to decide every listed cylinder. -/
def stageHit (U : UniversalMartinLofTestRelative A) (X : Cantor) (k s : ℕ) : Bool :=
  FiniteClopen.covered (U.stage k s)
    (ScanRule.inputPrefix X (FiniteClopen.depth (U.stage k s)))

theorem stageHit_iff (U : UniversalMartinLofTestRelative A) (X : Cantor) (k s : ℕ) :
    U.stageHit X k s = true ↔ X ∈ FiniteClopen.event (U.stage k s) :=
  FiniteClopen.covered_inputPrefix_iff _ _ (fun _ hs => FiniteClopen.length_le_depth hs)

theorem stageHit_computableIn (U : UniversalMartinLofTestRelative A) (X : Cantor) :
    ComputableIn₂ {oracleFunction (join A X)} (U.stageHit X) := by
  have hs : ComputableIn₂ {oracleFunction (join A X)} U.stage :=
    RelativeComputable.join_left U.computable_stage X
  have hd : ComputableIn {oracleFunction (join A X)}
      (fun p : ℕ × ℕ => FiniteClopen.depth (U.stage p.1 p.2)) :=
    RelativeComputable.comp FiniteClopen.depth_computable.computableIn hs
  have hp : ComputableIn {oracleFunction (join A X)}
      (fun p : ℕ × ℕ => ScanRule.inputPrefix X (FiniteClopen.depth (U.stage p.1 p.2))) :=
    RelativeComputable.comp
      (ScanRule.inputPrefix_computableIn
        (RelativeComputable.join_right (computableIn_oracle X) A)) hd
  exact RelativeComputable.comp₂ (f := FiniteClopen.covered)
    (g := fun p : ℕ × ℕ => U.stage p.1 p.2)
    (h := fun p : ℕ × ℕ => ScanRule.inputPrefix X (FiniteClopen.depth (U.stage p.1 p.2)))
    FiniteClopen.covered_computable.computableIn hs hp

/-- A nonrandom sequence computes, together with the base oracle, a covering
finite stage at every test level. No oracle for infinite open-set membership is used. -/
theorem exists_computableIn_hittingStages (U : UniversalMartinLofTestRelative A)
    {X : Cantor} (hX : ¬MartinLofRandomRelative A X) :
    ∃ f : ℕ → ℕ, ComputableIn {oracleFunction (join A X)} f ∧
      ∀ k, X ∈ FiniteClopen.event (U.stage k (f k)) := by
  have htotal : ∀ k, ∃ s, U.stageHit X k s = true := by
    intro k
    obtain ⟨s, σ, hs, hσ⟩ := (U.not_random_iff_mem_stages X).mp hX k
    exact ⟨s, (U.stageHit_iff X k s).mpr ⟨σ, hs, hσ⟩⟩
  obtain ⟨f, hf, hhit⟩ := RelativeSearch.exists_computableIn_witness
    (U.stageHit_computableIn X) htotal
  exact ⟨f, hf, fun k => (U.stageHit_iff X k (f k)).mp (hhit k)⟩

/-- The even levels leave enough measure for the weighted clopen martingale. -/
theorem exists_computableIn_evenHittingStages (U : UniversalMartinLofTestRelative A)
    {X : Cantor} (hX : ¬MartinLofRandomRelative A X) :
    ∃ f : ℕ → ℕ, ComputableIn {oracleFunction (join A X)} f ∧
      ∀ k, X ∈ FiniteClopen.event (U.stage (2 * (k + 1)) (f k)) := by
  obtain ⟨f, hf, hhit⟩ := U.exists_computableIn_hittingStages hX
  refine ⟨fun k => f (2 * (k + 1)), ?_, fun k => hhit (2 * (k + 1))⟩
  exact RelativeComputable.comp hf
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.succ).computableIn

end UniversalMartinLofTestRelative

end Klr
