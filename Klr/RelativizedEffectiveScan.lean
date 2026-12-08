module

public import Klr.EffectiveScan
public import Klr.RelativizedEffectiveOpen
public import Klr.RelativizedScanMeasure

/-!
# Effective open events from oracle-computable transcripts

A relatively enumerable condition on finite adaptive transcripts defines a
relatively effective open input event. The finite witness records enough input
bits to determine every query and answer of the proposed transcript.
-/

@[expose] public section

namespace Klr.RelativeEffectiveScan

open _root_.Klr.Computability
open EffectiveScan (boundedAll boundedAll_eq_true)

variable {A : Oracle}

theorem computable_boundedAll {α : Type*} [Primcodable α] [Inhabited α]
    {p : α → ℕ → Bool} (hp : ComputableIn₂ {oracleFunction A} p) :
    ComputableIn {oracleFunction A} (fun a : α × ℕ => boundedAll (p a.1) a.2) := by
  have hi : Primrec (fun a : α × (ℕ × Bool) => (a.1, a.2.1)) :=
    Primrec.fst.pair (Primrec.fst.comp Primrec.snd)
  have hs : ComputableIn {oracleFunction A}
      (fun a : α × (ℕ × Bool) => a.2.2 && p a.1 a.2.1) :=
    RelativeComputable.comp₂ Primrec.and.computableIn₂
      (Primrec.snd.comp Primrec.snd).computableIn
      (RelativeComputable.comp hp hi.computableIn)
  apply RelativeComputable.of_eq
    (RelativeComputable.nat_rec (g := fun a n b => b && p a n)
      (ComputableIn.const true) hs)
  intro a
  induction a.2 with
  | zero => rfl
  | succ n ih => simpa only [boundedAll, Nat.rec_add_one] using congrArg (· && p a.1 n) ih

/-- A finite input prefix supplies every queried coordinate with its prescribed answer. -/
def agrees (π : ScanRuleIn A) (v s : List Bool) : Bool :=
  boundedAll (fun i => decide (π.query (v.take i) < s.length) &&
    decide (s.getD (π.query (v.take i)) false = v.getD i false)) v.length

theorem agrees_eq_true (π : ScanRuleIn A) (v s : List Bool) :
    agrees π v s = true ↔ ∀ i < v.length,
      π.query (v.take i) < s.length ∧
        s.getD (π.query (v.take i)) false = v.getD i false := by
  simp only [agrees, boundedAll_eq_true, Bool.and_eq_true, decide_eq_true_eq]

theorem computable_agrees (π : ScanRuleIn A) :
    ComputableIn {oracleFunction A} (fun p : List Bool × List Bool => agrees π p.1 p.2) := by
  have hq : ComputableIn {oracleFunction A} (fun p : (List Bool × List Bool) × ℕ =>
      π.query (p.1.1.take p.2)) :=
    RelativeComputable.comp (f := π.query)
      (g := fun p : (List Bool × List Bool) × ℕ => p.1.1.take p.2) π.computable_query
      (RelativeComputable.comp₂ (f := fun (n : ℕ) (v : List Bool) => v.take n)
        (g := fun p : (List Bool × List Bool) × ℕ => p.2)
        (h := fun p : (List Bool × List Bool) × ℕ => p.1.1)
        Primrec.list_take.computableIn₂ ComputableIn.snd
        (Primrec.fst.comp Primrec.fst).computableIn)
  have hlen : ComputableIn {oracleFunction A}
      (fun p : (List Bool × List Bool) × ℕ => p.1.2.length) :=
    (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)).computableIn
  have hs : ComputableIn {oracleFunction A} (fun p : (List Bool × List Bool) × ℕ =>
      p.1.2.getD (π.query (p.1.1.take p.2)) false) :=
    RelativeComputable.comp₂ (f := fun (v : List Bool) (n : ℕ) => v.getD n false)
      (g := fun p : (List Bool × List Bool) × ℕ => p.1.2)
      (h := fun p : (List Bool × List Bool) × ℕ => π.query (p.1.1.take p.2))
      (Primrec.list_getD false).computableIn₂
      (Primrec.snd.comp Primrec.fst).computableIn hq
  have hv : ComputableIn {oracleFunction A}
      (fun p : (List Bool × List Bool) × ℕ => p.1.1.getD p.2 false) :=
    ((Primrec.list_getD false).comp (Primrec.fst.comp Primrec.fst) Primrec.snd).computableIn
  have hless : ComputableIn {oracleFunction A} (fun p : (List Bool × List Bool) × ℕ =>
      decide (π.query (p.1.1.take p.2) < p.1.2.length)) :=
    RelativeComputable.comp₂ (f := fun m n : ℕ => decide (m < n))
      (g := fun p : (List Bool × List Bool) × ℕ => π.query (p.1.1.take p.2))
      (h := fun p : (List Bool × List Bool) × ℕ => p.1.2.length)
      Primrec.nat_lt.decide.computableIn₂ hq hlen
  have heq : ComputableIn {oracleFunction A} (fun p : (List Bool × List Bool) × ℕ =>
      decide (p.1.2.getD (π.query (p.1.1.take p.2)) false = p.1.1.getD p.2 false)) :=
    RelativeComputable.comp₂ (f := fun a b : Bool => decide (a = b))
      (g := fun p : (List Bool × List Bool) × ℕ =>
        p.1.2.getD (π.query (p.1.1.take p.2)) false)
      (h := fun p : (List Bool × List Bool) × ℕ => p.1.1.getD p.2 false)
      Primrec.eq.decide.computableIn₂ hs hv
  have hp : ComputableIn₂ {oracleFunction A} (fun p : List Bool × List Bool => fun i =>
      decide (π.query (p.1.take i) < p.2.length) &&
        decide (p.2.getD (π.query (p.1.take i)) false = p.1.getD i false)) :=
    RelativeComputable.comp₂ (f := Bool.and)
      (g := fun p : (List Bool × List Bool) × ℕ =>
        decide (π.query (p.1.1.take p.2) < p.1.2.length))
      (h := fun p : (List Bool × List Bool) × ℕ =>
        decide (p.1.2.getD (π.query (p.1.1.take p.2)) false = p.1.1.getD p.2 false))
      Primrec.and.computableIn₂ hless heq
  exact RelativeComputable.comp
    (f := fun p : (List Bool × List Bool) × ℕ =>
      boundedAll (fun i => decide (π.query (p.1.1.take i) < p.1.2.length) &&
        decide (p.1.2.getD (π.query (p.1.1.take i)) false = p.1.1.getD i false)) p.2)
    (g := fun p : List Bool × List Bool => (p, p.1.length)) (computable_boundedAll hp)
    (Primrec.id.pair (Primrec.list_length.comp Primrec.fst)).computableIn

theorem transcript_of_agrees (π : ScanRuleIn A) (v s : List Bool)
    (h : agrees π v s = true) {X : Cantor} (hX : X ∈ cylinder s) :
    π.transcript X v.length = v := by
  apply (π.transcript_eq_iff X v).mpr
  intro i hi
  obtain ⟨hq, hb⟩ := (agrees_eq_true π v s).mp h i hi
  exact (hX _ hq).trans hb

theorem exists_prefix_agrees (π : ScanRuleIn A) (X : Cantor) (v : List Bool)
    (hv : π.transcript X v.length = v) :
    ∃ s : List Bool, X ∈ cylinder s ∧ agrees π v s = true := by
  classical
  let N := (Finset.univ : Finset (Fin v.length)).sup
    (fun i => π.query (v.take i.val)) + 1
  refine ⟨ScanRule.inputPrefix X N, ScanRule.mem_cylinder_inputPrefix X N, ?_⟩
  rw [agrees_eq_true]
  intro i hi
  have hq : π.query (v.take i) < N := by
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun j : Fin v.length =>
      π.query (v.take j.val)) (Finset.mem_univ ⟨i, hi⟩))
  constructor
  · simpa only [ScanRule.length_inputPrefix] using hq
  · rw [ScanRule.getD_inputPrefix X hq]
    exact (π.transcript_eq_iff X v).mp hv i hi

/-- Input events specified by an enumerable condition on an adaptive transcript. -/
def openEvent (π : ScanRuleIn A) (R : ℕ × List Bool → Prop) (m : ℕ) : Set Cantor :=
  {X | ∃ v, R (m, v) ∧ π.transcript X v.length = v}

/-- Relative enumeration of transcript conditions and finite agreement witnesses
produces one uniform oracle enumeration of the open input events. -/
theorem openEvent_uniform (π : ScanRuleIn A) {R : ℕ × List Bool → Prop}
    (hR : REPredRelative A R) : IsUniformlyEffectivelyOpenRelative A (openEvent π R) := by
  have hi : Primrec (fun p : (ℕ × List Bool) × List Bool => (p.1.1, p.2)) :=
    (Primrec.fst.comp Primrec.fst).pair Primrec.snd
  have hj : Primrec (fun p : (ℕ × List Bool) × List Bool => (p.2, p.1.2)) :=
    Primrec.snd.pair (Primrec.snd.comp Primrec.fst)
  have hR' : REPredRelative A (fun p : (ℕ × List Bool) × List Bool => R (p.1.1, p.2)) :=
    hR.comp (f := fun p : (ℕ × List Bool) × List Bool => (p.1.1, p.2)) hi.computableIn
  have hagrees : ComputableIn {oracleFunction A}
      (fun p : (ℕ × List Bool) × List Bool => agrees π p.2 p.1.2) :=
    RelativeComputable.comp (f := fun p : List Bool × List Bool => agrees π p.1 p.2)
      (g := fun p : (ℕ × List Bool) × List Bool => (p.2, p.1.2))
      (computable_agrees π) hj.computableIn
  have hW : REPredRelative A (fun p : (ℕ × List Bool) × List Bool =>
      R (p.1.1, p.2) ∧ agrees π p.2 p.1.2 = true) :=
    hR'.and (REPredRelative.of_computableIn hagrees)
  refine ⟨fun p => ∃ v, R (p.1, v) ∧ agrees π v p.2 = true,
    hW.exists_projection, fun m => ?_⟩
  ext X
  constructor
  · rintro ⟨v, hR, hv⟩
    obtain ⟨s, hXs, hs⟩ := exists_prefix_agrees π X v hv
    exact ⟨s, ⟨v, hR, hs⟩, hXs⟩
  · rintro ⟨s, ⟨v, hv, hs⟩, hXs⟩
    exact ⟨v, hv, transcript_of_agrees π v s hs hXs⟩

end Klr.RelativeEffectiveScan
