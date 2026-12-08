module

public import Klr.RelativizedBetting
public import Klr.Computability.Join

/-!
# Adaptive source subsequences

This is the source half of the router in Section 2.3 of the manuscript
communicated by Keshav Srinivasan (7 December 2026). After each source bit,
an oracle-computable rule may leave one physical bit unread as a filler.
The rule depends only on the source transcript, never on filler values.

The source scan is total and fresh on every input. Its first `n` queries
occur below `2*n`, and its output is computable from the oracle joined
with the input. Every KL-random input has a computably random source.

The universal-test choice of the routing rule and the relative randomness
of the filler sequence are separate obligations; neither is assumed here.
-/

@[expose] public section

namespace Klr

open _root_.Klr.Computability

namespace ScanRuleIn

variable {A : Oracle}

/-- The infinite sequence of answers to a total scan. -/
def output (π : ScanRuleIn A) (X : Cantor) (n : ℕ) : Bool :=
  X (π.query (π.transcript X n))

@[simp] theorem inputPrefix_output (π : ScanRuleIn A) (X : Cantor) (n : ℕ) :
    ScanRule.inputPrefix (π.output X) n = π.transcript X n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      ScanRule.inputPrefix (π.output X) (n + 1) =
          ScanRule.inputPrefix (π.output X) n ++ [π.output X n] := by
        simp [ScanRule.inputPrefix, List.range_succ]
      _ = π.transcript X (n + 1) := by
        simpa only [ih, output] using (π.transcript_succ X n).symm

/-- A finite scan transcript can be computed using the scan oracle and input. -/
theorem transcript_computableIn (π : ScanRuleIn A) (X : Cantor) :
    ComputableIn {oracleFunction (join A X)} (π.transcript X) := by
  let O : Set (ℕ →. ℕ) := {oracleFunction (join A X)}
  have hq : ComputableIn O π.query :=
    RelativeComputable.join_left π.computable_query X
  have hX : ComputableIn O X :=
    RelativeComputable.join_right (computableIn_oracle X) A
  have hv : ComputableIn O (fun p : Unit × (ℕ × List Bool) => p.2.2) :=
    RelativeComputable.comp ComputableIn.snd ComputableIn.snd
  have hb := RelativeComputable.comp hX (RelativeComputable.comp hq hv)
  have hs : ComputableIn O (fun p : Unit × (ℕ × List Bool) =>
      p.2.2 ++ [X (π.query p.2.2)]) :=
    RelativeComputable.comp₂ (f := List.append) Primrec.list_append.computableIn₂ hv
      (RelativeComputable.comp
        (Primrec.list_cons.comp Primrec.id (Primrec.const [])).computableIn hb)
  have hr := RelativeComputable.nat_rec
    (f := fun _ : Unit => ([] : List Bool))
    (g := fun _ _ v => v ++ [X (π.query v)]) (ComputableIn.const []) hs
  have hi : ComputableIn O (fun n : ℕ => ((), n)) :=
    RelativeComputable.pair (ComputableIn.const ()) ComputableIn.id
  apply RelativeComputable.of_eq (RelativeComputable.comp hr hi)
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun v => v ++ [X (π.query v)]) ih

/-- The entire answer sequence is reducible to the oracle joined with input. -/
theorem output_reduces (π : ScanRuleIn A) (X : Cantor) :
    Reduces (π.output X) (join A X) := by
  apply (reduces_iff_computableIn _ _).mpr
  exact RelativeComputable.comp (f := X) (g := fun n => π.query (π.transcript X n))
    (RelativeComputable.join_right (computableIn_oracle X) A)
    (RelativeComputable.comp (f := π.query) (g := π.transcript X)
      (RelativeComputable.join_left π.computable_query X)
      (π.transcript_computableIn X))

/-- A monotone wager on the answers is the same wager along the physical scan. -/
theorem computablyRandom_output (π : ScanRuleIn A) {X : Cantor}
    (hX : KolmogorovLovelandRandomRelative A X) :
    ComputablyRandomRelative A (π.output X) := by
  intro d hd hs
  apply hX ⟨π, d, hd⟩
  intro bound
  obtain ⟨n, hn⟩ := hs bound
  exact ⟨n, by simpa using hn⟩

end ScanRuleIn

namespace AdaptiveSource

/-- The next physical source coordinate after reading `v`.
Each marked nonempty prefix reserves exactly one filler position. -/
def cursor (mark : List Bool → Bool) (v : List Bool) : ℕ :=
  v.length + ((List.range v.length).map (fun n => bit (mark (v.take (n + 1))))).sum

@[simp] theorem cursor_nil (mark : List Bool → Bool) : cursor mark [] = 0 := rfl

theorem cursor_append (mark : List Bool → Bool) (v : List Bool) (b : Bool) :
    cursor mark (v ++ [b]) = cursor mark v + 1 + bit (mark (v ++ [b])) := by
  have hm : (List.range v.length).map
      (fun n => bit (mark ((v ++ [b]).take (n + 1)))) =
      (List.range v.length).map (fun n => bit (mark (v.take (n + 1)))) := by
    apply List.map_congr_left
    intro n hn
    rw [List.take_append_of_le_length (Nat.succ_le_of_lt (List.mem_range.mp hn))]
  simp only [cursor, List.length_append, List.length_singleton, List.range_succ,
    List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, Nat.add_zero]
  rw [hm]
  have ht : (v ++ [b]).take (v.length + 1) = v ++ [b] := by simp
  rw [ht]
  omega

private theorem bit_le_one (b : Bool) : bit b ≤ 1 := by cases b <;> decide

/-- Appending source bits advances at least once and at most twice per bit. -/
theorem cursor_append_bounds (mark : List Bool → Bool) (v w : List Bool) :
    cursor mark v + w.length ≤ cursor mark (v ++ w) ∧
      cursor mark (v ++ w) ≤ cursor mark v + 2 * w.length := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    rw [← List.append_assoc, cursor_append]
    have hb := bit_le_one (mark ((v ++ w) ++ [b]))
    simp only [List.length_append, List.length_singleton]
    omega

/-- In particular, no source search can exhaust the supply of fresh bits. -/
theorem cursor_bounds (mark : List Bool → Bool) (v : List Bool) :
    v.length ≤ cursor mark v ∧ cursor mark v ≤ 2 * v.length := by
  simpa using cursor_append_bounds mark [] v

theorem cursor_take_lt (mark : List Bool → Bool) (v : List Bool) {n : ℕ}
    (hn : n < v.length) : cursor mark (v.take n) < cursor mark v := by
  have h := (cursor_append_bounds mark (v.take n) (v.drop n)).1
  rw [List.take_append_drop] at h
  simp only [List.length_drop] at h
  omega

/-- Computing all routing decisions for a finite transcript uses the same oracle. -/
theorem cursor_computableIn {A : Oracle} {mark : List Bool → Bool}
    (hm : ComputableIn {oracleFunction A} mark) :
    ComputableIn {oracleFunction A} (cursor mark) := by
  have ht : ComputableIn {oracleFunction A}
      (fun p : List Bool × ℕ => p.1.take (p.2 + 1)) :=
    RelativeComputable.comp₂ (f := List.take) Primrec.list_take.computableIn₂
      (RelativeComputable.comp Primrec.succ.computableIn ComputableIn.snd)
      ComputableIn.fst
  have hb : ComputableIn₂ {oracleFunction A}
      (fun (v : List Bool) (n : ℕ) => bit (mark (v.take (n + 1)))) :=
    RelativeComputable.comp bit_primrec.computableIn (RelativeComputable.comp hm ht)
  have hlist := RelativeComputable.comp (RelativeComputable.tabulate hb)
    (RelativeComputable.pair ComputableIn.id Primrec.list_length.computableIn)
  exact RelativeComputable.comp₂ (f := Nat.add) Primrec.nat_add.computableIn₂
    Primrec.list_length.computableIn
    (RelativeComputable.comp (Primrec.list_sum Primrec.id).computableIn hlist)

/-- Source bits form a legal total scan for every oracle-computable routing rule. -/
def scan {A : Oracle} (mark : List Bool → Bool)
    (hm : ComputableIn {oracleFunction A} mark) : ScanRuleIn A where
  query := cursor mark
  computable_query := cursor_computableIn hm
  fresh := fun v _ hn => Nat.ne_of_lt (cursor_take_lt mark v hn)

/-- The `n`th source bit has physical coordinate between `n` and `2*n`. -/
theorem query_bounds {A : Oracle} (mark : List Bool → Bool)
    (hm : ComputableIn {oracleFunction A} mark) (X : Cantor) (n : ℕ) :
    n ≤ (scan mark hm).query ((scan mark hm).transcript X n) ∧
      (scan mark hm).query ((scan mark hm).transcript X n) ≤ 2 * n := by
  simpa [scan] using cursor_bounds mark ((scan mark hm).transcript X n)

/-- The source sequence is computable from the input together with the oracle. -/
theorem source_reduces {A : Oracle} (mark : List Bool → Bool)
    (hm : ComputableIn {oracleFunction A} mark) (X : Cantor) :
    Reduces ((scan mark hm).output X) (join A X) :=
  (scan mark hm).output_reduces X

/-- The source half of the adaptive splitting lemma. -/
theorem source_computablyRandom {A : Oracle} (mark : List Bool → Bool)
    (hm : ComputableIn {oracleFunction A} mark) {X : Cantor}
    (hX : KolmogorovLovelandRandomRelative A X) :
    ComputablyRandomRelative A ((scan mark hm).output X) :=
  (scan mark hm).computablyRandom_output hX

end AdaptiveSource

end Klr
