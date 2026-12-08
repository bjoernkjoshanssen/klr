module

public import Klr.AdaptiveSource
public import Klr.RelativizedScanMeasure
public import Mathlib.Order.Monotone.Basic

/-!
# An online counter for adaptive source routing

The current test level advances by one when a finite source prefix passes
its current check. Each advance reserves one filler position. The counter
is computed from source answers alone, and the generic source scan reads
physical coordinate `n + counter n` at source time `n`.
-/

@[expose] public section

namespace Klr.AdaptiveRouter

open _root_.Klr.Computability

variable (hit : ℕ → List Bool → Bool)

/-- Replay the first `n` source-prefix checks on a fixed finite word. -/
def levelAux (v : List Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let j := levelAux v n
    j + bit (hit j (v.take (n + 1)))

/-- Number of fillers designated after reading a finite source word. -/
def level (v : List Bool) : ℕ := levelAux hit v v.length

/-- A nonempty source prefix reserves a filler exactly when its current check passes. -/
def mark (v : List Bool) : Bool := hit (levelAux hit v (v.length - 1)) v

@[simp] theorem levelAux_zero (v : List Bool) : levelAux hit v 0 = 0 := rfl

theorem levelAux_succ (v : List Bool) (n : ℕ) :
    levelAux hit v (n + 1) =
      levelAux hit v n + bit (hit (levelAux hit v n) (v.take (n + 1))) := rfl

theorem levelAux_append (v w : List Bool) {n : ℕ} (hn : n ≤ v.length) :
    levelAux hit (v ++ w) n = levelAux hit v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [levelAux_succ, levelAux_succ, ih (by omega),
      List.take_append_of_le_length hn]

@[simp] theorem level_nil : level hit [] = 0 := rfl

theorem mark_append (v : List Bool) (b : Bool) :
    mark hit (v ++ [b]) = hit (level hit v) (v ++ [b]) := by
  simp only [mark, List.length_append, List.length_singleton, Nat.add_sub_cancel,
    levelAux_append hit v [b] le_rfl, level]

theorem level_append (v : List Bool) (b : Bool) :
    level hit (v ++ [b]) = level hit v + bit (mark hit (v ++ [b])) := by
  rw [mark_append]
  unfold level
  rw [List.length_append, List.length_singleton, levelAux_succ,
    levelAux_append hit v [b] le_rfl]
  have ht : (v ++ [b]).take (v.length + 1) = v ++ [b] := by simp
  rw [ht]

/-- The generic cursor counts exactly one omitted position per level advance. -/
theorem cursor_mark_eq (v : List Bool) :
    AdaptiveSource.cursor (mark hit) v = v.length + level hit v := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v b ih =>
    rw [AdaptiveSource.cursor_append, level_append, List.length_append,
      List.length_singleton, ih]
    omega

theorem levelAux_computableIn {A : Oracle}
    (hh : ComputableIn₂ {oracleFunction A} hit) :
    ComputableIn₂ {oracleFunction A} (levelAux hit) := by
  have hv : Primrec (fun p : List Bool × (ℕ × ℕ) => p.1) := Primrec.fst
  have hn : Primrec (fun p : List Bool × (ℕ × ℕ) => p.2.1 + 1) :=
    Primrec.succ.comp (Primrec.fst.comp Primrec.snd)
  have hj : Primrec (fun p : List Bool × (ℕ × ℕ) => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hp : Primrec (fun p : List Bool × (ℕ × ℕ) => p.1.take (p.2.1 + 1)) :=
    Primrec.list_take.comp hn hv
  have hh' := RelativeComputable.comp₂ (f := hit)
    (g := fun p : List Bool × (ℕ × ℕ) => p.2.2)
    (h := fun p : List Bool × (ℕ × ℕ) => p.1.take (p.2.1 + 1))
    hh hj.computableIn hp.computableIn
  have hb := RelativeComputable.comp (f := bit)
    (g := fun p : List Bool × (ℕ × ℕ) => hit p.2.2 (p.1.take (p.2.1 + 1)))
    bit_primrec.computableIn hh'
  have hs := RelativeComputable.comp₂ (f := Nat.add)
    (g := fun p : List Bool × (ℕ × ℕ) => p.2.2)
    (h := fun p : List Bool × (ℕ × ℕ) => bit (hit p.2.2 (p.1.take (p.2.1 + 1))))
    Primrec.nat_add.computableIn₂ hj.computableIn hb
  apply RelativeComputable.of_eq (RelativeComputable.nat_rec
    (f := fun _ : List Bool => 0)
    (g := fun v n j => j + bit (hit j (v.take (n + 1))))
    (ComputableIn.const 0) hs)
  rintro ⟨v, n⟩
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun j => j + bit (hit j (v.take (n + 1)))) ih

theorem level_computableIn {A : Oracle}
    (hh : ComputableIn₂ {oracleFunction A} hit) :
    ComputableIn {oracleFunction A} (level hit) :=
  RelativeComputable.comp (f := fun p : List Bool × ℕ => levelAux hit p.1 p.2)
    (g := fun v : List Bool => (v, v.length)) (levelAux_computableIn hit hh)
    (Primrec.id.pair Primrec.list_length).computableIn

theorem mark_computableIn {A : Oracle}
    (hh : ComputableIn₂ {oracleFunction A} hit) :
    ComputableIn {oracleFunction A} (mark hit) := by
  have hi : Primrec (fun v : List Bool => (v, v.length - 1)) :=
    Primrec.id.pair (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1))
  have hj := RelativeComputable.comp
    (f := fun p : List Bool × ℕ => levelAux hit p.1 p.2)
    (g := fun v : List Bool => (v, v.length - 1)) (levelAux_computableIn hit hh) hi.computableIn
  exact RelativeComputable.comp₂ (f := hit)
    (g := fun v : List Bool => levelAux hit v (v.length - 1))
    (h := fun v : List Bool => v) hh hj ComputableIn.id

/-- The level counter along an infinite source sequence. -/
def counter (S : Cantor) (n : ℕ) : ℕ := level hit (ScanRule.inputPrefix S n)

@[simp] theorem counter_zero (S : Cantor) : counter hit S 0 = 0 := rfl

theorem inputPrefix_succ (S : Cantor) (n : ℕ) :
    ScanRule.inputPrefix S (n + 1) = ScanRule.inputPrefix S n ++ [S n] := by
  simp [ScanRule.inputPrefix, List.range_succ]

theorem counter_succ (S : Cantor) (n : ℕ) :
    counter hit S (n + 1) = counter hit S n +
      bit (hit (counter hit S n) (ScanRule.inputPrefix S (n + 1))) := by
  simp only [counter, inputPrefix_succ, level_append, mark_append]

theorem counter_mono (S : Cantor) : Monotone (counter hit S) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [counter_succ]
  omega

/-- A missed test level prevents the counter from passing that level. -/
theorem counter_le_of_miss (S : Cantor) (j : ℕ)
    (hmiss : ∀ n, hit j (ScanRule.inputPrefix S n) = false) :
    ∀ n, counter hit S n ≤ j := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [counter_succ]
    by_cases he : counter hit S n = j
    · rw [he, hmiss, bit]
      simp
    · have hb : bit (hit (counter hit S n) (ScanRule.inputPrefix S (n + 1))) ≤ 1 := by
        cases hit (counter hit S n) (ScanRule.inputPrefix S (n + 1)) <;> decide
      omega

/-- Persistent success at each level makes the level counter unbounded. -/
theorem counter_unbounded (S : Cantor)
    (hevent : ∀ j, ∃ N, ∀ n ≥ N, hit j (ScanRule.inputPrefix S n) = true) :
    ∀ j, ∃ n, j ≤ counter hit S n := by
  intro j
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨N, hN⟩ := hevent j
    let m := max n N
    have hm : j ≤ counter hit S m := hn.trans (counter_mono hit S (le_max_left n N))
    by_cases hj : j + 1 ≤ counter hit S m
    · exact ⟨m, hj⟩
    · have he : counter hit S m = j := by omega
      refine ⟨m + 1, ?_⟩
      rw [counter_succ, he, hN (m + 1) (by dsimp [m]; omega)]
      simp [bit]

/-- Infinitely many source times designate a filler when the counter is unbounded. -/
theorem infinitely_many_hits (S : Cantor)
    (hu : ∀ j, ∃ n, j ≤ counter hit S n) :
    ∀ N, ∃ n ≥ N, hit (counter hit S n) (ScanRule.inputPrefix S (n + 1)) = true := by
  intro N
  by_contra! hnone
  have hf : ∀ n ≥ N,
      hit (counter hit S n) (ScanRule.inputPrefix S (n + 1)) = false := by
    intro n hn
    exact Bool.eq_false_iff.mpr (hnone n hn)
  have hc : ∀ k, counter hit S (N + k) = counter hit S N := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show N + (k + 1) = (N + k) + 1 by omega, counter_succ,
        hf (N + k) (by omega)]
      simpa [bit] using ih
  obtain ⟨n, hn⟩ := hu (counter hit S N + 1)
  by_cases hnN : n ≤ N
  · have hm := counter_mono hit S hnN
    omega
  · have he := hc (n - N)
    rw [Nat.add_sub_of_le (by omega : N ≤ n)] at he
    omega

/-- The actual relative source scan generated by the online test counter. -/
def scan {A : Oracle} (hh : ComputableIn₂ {oracleFunction A} hit) : ScanRuleIn A :=
  AdaptiveSource.scan (mark hit) (mark_computableIn hit hh)

def source {A : Oracle} (hh : ComputableIn₂ {oracleFunction A} hit) (X : Cantor) : Cantor :=
  (scan hit hh).output X

/-- The number of prior omissions is exactly the source-to-input coordinate shift. -/
theorem source_apply {A : Oracle} (hh : ComputableIn₂ {oracleFunction A} hit)
    (X : Cantor) (n : ℕ) :
    source hit hh X n = X (n + counter hit (source hit hh X) n) := by
  change X (AdaptiveSource.cursor (mark hit) ((scan hit hh).transcript X n)) = _
  rw [cursor_mark_eq]
  simp only [ScanRuleIn.length_transcript]
  congr 1
  change n + level hit ((scan hit hh).transcript X n) =
    n + level hit (ScanRule.inputPrefix ((scan hit hh).output X) n)
  rw [ScanRuleIn.inputPrefix_output]

end Klr.AdaptiveRouter
