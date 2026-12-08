module

public import Klr.RelativizedEffectiveOpen
public import Klr.Computability.RelativeBounded

/-!
# Monotone Boolean approximations to relatively enumerable oracles

A bounded recognizer gives a monotone approximation by retaining every earlier
positive answer. Agreement with the actual oracle on a fixed finite prefix is
permanent. If the base oracle is available, the actual oracle can recognize
such agreement and search for a stage at which it holds.
-/

@[expose] public section

namespace Klr.Computability.CEStages

open Encodable OracleSimulation

variable (r : ℕ → ℕ → Bool)

/-- Retain all positive recognizer answers before the current stage. -/
def stage (n s : ℕ) : Bool := (List.range s).any (r n)

theorem stage_eq_true_iff (n s : ℕ) :
    stage r n s = true ↔ ∃ t < s, r n t = true := by
  simp [stage, List.any_eq_true]

theorem stage_computableIn {A : Oracle} (hr : ComputableIn₂ {oracleFunction A} r) :
    ComputableIn₂ {oracleFunction A} (stage r) :=
  RelativeComputable.any_lt hr

theorem stage_mono {n s t : ℕ} (hst : s ≤ t) (hs : stage r n s = true) :
    stage r n t = true := by
  obtain ⟨u, hu, hr⟩ := (stage_eq_true_iff r n s).mp hs
  exact (stage_eq_true_iff r n t).mpr ⟨u, hu.trans_le hst, hr⟩

variable {C : Oracle}
variable (hspec : ∀ n, C n = true ↔ ∃ s, r n s = true)

include hspec in
theorem stage_sound {n s : ℕ} (hs : stage r n s = true) : C n = true := by
  obtain ⟨t, _, ht⟩ := (stage_eq_true_iff r n s).mp hs
  exact (hspec n).mpr ⟨t, ht⟩

include hspec in
theorem stage_eq_of_le {n s t : ℕ} (hst : s ≤ t) (hs : stage r n s = C n) :
    stage r n t = C n := by
  cases hC : C n with
  | false =>
    apply Bool.eq_false_iff.mpr
    intro ht
    have := stage_sound r hspec ht
    simp [hC] at this
  | true =>
    exact stage_mono r hst (hs.trans hC)

include hspec in
theorem stage_eventually_eq (n : ℕ) :
    ∃ N, ∀ s ≥ N, stage r n s = C n := by
  cases hC : C n with
  | false =>
    refine ⟨0, fun s _ => ?_⟩
    apply Bool.eq_false_iff.mpr
    intro hs
    have := stage_sound r hspec hs
    simp [hC] at this
  | true =>
    obtain ⟨t, ht⟩ := (hspec n).mp hC
    refine ⟨t + 1, fun s hs => ?_⟩
    exact (stage_eq_true_iff r n s).mpr ⟨t, by omega, ht⟩

/-- A finite numerical table of the approximated Boolean oracle. -/
def table (s m : ℕ) : List ℕ := oraclePrefix (fun n => bit (stage r n s)) m

theorem table_computableIn {A : Oracle} (hr : ComputableIn₂ {oracleFunction A} r) :
    ComputableIn₂ {oracleFunction A} (table r) := by
  have hs : ComputableIn₂ {oracleFunction A} (fun s n => stage r n s) :=
    RelativeComputable.comp (f := fun p : ℕ × ℕ => stage r p.1 p.2)
      (g := fun p : ℕ × ℕ => (p.2, p.1)) (stage_computableIn r hr)
      (Primrec.snd.pair Primrec.fst).computableIn
  have hb : ComputableIn₂ {oracleFunction A} (fun s n => bit (stage r n s)) :=
    RelativeComputable.comp (f := bit)
      (g := fun p : ℕ × ℕ => stage r p.2 p.1) bit_primrec.computableIn hs
  exact RelativeComputable.tabulate (f := fun s n => bit (stage r n s)) hb

/-- The true finite table is computable from the oracle itself. -/
def trueTable (C : Oracle) (m : ℕ) : List ℕ := oraclePrefix (fun n => bit (C n)) m

theorem trueTable_computableIn {A C : Oracle}
    (hC : ComputableIn {oracleFunction A} C) :
    ComputableIn {oracleFunction A} (trueTable C) := by
  have hb : ComputableIn₂ {oracleFunction A} (fun (_ : Unit) n => bit (C n)) :=
    RelativeComputable.comp (f := bit) bit_primrec.computableIn
      (RelativeComputable.comp (f := C) (g := fun p : Unit × ℕ => p.2)
        hC ComputableIn.snd)
  exact RelativeComputable.comp (f := fun p : Unit × ℕ =>
      (List.range p.2).map (fun n => bit (C n)))
    (g := fun n : ℕ => ((), n)) (RelativeComputable.tabulate hb)
    ((Primrec.const ()).pair Primrec.id).computableIn

/-- A finite check that the approximation already agrees with the real oracle. -/
def agrees (C : Oracle) (s m : ℕ) : Bool :=
  (List.range m).all fun n => decide (stage r n s = C n)

theorem agrees_iff (C : Oracle) (s m : ℕ) :
    agrees r C s m = true ↔ ∀ n < m, stage r n s = C n := by
  simp [agrees, List.all_eq_true]

theorem agrees_computableIn {A C : Oracle}
    (hr : ComputableIn₂ {oracleFunction A} r) (hC : ComputableIn {oracleFunction A} C) :
    ComputableIn₂ {oracleFunction A} (agrees r C) := by
  have hs : ComputableIn₂ {oracleFunction A} (fun s n => stage r n s) :=
    RelativeComputable.comp (f := fun p : ℕ × ℕ => stage r p.1 p.2)
      (g := fun p : ℕ × ℕ => (p.2, p.1)) (stage_computableIn r hr)
      (Primrec.snd.pair Primrec.fst).computableIn
  have hc : ComputableIn {oracleFunction A} (fun p : ℕ × ℕ => C p.2) :=
    RelativeComputable.comp hC ComputableIn.snd
  exact RelativeComputable.all_lt (RelativeComputable.comp₂
    (f := fun b c : Bool => decide (b = c)) Primrec.eq.decide.computableIn₂ hs hc)

include hspec in
theorem agrees_mono {s t m : ℕ} (hst : s ≤ t) (hs : agrees r C s m = true) :
    agrees r C t m = true :=
  (agrees_iff r C t m).mpr fun n hn =>
    stage_eq_of_le r hspec hst ((agrees_iff r C s m).mp hs n hn)

include hspec in
theorem exists_agrees (m : ℕ) : ∃ s, agrees r C s m = true := by
  obtain ⟨s, hs⟩ := Approximates.finite_bounds
    (fun n s => stage r n s = C n) m (fun n _ => stage_eventually_eq r hspec n)
  exact ⟨s, (agrees_iff r C s m).mpr (hs s le_rfl)⟩

theorem table_eq_of_agrees {s m j : ℕ} (hm : j ≤ m) (hs : agrees r C s m = true) :
    table r s j = trueTable C j := by
  apply List.map_congr_left
  intro n hn
  exact congrArg bit ((agrees_iff r C s m).mp hs n ((List.mem_range.mp hn).trans_le hm))

end Klr.Computability.CEStages
