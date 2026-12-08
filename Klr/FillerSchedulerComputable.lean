module

public import Klr.FillerScheduler
public import Klr.Computability.RelativeList

/-!
# Oracle computation of the total filler scheduler

Finite source-coordinate tables and bounded wager approximations are enough
to compute every physical query. Waiting always reads the next source bit.
-/

@[expose] public section

namespace Klr.FillerScheduler

open _root_.Klr.Computability

local instance : Encodable ℚ := (inferInstance : Primcodable ℚ).toEncodable

variable {A : Oracle} (hit : ℕ → List Bool → Bool)
  (approx : List Bool → List Bool → ℕ → Option ℚ)
  (hh : ComputableIn₂ {oracleFunction A} hit)
  (ha : ComputableIn {oracleFunction A}
    (fun p : (List Bool × List Bool) × ℕ => approx p.1.1 p.1.2 p.2))

private theorem primrec_pairOptions : Primrec
    (fun p : Option ℕ × Option ℚ => do
      let n ← p.1
      let w ← p.2
      pure (n, w)) := by
  have hs : Primrec (fun p : (Option ℕ × Option ℚ) × ℕ =>
      p.1.2.map (fun w => (p.2, w))) :=
    Primrec.option_map (Primrec.snd.comp Primrec.fst)
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂
  apply (Primrec.option_casesOn Primrec.fst (Primrec.const none) hs.to₂).of_eq
  rintro ⟨o, q⟩
  cases o <;> cases q <;> rfl

include hh ha

theorem plan_computableIn : ComputableIn {oracleFunction A} (plan hit approx) := by
  have hc : ComputableIn {oracleFunction A} (fun s : State =>
      AdaptiveFillerCoordinates.coords hit s.1) :=
    RelativeComputable.comp (f := AdaptiveFillerCoordinates.coords hit)
      (g := fun s : State => s.1)
      (AdaptiveFillerCoordinates.coords_computableIn hit hh) ComputableIn.fst
  have hp : ComputableIn {oracleFunction A} (fun s : State =>
      (AdaptiveFillerCoordinates.coords hit s.1)[s.2.length]?) :=
    RelativeComputable.comp₂ (f := fun (l : List ℕ) (n : ℕ) => l[n]?)
      (g := fun s : State => AdaptiveFillerCoordinates.coords hit s.1)
      (h := fun s : State => s.2.length) Primrec.list_getElem?.computableIn₂ hc
      (Primrec.list_length.comp Primrec.snd).computableIn
  have hw : ComputableIn {oracleFunction A} (fun s : State => approx s.1 s.2 s.1.length) :=
    RelativeComputable.comp
      (f := fun p : (List Bool × List Bool) × ℕ => approx p.1.1 p.1.2 p.2)
      (g := fun s : State => (s, s.1.length)) ha
      (Primrec.id.pair (Primrec.list_length.comp Primrec.fst)).computableIn
  exact RelativeComputable.comp
    (f := fun p : Option ℕ × Option ℚ => do
      let n ← p.1
      let w ← p.2
      pure (n, w))
    (g := fun s : State =>
      ((AdaptiveFillerCoordinates.coords hit s.1)[s.2.length]?, approx s.1 s.2 s.1.length))
    primrec_pairOptions.computableIn (RelativeComputable.pair hp hw)

theorem query_computableIn : ComputableIn {oracleFunction A} (query hit approx) := by
  have hs : Primrec (fun p : Option (ℕ × ℚ) × ℕ => (p.1.map Prod.fst).getD p.2) :=
    Primrec.option_getD.comp
      ((Primrec.option_map₁ (Primrec.fst : Primrec (fun p : ℕ × ℚ => p.1))).comp Primrec.fst)
      Primrec.snd
  have hc : ComputableIn {oracleFunction A} (fun s : State =>
      AdaptiveSource.cursor (AdaptiveRouter.mark hit) s.1) :=
    RelativeComputable.comp (f := AdaptiveSource.cursor (AdaptiveRouter.mark hit))
      (g := fun s : State => s.1)
      (AdaptiveSource.cursor_computableIn (AdaptiveRouter.mark_computableIn hit hh))
      ComputableIn.fst
  apply RelativeComputable.of_eq (RelativeComputable.comp
    (f := fun p : Option (ℕ × ℚ) × ℕ => (p.1.map Prod.fst).getD p.2)
    (g := fun s : State => (plan hit approx s, AdaptiveSource.cursor (AdaptiveRouter.mark hit) s.1))
    hs.computableIn (RelativeComputable.pair (plan_computableIn hit approx hh ha) hc))
  intro s
  unfold query
  cases plan hit approx s <;> rfl

theorem advance_computableIn : ComputableIn₂ {oracleFunction A} (advance hit approx) := by
  have hl : Primrec (fun p : State × Bool => (p.1.1 ++ [p.2], p.1.2)) :=
    (Primrec.list_concat.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).pair
      (Primrec.snd.comp Primrec.fst)
  have hr : Primrec (fun p : State × Bool => (p.1.1, p.1.2 ++ [p.2])) :=
    (Primrec.fst.comp Primrec.fst).pair
      (Primrec.list_concat.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hs : Primrec (fun p : Bool × (State × Bool) =>
      if p.1 then (p.2.1.1, p.2.1.2 ++ [p.2.2]) else (p.2.1.1 ++ [p.2.2], p.2.1.2)) := by
    apply (Primrec.cond Primrec.fst (hr.comp Primrec.snd) (hl.comp Primrec.snd)).of_eq
    intro p
    cases p.1 <;> rfl
  have hb : ComputableIn {oracleFunction A} (fun p : State × Bool =>
      (plan hit approx p.1).isSome) :=
    RelativeComputable.comp (f := Option.isSome)
      (g := fun p : State × Bool => plan hit approx p.1) Primrec.option_isSome.computableIn
      (RelativeComputable.comp (f := plan hit approx) (g := fun p : State × Bool => p.1)
        (plan_computableIn hit approx hh ha) ComputableIn.fst)
  apply RelativeComputable.of_eq (RelativeComputable.comp
    (f := fun p : Bool × (State × Bool) =>
      if p.1 then (p.2.1.1, p.2.1.2 ++ [p.2.2]) else (p.2.1.1 ++ [p.2.2], p.2.1.2))
    (g := fun p : State × Bool => ((plan hit approx p.1).isSome, p))
    hs.computableIn (RelativeComputable.pair hb ComputableIn.id))
  rintro ⟨s, b⟩
  unfold advance
  cases plan hit approx s <;> rfl

theorem state_computableIn : ComputableIn {oracleFunction A} (state hit approx) :=
  RelativeComputable.comp
    (f := fun p : State × List Bool => p.2.foldl (advance hit approx) p.1)
    (g := fun v : List Bool => (initial, v))
    (RelativeComputable.list_foldl (advance_computableIn hit approx hh ha))
    ((Primrec.const initial).pair Primrec.id).computableIn

/-- The source/filler scheduler is a legal total relative scan on every transcript. -/
def scan : ScanRuleIn A where
  query v := query hit approx (state hit approx v)
  computable_query := RelativeComputable.comp
    (f := query hit approx) (g := state hit approx)
    (query_computableIn hit approx hh ha) (state_computableIn hit approx hh ha)
  fresh := fresh hit approx

/-- State after a finite number of actual physical observations. -/
def run (X : Cantor) (n : ℕ) : State :=
  state hit approx ((scan hit approx hh ha).transcript X n)

@[simp] theorem run_zero (X : Cantor) : run hit approx hh ha X 0 = initial := rfl

theorem run_succ (X : Cantor) (n : ℕ) :
    run hit approx hh ha X (n + 1) =
      advance hit approx (run hit approx hh ha X n)
        (X (query hit approx (run hit approx hh ha X n))) := by
  simp only [run, ScanRuleIn.transcript_succ, state_snoc]
  rfl

end Klr.FillerScheduler
