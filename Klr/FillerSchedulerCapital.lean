module

public import Klr.FillerSchedulerComputable
public import Klr.PartialBettingCapital

/-!
# Fair capital for the total filler scheduler

Waiting source queries have zero wager. A ready filler query uses the bounded
rational approximation supplied by the scheduler, clipped to the legal interval.
The product of the resulting factors is a nonnegative fair capital on every
finite transcript, with genuine relative computability. Correctness of the
approximation on a particular input is a separate statement.
-/

@[expose] public section

namespace Klr.FillerScheduler

open RationalComputability _root_.Klr.Computability
open PartialBetting (factor factor_nonneg factor_false_add_true primrec_factor)

local instance instEncodableRatFillerSchedulerCapital : Encodable ℚ :=
  (inferInstance : Primcodable ℚ).toEncodable

/-- Legalize a finite approximation on every possible transcript. -/
def clamp (w : ℚ) : ℚ := max (-1) (min 1 w)

theorem neg_one_le_clamp (w : ℚ) : -1 ≤ clamp w := le_max_left _ _

theorem clamp_le_one (w : ℚ) : clamp w ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

theorem clamp_eq_of_abs_le {w : ℚ} (hw : |w| ≤ 1) : clamp w = w := by
  obtain ⟨hl, hu⟩ := abs_le.mp hw
  simp [clamp, min_eq_right hu, max_eq_right hl]

theorem primrec_clamp : Primrec clamp :=
  primrec_rat_max.comp (Primrec.const (-1))
    (primrec_rat_min.comp (Primrec.const 1) Primrec.id)

/-- Extract and legalize a ready wager, using zero when there is no plan. -/
def wagerSelector (p : Option (ℕ × ℚ)) : ℚ :=
  (p.map (fun a => clamp a.2)).getD 0

theorem primrec_wagerSelector : Primrec wagerSelector := by
  have hm : Primrec (fun p : Option (ℕ × ℚ) => p.map (fun a => clamp a.2)) :=
    Primrec.option_map₁
      (primrec_clamp.comp (Primrec.snd : Primrec (fun a : ℕ × ℚ => a.2)))
  exact Primrec.option_getD.comp hm (Primrec.const 0)

variable (hit : ℕ → List Bool → Bool)
  (approx : List Bool → List Bool → ℕ → Option ℚ)

/-- Waiting uses a zero wager; a ready filler uses its legalized wager. -/
def wager (s : State) : ℚ :=
  wagerSelector (plan hit approx s)

theorem wager_of_none {s : State} (hp : plan hit approx s = none) :
    wager hit approx s = 0 := by simp [wager, wagerSelector, hp]

theorem wager_of_plan {s : State} {p : ℕ} {w : ℚ}
    (hp : plan hit approx s = some (p, w)) : wager hit approx s = clamp w := by
  simp [wager, wagerSelector, hp]

theorem wager_of_plan_of_abs_le {s : State} {p : ℕ} {w : ℚ}
    (hp : plan hit approx s = some (p, w)) (hw : |w| ≤ 1) :
    wager hit approx s = w := by
  rw [wager_of_plan hit approx hp, clamp_eq_of_abs_le hw]

theorem wager_bounds (s : State) :
    -1 ≤ wager hit approx s ∧ wager hit approx s ≤ 1 := by
  unfold wager
  cases plan hit approx s with
  | none => norm_num [wagerSelector]
  | some p => exact ⟨neg_one_le_clamp p.2, clamp_le_one p.2⟩

def accountStep (p : State × ℚ) (b : Bool) : State × ℚ :=
  (advance hit approx p.1 b, p.2 * factor (wager hit approx p.1) b)

def account (v : List Bool) : State × ℚ :=
  v.foldl (accountStep hit approx) (initial, 1)

def rationalCapital (v : List Bool) : ℚ := (account hit approx v).2

@[simp] theorem account_snoc (v : List Bool) (b : Bool) :
    account hit approx (v ++ [b]) = accountStep hit approx (account hit approx v) b := by
  simp [account, List.foldl_append]

theorem account_state (v : List Bool) : (account hit approx v).1 = state hit approx v := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v b ih =>
    rw [account_snoc]
    change advance hit approx (account hit approx v).1 b = _
    rw [ih]
    simp [state, List.foldl_append]

@[simp] theorem rationalCapital_nil : rationalCapital hit approx [] = 1 := rfl

theorem rationalCapital_snoc (v : List Bool) (b : Bool) :
    rationalCapital hit approx (v ++ [b]) =
      rationalCapital hit approx v * factor (wager hit approx (state hit approx v)) b := by
  simp [rationalCapital, accountStep, account_state]

theorem rationalCapital_nonneg (v : List Bool) : 0 ≤ rationalCapital hit approx v := by
  induction v using List.reverseRecOn with
  | nil => norm_num
  | append_singleton v b ih =>
    rw [rationalCapital_snoc]
    exact mul_nonneg ih (factor_nonneg (wager_bounds hit approx _) b)

theorem rationalCapital_fair (v : List Bool) :
    rationalCapital hit approx (v ++ [false]) + rationalCapital hit approx (v ++ [true]) =
      2 * rationalCapital hit approx v := by
  rw [rationalCapital_snoc, rationalCapital_snoc, ← mul_add, factor_false_add_true]
  ring

/-- A fair real capital process obtained by casting the exact rational products. -/
def capital : CapitalProcess where
  value v := (rationalCapital hit approx v : ℝ)
  initial := by simp
  nonneg v := Rat.cast_nonneg.mpr (rationalCapital_nonneg hit approx v)
  fair v := by exact_mod_cast rationalCapital_fair hit approx v

variable {A : Oracle}
  (hh : ComputableIn₂ {oracleFunction A} hit)
  (ha : ComputableIn {oracleFunction A}
    (fun p : (List Bool × List Bool) × ℕ => approx p.1.1 p.1.2 p.2))

include hh ha

theorem wager_computableIn : ComputableIn {oracleFunction A} (wager hit approx) := by
  unfold wager
  have hp : ComputableIn {oracleFunction A} (plan hit approx) :=
    plan_computableIn hit approx hh ha
  have hs : ComputableIn {oracleFunction A} wagerSelector :=
    primrec_wagerSelector.computableIn
  exact RelativeComputable.comp
    (α := State) (β := Option (ℕ × ℚ)) (γ := ℚ) (O := {oracleFunction A})
    (f := wagerSelector)
    (g := plan hit approx) hs hp

theorem accountStep_computableIn :
    ComputableIn₂ {oracleFunction A} (accountStep hit approx) := by
  have hu : ComputableIn {oracleFunction A} (fun p : (State × ℚ) × Bool =>
      advance hit approx p.1.1 p.2) :=
    RelativeComputable.comp₂ (f := advance hit approx)
      (g := fun p : (State × ℚ) × Bool => p.1.1)
      (h := fun p : (State × ℚ) × Bool => p.2)
      (advance_computableIn hit approx hh ha)
      (Primrec.fst.comp Primrec.fst).computableIn ComputableIn.snd
  have hw : ComputableIn {oracleFunction A} (fun p : (State × ℚ) × Bool =>
      wager hit approx p.1.1) :=
    RelativeComputable.comp (f := wager hit approx)
      (g := fun p : (State × ℚ) × Bool => p.1.1) (wager_computableIn hit approx hh ha)
      (Primrec.fst.comp Primrec.fst).computableIn
  have hf : ComputableIn {oracleFunction A} (fun p : (State × ℚ) × Bool =>
      factor (wager hit approx p.1.1) p.2) :=
    RelativeComputable.comp₂ (f := factor)
      (g := fun p : (State × ℚ) × Bool => wager hit approx p.1.1)
      (h := fun p : (State × ℚ) × Bool => p.2)
      primrec_factor.computableIn₂ hw ComputableIn.snd
  have hc : ComputableIn {oracleFunction A} (fun p : (State × ℚ) × Bool =>
      p.1.2 * factor (wager hit approx p.1.1) p.2) :=
    RelativeComputable.comp₂ (f := fun a b : ℚ => a * b)
      (g := fun p : (State × ℚ) × Bool => p.1.2)
      (h := fun p : (State × ℚ) × Bool => factor (wager hit approx p.1.1) p.2)
      primrec_rat_mul.computableIn₂ (Primrec.snd.comp Primrec.fst).computableIn hf
  exact RelativeComputable.pair hu hc

theorem account_computableIn : ComputableIn {oracleFunction A} (account hit approx) :=
  RelativeComputable.comp
    (f := fun p : (State × ℚ) × List Bool => p.2.foldl (accountStep hit approx) p.1)
    (g := fun v : List Bool => ((initial, (1 : ℚ)), v))
    (RelativeComputable.list_foldl (accountStep_computableIn hit approx hh ha))
    ((Primrec.const (initial, (1 : ℚ))).pair Primrec.id).computableIn

theorem rationalCapital_computableIn :
    ComputableIn {oracleFunction A} (rationalCapital hit approx) :=
  RelativeComputable.comp (f := fun p : State × ℚ => p.2) (g := account hit approx)
    ComputableIn.snd (account_computableIn hit approx hh ha)

/-- The scheduler and its product capital form a genuine total relative strategy. -/
def strategy : BettingStrategyIn A where
  scan := scan hit approx hh ha
  capital := capital hit approx
  computable_capital := computableRealCapitalIn_of_rat
    (rationalCapital_computableIn hit approx hh ha)

/-- Exact rational capital along the scheduler's actual physical queries. -/
def runCapital (X : Cantor) (n : ℕ) : ℚ :=
  rationalCapital hit approx ((scan hit approx hh ha).transcript X n)

@[simp] theorem runCapital_zero (X : Cantor) : runCapital hit approx hh ha X 0 = 1 := rfl

theorem runCapital_succ (X : Cantor) (n : ℕ) :
    runCapital hit approx hh ha X (n + 1) = runCapital hit approx hh ha X n *
      factor (wager hit approx (run hit approx hh ha X n))
        (X (query hit approx (run hit approx hh ha X n))) := by
  simp only [runCapital, ScanRuleIn.transcript_succ, rationalCapital_snoc]
  rfl

end Klr.FillerScheduler
