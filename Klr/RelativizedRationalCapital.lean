module

public import Klr.EffectiveNormalization
public import Klr.RelativizedBetting
public import Klr.Computability.RelativeList

/-!
# Relative rational capital with a positive reserve

The summable additive-stake approximation from `EffectiveNormalization` works
with the same oracle as the original real capital. The resulting rational fair
capital starts at one, stays above one quarter, and dominates half the original
capital. Thus it preserves every unbounded run. Its exact rational wager is
oracle computable and has absolute value strictly below one.
-/

@[expose] public section

namespace Klr

open RationalComputability _root_.Klr.Computability

local instance instEncodableRatRelativizedRationalCapital : Encodable ℚ :=
  (inferInstance : Primcodable ℚ).toEncodable

/-- A uniformly oracle-computable rational approximation to a real capital. -/
structure CapitalApproximationIn (E : Oracle) (d : CapitalProcess) where
  value : List Bool → ℕ → ℚ
  computable_value : ComputableIn₂ {oracleFunction E} value
  error : ∀ v n, |(value v n : ℝ) - d.value v| ≤ (1 / 2 : ℝ) ^ n

noncomputable def CapitalApproximationIn.ofComputable (E : Oracle) (d : CapitalProcess)
    (hd : ComputableRealCapitalIn E d.value) : CapitalApproximationIn E d where
  value := Classical.choose hd
  computable_value := (Classical.choose_spec hd).1
  error := (Classical.choose_spec hd).2

namespace CapitalApproximationIn

open CapitalApproximation (target targetStake target_snoc)

variable {E : Oracle} {d : CapitalProcess}

/-- Approximate the additive stake of `(d + 1) / 2`, using two extra bits of
precision beyond the transcript length. -/
def stake (q : CapitalApproximationIn E d) (v : List Bool) : ℚ :=
  (q.value (v ++ [true]) (v.length + 2) - q.value (v ++ [false]) (v.length + 2)) / 4

def reserveStep (q : CapitalApproximationIn E d) (p : List Bool × ℚ) (b : Bool) :
    List Bool × ℚ :=
  (p.1 ++ [b], p.2 + answerSign b * q.stake p.1)

def reserveAccount (q : CapitalApproximationIn E d) (v : List Bool) : List Bool × ℚ :=
  v.foldl q.reserveStep ([], 1)

def reserveValue (q : CapitalApproximationIn E d) (v : List Bool) : ℚ :=
  (q.reserveAccount v).2

@[simp] theorem reserveAccount_snoc (q : CapitalApproximationIn E d) (v : List Bool) (b : Bool) :
    q.reserveAccount (v ++ [b]) = q.reserveStep (q.reserveAccount v) b := by
  simp [reserveAccount, List.foldl_append]

theorem reserveAccount_prefix (q : CapitalApproximationIn E d) (v : List Bool) :
    (q.reserveAccount v).1 = v := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v b ih => simp [reserveStep, ih]

@[simp] theorem reserveValue_nil (q : CapitalApproximationIn E d) : q.reserveValue [] = 1 := rfl

theorem reserveValue_snoc (q : CapitalApproximationIn E d) (v : List Bool) (b : Bool) :
    q.reserveValue (v ++ [b]) = q.reserveValue v + answerSign b * q.stake v := by
  simp [reserveValue, reserveStep, reserveAccount_prefix]

theorem stake_error (q : CapitalApproximationIn E d) (v : List Bool) :
    |(q.stake v : ℝ) - targetStake d v| ≤ (1 / 2 : ℝ) ^ (v.length + 3) := by
  obtain ⟨hlt, hut⟩ := abs_le.mp (q.error (v ++ [true]) (v.length + 2))
  obtain ⟨hlf, huf⟩ := abs_le.mp (q.error (v ++ [false]) (v.length + 2))
  have hp : (1 / 2 : ℝ) ^ (v.length + 3) = (1 / 2 : ℝ) ^ (v.length + 2) / 2 := by
    rw [show v.length + 3 = (v.length + 2) + 1 by omega, pow_succ]
    ring
  rw [hp, abs_le]
  unfold stake targetStake
  push_cast
  constructor <;> linarith

/-- The stronger geometric error estimate retains the unused error budget. -/
theorem reserve_error_geometric (q : CapitalApproximationIn E d) (v : List Bool) :
    |(q.reserveValue v : ℝ) - target d v| ≤
      (1 / 4 : ℝ) * (1 - (1 / 2 : ℝ) ^ v.length) := by
  induction v using List.reverseRecOn with
  | nil => simp [target, d.initial]
  | append_singleton v b ih =>
    have heq : (q.reserveValue (v ++ [b]) : ℝ) - target d (v ++ [b]) =
        ((q.reserveValue v : ℝ) - target d v) +
          (answerSign b : ℝ) * ((q.stake v : ℝ) - targetStake d v) := by
      rw [reserveValue_snoc, target_snoc]
      push_cast
      ring
    rw [heq]
    calc
      _ ≤ |(q.reserveValue v : ℝ) - target d v| +
          |(answerSign b : ℝ) * ((q.stake v : ℝ) - targetStake d v)| := abs_add_le _ _
      _ = |(q.reserveValue v : ℝ) - target d v| +
          |(q.stake v : ℝ) - targetStake d v| := by simp [abs_mul]
      _ ≤ (1 / 4 : ℝ) * (1 - (1 / 2 : ℝ) ^ v.length) +
          (1 / 2 : ℝ) ^ (v.length + 3) := add_le_add ih (q.stake_error v)
      _ = _ := by
        simp only [List.length_append, List.length_singleton, pow_add]
        ring

theorem reserve_error (q : CapitalApproximationIn E d) (v : List Bool) :
    |(q.reserveValue v : ℝ) - target d v| ≤ (1 / 4 : ℝ) := by
  have hg := q.reserve_error_geometric v
  have hp : 0 ≤ (1 / 2 : ℝ) ^ v.length := by positivity
  linarith

theorem reserve_lower (q : CapitalApproximationIn E d) (v : List Bool) :
    (1 / 4 : ℚ) ≤ q.reserveValue v := by
  have h := (abs_le.mp (q.reserve_error v)).1
  have hd := d.nonneg v
  have hr : (1 / 4 : ℝ) ≤ (q.reserveValue v : ℝ) := by
    unfold target at h
    linarith
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hr

theorem reserve_fair (q : CapitalApproximationIn E d) (v : List Bool) :
    q.reserveValue (v ++ [false]) + q.reserveValue (v ++ [true]) = 2 * q.reserveValue v := by
  simp only [reserveValue_snoc, answerSign_false, answerSign_true]
  ring

theorem computable_stake (q : CapitalApproximationIn E d) :
    ComputableIn {oracleFunction E} q.stake := by
  have hv (b : Bool) : ComputableIn {oracleFunction E} (fun v : List Bool =>
      q.value (v ++ [b]) (v.length + 2)) := by
    have hi : Primrec (fun v : List Bool => (v ++ [b], v.length + 2)) :=
      (Primrec.list_concat.comp Primrec.id (Primrec.const b)).pair
        (Primrec.nat_add.comp Primrec.list_length (Primrec.const 2))
    exact RelativeComputable.comp (f := fun p : List Bool × ℕ => q.value p.1 p.2)
      (g := fun v : List Bool => (v ++ [b], v.length + 2)) q.computable_value hi.computableIn
  have hs : ComputableIn {oracleFunction E} (fun v : List Bool =>
      q.value (v ++ [true]) (v.length + 2) - q.value (v ++ [false]) (v.length + 2)) :=
    RelativeComputable.comp₂ (f := fun a b : ℚ => a - b)
      (g := fun v : List Bool => q.value (v ++ [true]) (v.length + 2))
      (h := fun v : List Bool => q.value (v ++ [false]) (v.length + 2))
      primrec_rat_sub.computableIn₂ (hv true) (hv false)
  exact RelativeComputable.comp₂ (f := fun a b : ℚ => a / b)
    (g := fun v : List Bool =>
      q.value (v ++ [true]) (v.length + 2) - q.value (v ++ [false]) (v.length + 2))
    (h := fun _ => 4) primrec_rat_div.computableIn₂ hs (ComputableIn.const 4)

theorem computable_reserveStep (q : CapitalApproximationIn E d) :
    ComputableIn₂ {oracleFunction E} q.reserveStep := by
  have hs : ComputableIn {oracleFunction E} (fun p : (List Bool × ℚ) × Bool =>
      q.stake p.1.1) :=
    RelativeComputable.comp (f := q.stake) (g := fun p : (List Bool × ℚ) × Bool => p.1.1)
      q.computable_stake (Primrec.fst.comp Primrec.fst).computableIn
  have hm : ComputableIn {oracleFunction E} (fun p : (List Bool × ℚ) × Bool =>
      answerSign p.2 * q.stake p.1.1) :=
    RelativeComputable.comp₂ (f := fun a b : ℚ => a * b)
      (g := fun p : (List Bool × ℚ) × Bool => answerSign p.2)
      (h := fun p : (List Bool × ℚ) × Bool => q.stake p.1.1)
      primrec_rat_mul.computableIn₂ (primrec_answerSign.comp Primrec.snd).computableIn hs
  have ha : ComputableIn {oracleFunction E} (fun p : (List Bool × ℚ) × Bool =>
      p.1.2 + answerSign p.2 * q.stake p.1.1) :=
    RelativeComputable.comp₂ (f := fun a b : ℚ => a + b)
      (g := fun p : (List Bool × ℚ) × Bool => p.1.2)
      (h := fun p : (List Bool × ℚ) × Bool => answerSign p.2 * q.stake p.1.1)
      primrec_rat_add.computableIn₂ (Primrec.snd.comp Primrec.fst).computableIn hm
  exact RelativeComputable.pair
    (Primrec.list_concat.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).computableIn ha

theorem computable_reserveValue (q : CapitalApproximationIn E d) :
    ComputableIn {oracleFunction E} q.reserveValue := by
  have hf := RelativeComputable.list_foldl q.computable_reserveStep
  have hi : Primrec (fun v : List Bool => (([], (1 : ℚ)), v)) :=
    (Primrec.const (([] : List Bool), (1 : ℚ))).pair Primrec.id
  have ha : ComputableIn {oracleFunction E} q.reserveAccount :=
    RelativeComputable.comp
      (f := fun p : (List Bool × ℚ) × List Bool => p.2.foldl q.reserveStep p.1)
      (g := fun v : List Bool => (([], (1 : ℚ)), v)) hf hi.computableIn
  exact RelativeComputable.comp (f := fun p : List Bool × ℚ => p.2)
    (g := q.reserveAccount) ComputableIn.snd ha

/-- The reserve leaves a strict positive margin above half the old capital. -/
theorem reserve_dominates (q : CapitalApproximationIn E d) (v : List Bool) :
    d.value v / 2 < (q.reserveValue v : ℝ) := by
  have he := (abs_le.mp (q.reserve_error v)).1
  unfold target at he
  linarith

/-- Unboundedness is preserved along any sequence of finite transcripts. -/
theorem reserve_preserves_unbounded (q : CapitalApproximationIn E d)
    (v : ℕ → List Bool) (hv : ∀ B : ℝ, ∃ n, B < d.value (v n)) :
    ∀ B : ℝ, ∃ n, B < (q.reserveValue (v n) : ℝ) := by
  intro B
  obtain ⟨n, hn⟩ := hv (2 * B)
  exact ⟨n, by have h := q.reserve_dominates (v n); linarith⟩

end CapitalApproximationIn

/-- An oracle-computable rational fair capital with a fixed positive reserve. -/
structure ReservedRationalCapitalIn (E : Oracle) where
  value : List Bool → ℚ
  initial : value [] = 1
  fair : ∀ v, value (v ++ [false]) + value (v ++ [true]) = 2 * value v
  lower : ∀ v, (1 / 4 : ℚ) ≤ value v
  computable_value : ComputableIn {oracleFunction E} value

def CapitalApproximationIn.reserve {E : Oracle} {d : CapitalProcess}
    (q : CapitalApproximationIn E d) : ReservedRationalCapitalIn E where
  value := q.reserveValue
  initial := q.reserveValue_nil
  fair := q.reserve_fair
  lower := q.reserve_lower
  computable_value := q.computable_reserveValue

namespace ReservedRationalCapitalIn

variable {E : Oracle}

theorem positive (r : ReservedRationalCapitalIn E) (v : List Bool) : 0 < r.value v := by
  have h := r.lower v
  linarith

def capital (r : ReservedRationalCapitalIn E) : CapitalProcess where
  value v := (r.value v : ℝ)
  initial := by simp [r.initial]
  nonneg v := Rat.cast_nonneg.mpr (r.positive v).le
  fair v := by exact_mod_cast r.fair v

theorem computable_capital (r : ReservedRationalCapitalIn E) :
    ComputableRealCapitalIn E r.capital.value :=
  computableRealCapitalIn_of_rat r.computable_value

def strategy (r : ReservedRationalCapitalIn E) (π : ScanRuleIn E) : BettingStrategyIn E where
  scan := π
  capital := r.capital
  computable_capital := r.computable_capital

/-- The exact signed fraction staked on the next observed bit. -/
def wager (r : ReservedRationalCapitalIn E) (v : List Bool) : ℚ :=
  (r.value (v ++ [true]) - r.value (v ++ [false])) / (2 * r.value v)

theorem update (r : ReservedRationalCapitalIn E) (v : List Bool) (b : Bool) :
    r.value (v ++ [b]) = r.value v * (1 + answerSign b * r.wager v) := by
  have hf := r.fair v
  have hn := ne_of_gt (r.positive v)
  unfold wager
  cases b <;> simp only [answerSign_false, answerSign_true] <;>
    field_simp <;> nlinarith

theorem abs_wager_lt_one (r : ReservedRationalCapitalIn E) (v : List Bool) :
    |r.wager v| < 1 := by
  have hf := r.fair v
  have ht := r.positive (v ++ [true])
  have hfalse := r.positive (v ++ [false])
  have hp := r.positive v
  rw [wager, abs_lt]
  constructor
  · apply (lt_div_iff₀ (by positivity : 0 < 2 * r.value v)).mpr
    linarith
  · apply (div_lt_iff₀ (by positivity : 0 < 2 * r.value v)).mpr
    linarith

theorem abs_wager_le_one (r : ReservedRationalCapitalIn E) (v : List Bool) :
    |r.wager v| ≤ 1 := (r.abs_wager_lt_one v).le

theorem computable_wager (r : ReservedRationalCapitalIn E) :
    ComputableIn {oracleFunction E} r.wager := by
  have hv (b : Bool) : ComputableIn {oracleFunction E}
      (fun v : List Bool => r.value (v ++ [b])) :=
    RelativeComputable.comp (f := r.value) (g := fun v : List Bool => v ++ [b])
      r.computable_value (Primrec.list_concat.comp Primrec.id (Primrec.const b)).computableIn
  have hn : ComputableIn {oracleFunction E} (fun v : List Bool =>
      r.value (v ++ [true]) - r.value (v ++ [false])) :=
    RelativeComputable.comp₂ (f := fun a b : ℚ => a - b)
      (g := fun v : List Bool => r.value (v ++ [true]))
      (h := fun v : List Bool => r.value (v ++ [false]))
      primrec_rat_sub.computableIn₂ (hv true) (hv false)
  have hd : ComputableIn {oracleFunction E} (fun v : List Bool => 2 * r.value v) :=
    RelativeComputable.comp₂ (f := fun a b : ℚ => a * b)
      (g := fun _ : List Bool => 2) (h := r.value) primrec_rat_mul.computableIn₂
      (ComputableIn.const 2) r.computable_value
  exact RelativeComputable.comp₂ (f := fun a b : ℚ => a / b)
    (g := fun v : List Bool => r.value (v ++ [true]) - r.value (v ++ [false]))
    (h := fun v : List Bool => 2 * r.value v) primrec_rat_div.computableIn₂ hn hd

/-- Unbounded rational capital along the usual initial segments of an input. -/
def Succeeds (r : ReservedRationalCapitalIn E) (X : Cantor) : Prop :=
  ∀ B : ℝ, ∃ n, B < (r.value (ScanRule.inputPrefix X n) : ℝ)

end ReservedRationalCapitalIn

/-- Every oracle-computable real capital is dominated by a normalized positive
rational capital computable in the same oracle. -/
theorem ComputableRealCapitalIn.exists_reserved_rational {E : Oracle} {d : CapitalProcess}
    (hd : ComputableRealCapitalIn E d.value) :
    ∃ r : ReservedRationalCapitalIn E, ∀ v, d.value v / 2 < (r.value v : ℝ) := by
  let q := CapitalApproximationIn.ofComputable E d hd
  exact ⟨q.reserve, q.reserve_dominates⟩

/-- Positive rational capital with reserve suffices to test relative computable randomness. -/
theorem computablyRandomRelative_iff_no_reserved_rational (E : Oracle) (X : Cantor) :
    ComputablyRandomRelative E X ↔ ∀ r : ReservedRationalCapitalIn E, ¬r.Succeeds X := by
  constructor
  · intro h r
    exact h r.capital r.computable_capital
  · intro h d hd hs
    obtain ⟨r, hr⟩ := hd.exists_reserved_rational
    apply h r
    intro B
    obtain ⟨n, hn⟩ := hs (2 * B)
    refine ⟨n, ?_⟩
    have hh := hr (ScanRule.inputPrefix X n)
    linarith

/-- A failure of relative computable randomness has a positive rational witness
whose exact wager is computable in the same oracle. -/
theorem not_computablyRandomRelative_iff_exists_reserved_rational (E : Oracle) (X : Cantor) :
    ¬ComputablyRandomRelative E X ↔ ∃ r : ReservedRationalCapitalIn E, r.Succeeds X := by
  rw [computablyRandomRelative_iff_no_reserved_rational]
  simp only [not_forall, not_not]

end Klr
