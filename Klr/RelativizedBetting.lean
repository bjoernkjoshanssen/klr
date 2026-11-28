module

public import Klr.ComputableRational
public import Klr.Computability.Hyperimmune

/-!
# Oracle-relative total nonmonotonic betting

The capital and freshness conditions are exactly those of `Betting.lean`.
Only the computability requirements are relativized: query functions and
uniform rational capital approximations may use the specified oracle.
The ordinary definitions are recovered for every computable oracle.
-/

@[expose] public section

namespace Klr

open _root_.Klr.Computability

local instance instEncodableRatRelativizedBetting : Encodable ℚ :=
  (inferInstance : Primcodable ℚ).toEncodable

/-- Uniform oracle computation of real capital with a fixed dyadic error. -/
def ComputableRealCapitalIn (A : Oracle) (d : List Bool → ℝ) : Prop :=
  ∃ q : List Bool → ℕ → ℚ,
    ComputableIn₂ {oracleFunction A} q ∧
    ∀ v n, |(q v n : ℝ) - d v| ≤ (1 / 2 : ℝ) ^ n

theorem ComputableRealCapital.relative {d : List Bool → ℝ}
    (hd : ComputableRealCapital d) (A : Oracle) : ComputableRealCapitalIn A d := by
  obtain ⟨q, hq, herror⟩ := hd
  exact ⟨q, (RationalComputability.computable_rat_of_numDen hq).computableIn, herror⟩

theorem ComputableRealCapitalIn.transfer {A B : Oracle} {d : List Bool → ℝ}
    (hd : ComputableRealCapitalIn A d) (hAB : Reduces A B) :
    ComputableRealCapitalIn B d := by
  obtain ⟨q, hq, herror⟩ := hd
  exact ⟨q, RelativeComputable.transfer hq hAB, herror⟩

theorem computableRealCapitalIn_iff_of_computable {A : Oracle}
    (hA : Computable A) {d : List Bool → ℝ} :
    ComputableRealCapitalIn A d ↔ ComputableRealCapital d := by
  constructor
  · rintro ⟨q, hq, herror⟩
    refine ⟨q, ?_, herror⟩
    exact RationalComputability.primrec_rat_numDen.to_comp.comp
      ((computableIn_iff_of_computable_oracle hA).mp hq)
  · intro hd
    exact hd.relative A

@[simp] theorem computableRealCapitalIn_zero_iff {d : List Bool → ℝ} :
    ComputableRealCapitalIn zeroOracle d ↔ ComputableRealCapital d :=
  computableRealCapitalIn_iff_of_computable computable_zeroOracle

theorem computableRealCapitalIn_of_rat {A : Oracle} {d : List Bool → ℚ}
    (hd : ComputableIn {oracleFunction A} d) :
    ComputableRealCapitalIn A (fun v => (d v : ℝ)) := by
  refine ⟨fun v _ => d v, RelativeComputable.comp hd ComputableIn.fst, ?_⟩
  intro v n
  simp

/-- A total oracle-computable scan, fresh on every finite transcript. -/
structure ScanRuleIn (A : Oracle) where
  query : List Bool → ℕ
  computable_query : ComputableIn {oracleFunction A} query
  fresh : ∀ (v : List Bool) (n : ℕ), n < v.length → query (v.take n) ≠ query v

namespace ScanRuleIn

variable {A B : Oracle}

def transcript (π : ScanRuleIn A) (X : Cantor) : ℕ → List Bool
  | 0 => []
  | n + 1 =>
    let v := transcript π X n
    v ++ [X (π.query v)]

@[simp] theorem transcript_zero (π : ScanRuleIn A) (X : Cantor) :
    π.transcript X 0 = [] := rfl

@[simp] theorem transcript_succ (π : ScanRuleIn A) (X : Cantor) (n : ℕ) :
    π.transcript X (n + 1) =
      π.transcript X n ++ [X (π.query (π.transcript X n))] := rfl

@[simp] theorem length_transcript (π : ScanRuleIn A) (X : Cantor) (n : ℕ) :
    (π.transcript X n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

def transfer (π : ScanRuleIn A) (hAB : Reduces A B) : ScanRuleIn B where
  query := π.query
  computable_query := RelativeComputable.transfer π.computable_query hAB
  fresh := π.fresh

@[simp] theorem transfer_transcript (π : ScanRuleIn A) (hAB : Reduces A B)
    (X : Cantor) (n : ℕ) :
    (π.transfer hAB).transcript X n = π.transcript X n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [transcript_succ, transcript_succ, ih]
    rfl

/-- Remove a computable oracle from a scan without changing any query. -/
def toOrdinary (π : ScanRuleIn A) (hA : Computable A) : ScanRule where
  query := π.query
  computable_query := (computableIn_iff_of_computable_oracle hA).mp π.computable_query
  fresh := π.fresh

@[simp] theorem toOrdinary_transcript (π : ScanRuleIn A) (hA : Computable A)
    (X : Cantor) (n : ℕ) :
    (π.toOrdinary hA).transcript X n = π.transcript X n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ScanRule.transcript_succ, transcript_succ, ih]
    rfl

end ScanRuleIn

namespace ScanRule

/-- An ordinary scan can ignore any supplied oracle. -/
def relative (π : ScanRule) (A : Oracle) : ScanRuleIn A where
  query := π.query
  computable_query := π.computable_query.computableIn
  fresh := π.fresh

@[simp] theorem relative_transcript (π : ScanRule) (A : Oracle)
    (X : Cantor) (n : ℕ) :
    (π.relative A).transcript X n = π.transcript X n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ScanRuleIn.transcript_succ, transcript_succ, ih]
    rfl

end ScanRule

namespace ScanRuleIn

/-- The ordinary left-to-right scan, using no oracle queries. -/
def monotone (A : Oracle) : ScanRuleIn A := ScanRule.monotone.relative A

@[simp] theorem monotone_transcript (A : Oracle) (X : Cantor) (n : ℕ) :
    (monotone A).transcript X n = ScanRule.inputPrefix X n := by
  simp [monotone]

end ScanRuleIn

/-- A total oracle-computable nonmonotonic betting strategy. -/
structure BettingStrategyIn (A : Oracle) where
  scan : ScanRuleIn A
  capital : CapitalProcess
  computable_capital : ComputableRealCapitalIn A capital.value

namespace BettingStrategyIn

variable {A B : Oracle}

/-- Success uses the same unbounded-capital convention as ordinary strategies. -/
def Succeeds (s : BettingStrategyIn A) (X : Cantor) : Prop :=
  ∀ bound : ℝ, ∃ n, bound < s.capital.value (s.scan.transcript X n)

def transfer (s : BettingStrategyIn A) (hAB : Reduces A B) : BettingStrategyIn B where
  scan := s.scan.transfer hAB
  capital := s.capital
  computable_capital := s.computable_capital.transfer hAB

@[simp] theorem transfer_succeeds (s : BettingStrategyIn A) (hAB : Reduces A B)
    (X : Cantor) : (s.transfer hAB).Succeeds X ↔ s.Succeeds X := by
  simp [Succeeds, transfer]

def toOrdinary (s : BettingStrategyIn A) (hA : Computable A) : BettingStrategy where
  scan := s.scan.toOrdinary hA
  capital := s.capital
  computable_capital := (computableRealCapitalIn_iff_of_computable hA).mp s.computable_capital

@[simp] theorem toOrdinary_succeeds (s : BettingStrategyIn A) (hA : Computable A)
    (X : Cantor) : (s.toOrdinary hA).Succeeds X ↔ s.Succeeds X := by
  simp [BettingStrategy.Succeeds, Succeeds, toOrdinary]

end BettingStrategyIn

namespace BettingStrategy

def relative (s : BettingStrategy) (A : Oracle) : BettingStrategyIn A where
  scan := s.scan.relative A
  capital := s.capital
  computable_capital := s.computable_capital.relative A

@[simp] theorem relative_succeeds (s : BettingStrategy) (A : Oracle) (X : Cantor) :
    (s.relative A).Succeeds X ↔ s.Succeeds X := by
  simp [BettingStrategyIn.Succeeds, Succeeds, relative]

end BettingStrategy

/-- KL randomness relative to the actual oracle computation model. -/
def KolmogorovLovelandRandomRelative (A : Oracle) (X : Cantor) : Prop :=
  ∀ s : BettingStrategyIn A, ¬ s.Succeeds X

/-- Relative computable randomness, with ordinary left-to-right scans. -/
def ComputablyRandomRelative (A : Oracle) (X : Cantor) : Prop :=
  ∀ d : CapitalProcess, ComputableRealCapitalIn A d.value →
    ¬ (∀ bound : ℝ, ∃ n, bound < d.value (ScanRule.inputPrefix X n))

theorem KolmogorovLovelandRandomRelative.computablyRandomRelative
    {A : Oracle} {X : Cantor} (hX : KolmogorovLovelandRandomRelative A X) :
    ComputablyRandomRelative A X := by
  intro d hd hs
  apply hX ⟨ScanRuleIn.monotone A, d, hd⟩
  intro bound
  obtain ⟨n, hn⟩ := hs bound
  exact ⟨n, by simpa using hn⟩

theorem KolmogorovLovelandRandomRelative.kolmogorovLovelandRandom
    {A : Oracle} {X : Cantor} (hX : KolmogorovLovelandRandomRelative A X) :
    KolmogorovLovelandRandom X := by
  intro s hs
  exact hX (s.relative A) ((s.relative_succeeds A X).mpr hs)

theorem ComputablyRandomRelative.computablyRandom {A : Oracle} {X : Cantor}
    (hX : ComputablyRandomRelative A X) : ComputablyRandom X := by
  intro d hd
  exact hX d (hd.relative A)

theorem kolmogorovLovelandRandomRelative_iff_of_computable {A : Oracle}
    (hA : Computable A) (X : Cantor) :
    KolmogorovLovelandRandomRelative A X ↔ KolmogorovLovelandRandom X := by
  constructor
  · exact KolmogorovLovelandRandomRelative.kolmogorovLovelandRandom
  · intro hX s hs
    exact hX (s.toOrdinary hA) ((s.toOrdinary_succeeds hA X).mpr hs)

theorem computablyRandomRelative_iff_of_computable {A : Oracle}
    (hA : Computable A) (X : Cantor) :
    ComputablyRandomRelative A X ↔ ComputablyRandom X := by
  constructor
  · exact ComputablyRandomRelative.computablyRandom
  · intro hX d hd
    exact hX d ((computableRealCapitalIn_iff_of_computable hA).mp hd)

@[simp] theorem kolmogorovLovelandRandomRelative_zero_iff (X : Cantor) :
    KolmogorovLovelandRandomRelative zeroOracle X ↔ KolmogorovLovelandRandom X :=
  kolmogorovLovelandRandomRelative_iff_of_computable computable_zeroOracle X

@[simp] theorem computablyRandomRelative_zero_iff (X : Cantor) :
    ComputablyRandomRelative zeroOracle X ↔ ComputablyRandom X :=
  computablyRandomRelative_iff_of_computable computable_zeroOracle X

theorem KolmogorovLovelandRandomRelative.of_reduces {A B : Oracle} {X : Cantor}
    (hX : KolmogorovLovelandRandomRelative B X) (hAB : Reduces A B) :
    KolmogorovLovelandRandomRelative A X := by
  intro s hs
  exact hX (s.transfer hAB) ((s.transfer_succeeds hAB X).mpr hs)

theorem ComputablyRandomRelative.of_reduces {A B : Oracle} {X : Cantor}
    (hX : ComputablyRandomRelative B X) (hAB : Reduces A B) :
    ComputablyRandomRelative A X := by
  intro d hd
  exact hX d (hd.transfer hAB)

/-- An oracle is low for KL randomness when it preserves every ordinary
KL-random input under oracle-relative testing. -/
def LowForKLR (A : Oracle) : Prop :=
  ∀ X : Cantor, KolmogorovLovelandRandom X → KolmogorovLovelandRandomRelative A X

theorem lowForKLR_of_computable {A : Oracle} (hA : Computable A) : LowForKLR A := by
  intro X hX
  exact (kolmogorovLovelandRandomRelative_iff_of_computable hA X).mpr hX

theorem lowForKLR_zeroOracle : LowForKLR zeroOracle :=
  lowForKLR_of_computable computable_zeroOracle

theorem LowForKLR.of_reduces {A B : Oracle} (hB : LowForKLR B)
    (hAB : Reduces A B) : LowForKLR A := by
  intro X hX
  exact (hB X hX).of_reduces hAB

theorem LowForKLR.computablyRandomRelative {A : Oracle} (hA : LowForKLR A)
    {X : Cantor} (hX : KolmogorovLovelandRandom X) : ComputablyRandomRelative A X :=
  (hA X hX).computablyRandomRelative

end Klr
