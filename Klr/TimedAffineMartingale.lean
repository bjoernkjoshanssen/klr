module

public import Klr.TimedAffineAccounts
public import Klr.UniformNormalization
public import Klr.RelativizedBetting

/-!
# An oracle-computable gambler for timed affine descriptions

The rank groups form small rational martingales. The finite reserve from the
splitting argument combines them into one total rational capital process.
Only finitely many values of the time-bound function are queried for any
finite input prefix.
-/

@[expose] public section

namespace Klr.TimedAffineMartingale

open RationalComputability SparseSearch _root_.Klr.Computability
open TimedAffineAccounts Splitting

local instance : Encodable ℚ := (inferInstance : Primcodable ℚ).toEncodable

theorem computable_rankValue : Computable
    (fun a : (ℕ × ℕ) × (ℕ × List Bool) => rankValue a.1.1 a.1.2 a.2.1 a.2.2) := by
  let α := (ℕ × ℕ) × (ℕ × List Bool)
  have hk : Computable (fun a : α => a.2.1) := Computable.fst.comp Computable.snd
  have hi : Computable (fun a : α × List Bool => (a.1.1, (a.2, a.1.2.2))) :=
    (Computable.fst.comp Computable.fst).pair
      (Computable.snd.pair (Computable.snd.comp (Computable.snd.comp Computable.fst)))
  exact PoolAdvice.computable_list_sum (computable_programs.comp hk)
    (TimedAffineCapital.computable_account.comp hi).to₂

private theorem fourGroups_computableIn {O : Set (ℕ →. ℕ)}
    (f : (ℕ × ℕ) × (ℕ × List Bool) → ℚ) (hcomp : ComputableIn O f)
    {g : ℕ → ℕ} (hg : ComputableIn O g) :
    ComputableIn O (fun p : ℕ × List Bool =>
      ((List.range 4).map fun j => f ((4 * p.1 + j, g (4 * p.1 + j)), (p.1, p.2))).sum / 32) := by
  let α := ℕ × List Bool
  have hk : Primrec (fun p : α × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have hv : Primrec (fun p : α × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  have hr : Primrec (fun p : α × ℕ => 4 * p.1.1 + p.2) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) hk) Primrec.snd
  have ht : ComputableIn O (fun p : α × ℕ => g (4 * p.1.1 + p.2)) :=
    RelativeComputable.comp hg hr.computableIn
  have hi : ComputableIn O (fun p : α × ℕ =>
      ((4 * p.1.1 + p.2, g (4 * p.1.1 + p.2)), (p.1.1, p.1.2))) :=
    RelativeComputable.pair
      (RelativeComputable.pair hr.computableIn ht) (hk.pair hv).computableIn
  have hf : ComputableIn₂ O
      (fun p : α => fun j => f ((4 * p.1 + j, g (4 * p.1 + j)), (p.1, p.2))) :=
    RelativeComputable.comp (f := f) hcomp hi
  have hs : ComputableIn O (fun p : α =>
      ((List.range 4).map fun j => f ((4 * p.1 + j, g (4 * p.1 + j)), (p.1, p.2))).sum) :=
    EffectiveClosedCodes.computableIn_list_sum
      (l := fun _ : α => List.range 4)
      (f := fun p : α => fun j => f ((4 * p.1 + j, g (4 * p.1 + j)), (p.1, p.2)))
      (ComputableIn.const (List.range 4)) hf
  have hd := RelativeComputable.comp₂ (f := fun a b : ℚ => a / b)
    primrec_rat_div.computableIn₂ hs (ComputableIn.const 32)
  exact hd

theorem value_computableIn {A : Oracle} {g : ℕ → ℕ}
    (hg : ComputableIn {oracleFunction A} g) :
    ComputableIn₂ {oracleFunction A} (TimedAffineAccounts.value g) :=
  fourGroups_computableIn _ computable_rankValue.computableIn hg

theorem computable_pow_two : Computable (fun n : ℕ => (2 : ℚ) ^ n) := by
  apply (primrec_rat_natCast.to_comp.comp
    (Computable.list_length.comp computable_words)).of_eq
  intro n
  simp only [PoolAdvice.length_words, Nat.cast_pow, Nat.cast_ofNat]

theorem sumCapital_computableIn {O : Set (ℕ →. ℕ)} (d : SmallMartingales)
    (hd : ComputableIn₂ O d.value) : ComputableIn₂ O d.sumCapital := by
  let α := ℕ × List Bool
  have hv : ComputableIn O (fun p : α × ℕ => d.value p.2 p.1.2) :=
    RelativeComputable.comp₂ hd
      ComputableIn.snd (Primrec.snd.comp Primrec.fst).computableIn
  have hp : ComputableIn O (fun p : α × ℕ => (2 : ℚ) ^ p.2) :=
    RelativeComputable.comp computable_pow_two.computableIn ComputableIn.snd
  have ht : ComputableIn O (fun p : α × ℕ => (2 : ℚ) ^ p.2 * d.value p.2 p.1.2) :=
    RelativeComputable.comp₂ (f := fun a b : ℚ => a * b)
      primrec_rat_mul.computableIn₂ hp hv
  have hl : Primrec (fun p : α => List.range p.1) := Primrec.list_range.comp Primrec.fst
  have hs : ComputableIn O (fun p : α =>
      ((List.range p.1).map fun j => (2 : ℚ) ^ j * d.value j p.2).sum) :=
    EffectiveClosedCodes.computableIn_list_sum
      (l := fun p : α => List.range p.1)
      (f := fun p : α => fun j => (2 : ℚ) ^ j * d.value j p.2)
      hl.computableIn ht
  apply RelativeComputable.of_eq hs
  intro p
  unfold SmallMartingales.sumCapital
  rw [← List.sum_toFinset _ (List.nodup_range (n := p.1))]
  simp only [List.toFinset_range]

private theorem finiteStake_computableIn {O : Set (ℕ →. ℕ)}
    (f : ℕ → List Bool → ℚ) (hf : ComputableIn₂ O f)
    (cut : List Bool → ℕ) (hcut : ComputableIn O cut) :
    ComputableIn O (fun v : List Bool =>
      (f (cut v) (v ++ [true]) - f (cut v) (v ++ [false])) / 2) := by
  have hv (b : Bool) : ComputableIn O
      (fun v : List Bool => f (cut v) (v ++ [b])) := by
    have hb : ComputableIn O (fun v : List Bool => v ++ [b]) :=
      (Primrec.list_concat.comp Primrec.id (Primrec.const b)).computableIn
    exact RelativeComputable.comp₂ (f := f) (g := cut)
      (h := fun v : List Bool => v ++ [b]) hf hcut hb
  have hn : ComputableIn O (fun v : List Bool =>
      f (cut v) (v ++ [true]) - f (cut v) (v ++ [false])) :=
    RelativeComputable.comp₂ (f := fun a b : ℚ => a - b)
      primrec_rat_sub.computableIn₂ (hv true) (hv false)
  have hresult := RelativeComputable.comp₂ (f := fun a b : ℚ => a / b)
    primrec_rat_div.computableIn₂
    hn (ComputableIn.const 2)
  exact hresult

theorem stake_computableIn {O : Set (ℕ →. ℕ)} (d : SmallMartingales)
    (hd : ComputableIn₂ O d.value) : ComputableIn O d.stake := by
  have hk : Primrec (fun v : List Bool => SmallMartingales.cutoff v.length) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.list_length) (Primrec.const 6)
  exact finiteStake_computableIn d.sumCapital (sumCapital_computableIn d hd)
    _ hk.computableIn

theorem reserveValue_computableIn {O : Set (ℕ →. ℕ)} (d : SmallMartingales)
    (hd : ComputableIn₂ O d.value) : ComputableIn O d.reserveValue := by
  let α := ℕ × ((List Bool × ℚ) × Bool)
  have hv : Primrec (fun p : α => p.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hq : Primrec (fun p : α => p.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hb : Primrec (fun p : α => p.2.2) := Primrec.snd.comp Primrec.snd
  have hstake := RelativeComputable.comp (stake_computableIn d hd) hv.computableIn
  have hsign : ComputableIn O (fun p : α => answerSign p.2.2) :=
    (primrec_answerSign.comp hb).computableIn
  have hnext := RelativeComputable.comp₂ (f := fun a b : ℚ => a + b)
    primrec_rat_add.computableIn₂ hq.computableIn
    (RelativeComputable.comp₂ (f := fun a b : ℚ => a * b)
      primrec_rat_mul.computableIn₂ hsign hstake)
  have hpref : ComputableIn O (fun p : α => p.2.1.1 ++ [p.2.2]) :=
    (Primrec.list_concat.comp hv hb).computableIn
  have hs : ComputableIn O (fun p : α => d.reserveStep p.2.1 p.2.2) :=
    RelativeComputable.of_eq (RelativeComputable.pair hpref hnext) fun _ => rfl
  have hf := UniformNormalization.foldl_computableIn
    (f := fun _ s b => d.reserveStep s b) hs ([], (1 : ℚ))
  have hi : Primrec (fun v : List Bool => (0, v)) := (Primrec.const 0).pair Primrec.id
  have hh := RelativeComputable.comp hf hi.computableIn
  have hout : ComputableIn O
      (fun v : List Bool => (v.foldl d.reserveStep ([], (1 : ℚ))).2) :=
    RelativeComputable.comp (f := fun p : List Bool × ℚ => p.2) ComputableIn.snd hh
  exact hout

def capital (g : ℕ → ℕ) : CapitalProcess where
  value v := ((family g).reserveValue v : ℝ)
  initial := by simp [SmallMartingales.reserveValue_nil]
  nonneg v := by exact_mod_cast ((family g).reserve_positive v).le
  fair v := by
    have h : (family g).reserveValue (v ++ [false]) +
        (family g).reserveValue (v ++ [true]) = 2 * (family g).reserveValue v := by
      rw [SmallMartingales.reserveValue_snoc, SmallMartingales.reserveValue_snoc]
      simp only [answerSign_false, answerSign_true]
      ring
    exact_mod_cast h

theorem capital_computableIn {A : Oracle} {g : ℕ → ℕ}
    (hg : ComputableIn {oracleFunction A} g) :
    ComputableRealCapitalIn A (capital g).value :=
  computableRealCapitalIn_of_rat (reserveValue_computableIn (family g) (value_computableIn hg))

/-- The description budget grows with the requested level. The additional
quarter-rank length bound places each program in a finite rank-group account. -/
def Descriptions (g : ℕ → ℕ) (X : Cantor) : Prop :=
  ∀ n : ℕ, ∃ (p : List Bool) (c : AffineCode.Data),
    FiniteStageCandidate.boundedRun p (g (AffineCode.rank c)) = some c ∧
    AffineCode.valid c = true ∧
    2 * p.length + n + 1 ≤ AffineCode.rank c ∧
    4 * p.length ≤ AffineCode.rank c ∧ X ∈ AffineCode.event c

theorem succeeds_of_descriptions {g : ℕ → ℕ} {X : Cantor}
    (hX : Descriptions g X) :
    ∀ bound : ℝ, ∃ n, bound < (capital g).value (ScanRule.inputPrefix X n) := by
  intro bound
  obtain ⟨N, hN⟩ := exists_nat_gt (32 * bound)
  obtain ⟨p, c, hrun, hc, hbudget, hp, hmem⟩ := hX (4 * N)
  let k := AffineCode.rank c / 4
  let n := max (AffineCode.width c) k
  have hNk : N ≤ k := by dsimp [k]; omega
  have hn : AffineCode.width c ≤ n := Nat.le_max_left _ _
  have hkn : k < SmallMartingales.cutoff (ScanRule.inputPrefix X n).length := by
    simp only [ScanRule.length_inputPrefix, SmallMartingales.cutoff]
    have := Nat.le_max_right (AffineCode.width c) k
    dsimp [n]
    omega
  have ha := value_ge_of_description g hrun hc hp hmem hn
  have hq := (family g).term_le_reserveValue (ScanRule.inputPrefix X n) k hkn
  have hmul := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ k)
  have hr : (2 : ℝ) ^ k * (1 / 32 : ℝ) ≤
      (capital g).value (ScanRule.inputPrefix X n) := by
    change (2 : ℝ) ^ k * (1 / 32 : ℝ) ≤
      ((family g).reserveValue (ScanRule.inputPrefix X n) : ℝ)
    have hfinal : (2 : ℚ) ^ k * (1 / 32 : ℚ) ≤
        (family g).reserveValue (ScanRule.inputPrefix X n) := hmul.trans hq
    have hcast := (Rat.cast_le (K := ℝ)).mpr hfinal
    simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hcast
  have hpow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast k.lt_two_pow_self
  have hNkR : (N : ℝ) ≤ k := by exact_mod_cast hNk
  exact ⟨n, by linarith⟩

theorem not_computablyRandomRelative_of_descriptions {A : Oracle} {g : ℕ → ℕ}
    (hg : ComputableIn {oracleFunction A} g) {X : Cantor}
    (hX : Descriptions g X) : ¬ ComputablyRandomRelative A X := by
  intro hrandom
  exact hrandom (capital g) (capital_computableIn hg) (succeeds_of_descriptions hX)

theorem not_kolmogorovLovelandRandomRelative_of_descriptions {A : Oracle}
    {g : ℕ → ℕ} (hg : ComputableIn {oracleFunction A} g) {X : Cantor}
    (hX : Descriptions g X) : ¬ KolmogorovLovelandRandomRelative A X := by
  intro hrandom
  exact not_computablyRandomRelative_of_descriptions hg hX hrandom.computablyRandomRelative

end Klr.TimedAffineMartingale
