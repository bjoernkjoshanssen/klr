module

public import Klr.RelativizedEffectiveScan
public import Klr.RelativizedMaximalInequality
public import Klr.RelativizedMartinLof

/-!
# Relative Martin-Löf randomness implies relative Kolmogorov–Loveland randomness

A fixed-precision rational approximation to capital suffices to construct the
test: enumerate transcripts where the approximation exceeds `2^m + 1`. The
error is at most one, so the maximal inequality gives the level bound; capital
above `2^m + 2` ensures membership. Uniform higher precision is not needed in
this particular argument.
-/

@[expose] public section

namespace Klr

open MeasureTheory RationalComputability
open _root_.Klr.Computability

variable {A : Oracle}

local instance instEncodableRatRelativizedMLImpliesKL : Encodable ℚ :=
  (inferInstance : Primcodable ℚ).toEncodable
open scoped ENNReal

private theorem computable_two_pow_rat : Computable (fun n : ℕ => (2 : ℚ) ^ n) := by
  have hproj : Computable (fun p : ℕ × (ℕ × ℚ) => p.2.2) :=
    Computable.snd.comp Computable.snd
  have hs₀ := primrec_rat_mul.to_comp.comp hproj (Computable.const 2)
  have hs : Computable₂ (fun (_ : ℕ) (p : ℕ × ℚ) => p.2 * 2) :=
    hs₀.to₂.of_eq (fun _ => rfl)
  apply (Computable.nat_rec Computable.id (Computable.const 1) hs).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simpa only [id_eq, Nat.rec_add_one, pow_succ] using congrArg (· * 2) ih

/-- Every total computable-real betting strategy has one genuine Martin-Löf test covering
all inputs on which it succeeds. -/
theorem BettingStrategyIn.exists_test_covers_success (s : BettingStrategyIn A) :
    ∃ T : MartinLofTestRelative A, ∀ X, s.Succeeds X → T.Fails X := by
  obtain ⟨q, hq, herror⟩ := s.computable_capital
  let R : ℕ × List Bool → Prop := fun p => (2 : ℚ) ^ p.1 + 1 < q p.2 0
  have hq₀ : ComputableIn {oracleFunction A} (fun p : ℕ × List Bool => q p.2 0) :=
    RelativeComputable.comp (f := fun p : List Bool × ℕ => q p.1 p.2)
      (g := fun p : ℕ × List Bool => (p.2, 0)) hq
      (Primrec.snd.pair (Primrec.const 0)).computableIn
  have hp₀ : ComputableIn {oracleFunction A} (fun p : ℕ × List Bool => (2 : ℚ) ^ p.1) :=
    RelativeComputable.comp (f := fun n : ℕ => (2 : ℚ) ^ n)
      (g := fun p : ℕ × List Bool => p.1)
      computable_two_pow_rat.computableIn ComputableIn.fst
  have ht₀ : ComputableIn {oracleFunction A}
      (fun p : ℕ × List Bool => (2 : ℚ) ^ p.1 + 1) :=
    RelativeComputable.comp₂ (f := fun a b : ℚ => a + b)
      (g := fun p : ℕ × List Bool => (2 : ℚ) ^ p.1) (h := fun _ => 1)
      primrec_rat_add.computableIn₂ hp₀ (ComputableIn.const 1)
  have hlt : PrimrecRel (fun a b : ℚ => a < b) :=
    (primrec_rat_le.comp Primrec.snd Primrec.fst).not.of_eq (fun _ => not_le)
  have hbool : ComputableIn {oracleFunction A}
      (fun p : ℕ × List Bool => decide ((2 : ℚ) ^ p.1 + 1 < q p.2 0)) :=
    RelativeComputable.comp₂ (f := fun a b : ℚ => decide (a < b))
      (g := fun p : ℕ × List Bool => (2 : ℚ) ^ p.1 + 1)
      (h := fun p : ℕ × List Bool => q p.2 0) hlt.decide.computableIn₂ ht₀ hq₀
  have hR : REPredRelative A R := by
    apply REPredRelative.of_eq (REPredRelative.of_computableIn hbool)
    intro p
    simp [R]
  let U := RelativeEffectiveScan.openEvent s.scan R
  have hU : IsUniformlyEffectivelyOpenRelative A U :=
    RelativeEffectiveScan.openEvent_uniform s.scan hR
  have hbound : ∀ m, fairCoin (U m) ≤ (1 / 2 : ℝ≥0∞) ^ m := by
    intro m
    apply (measure_mono (show U m ⊆ s.capital.exceedsIn s.scan ((2 : ℝ) ^ m) from ?_)).trans
      (s.capital.measure_exceedsIn_pow_le s.scan m)
    rintro X ⟨v, hv, hX⟩
    have he := herror v 0
    simp only [pow_zero] at he
    have hqv : (2 : ℝ) ^ m + 1 < (q v 0 : ℝ) := by
      have hcast := (Rat.cast_lt (K := ℝ)).mpr (show (2 : ℚ) ^ m + 1 < q v 0 from hv)
      simpa only [Rat.cast_add, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using hcast
    have hd : (2 : ℝ) ^ m < s.capital.value v := by
      have he' := (abs_le.mp he).2
      linarith
    exact ⟨v.length, by simpa only [hX] using hd⟩
  obtain ⟨T, hT⟩ := MartinLofTestRelative.exists_of_uniform hU hbound
  refine ⟨T, fun X hsuccess m => ?_⟩
  change X ∈ programOpenRelative A T.code m
  rw [hT m]
  obtain ⟨n, hn⟩ := hsuccess ((2 : ℝ) ^ m + 2)
  let v := s.scan.transcript X n
  have he := herror v 0
  simp only [pow_zero] at he
  have hqv : (2 : ℝ) ^ m + 1 < (q v 0 : ℝ) := by
    have he' := (abs_le.mp he).1
    change (2 : ℝ) ^ m + 2 < s.capital.value v at hn
    linarith
  refine ⟨v, ?_, ?_⟩
  · change (2 : ℚ) ^ m + 1 < q v 0
    apply (Rat.cast_lt (K := ℝ)).mp
    simpa only [Rat.cast_add, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using hqv
  · simp [v]

/-- The standard containment, for the repository's actual effective-test and strategy types. -/
theorem MartinLofRandomRelative.kolmogorovLovelandRandomRelative {X : Cantor}
    (hX : MartinLofRandomRelative A X) : KolmogorovLovelandRandomRelative A X := by
  intro s hs
  obtain ⟨T, hT⟩ := s.exists_test_covers_success
  exact hX T (hT X hs)

/-- In particular, relative Martin-Löf randomness implies relative computable randomness. -/
theorem MartinLofRandomRelative.computablyRandomRelative {X : Cantor}
    (hX : MartinLofRandomRelative A X) : ComputablyRandomRelative A X :=
  hX.kolmogorovLovelandRandomRelative.computablyRandomRelative

end Klr
