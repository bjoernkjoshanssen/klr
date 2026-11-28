module

public import Klr.FiniteStageCandidate
public import Klr.EffectiveBlockProduct
public import Klr.SplittingClopen

/-!
# Finite capital accounts for time-bounded affine descriptions

An affine event is clopen, so its conditional probability after a finite
prefix is an exactly computable rational martingale. Bounded execution of the
ordinary description interpreter selects such accounts with no halting test.
-/

@[expose] public section

namespace Klr.TimedAffineCapital

open MeasureTheory SparseSearch RationalComputability

/-- Conditional fair-coin probability of an affine event after a prefix. -/
def value (c : AffineCode.Data) (v : List Bool) : ℚ :=
  (2 : ℚ) ^ v.length * PoolAdvice.average (max (AffineCode.width c) v.length)
    (fun w => if AffineCode.accepts c w && EffectiveBlockProduct.prefixTest v w
      then 1 else 0)

theorem value_eq_measure (c : AffineCode.Data) (v : List Bool) :
    (value c v : ℝ) =
      (2 : ℝ) ^ v.length * fairCoin.real (AffineCode.event c ∩ cylinder v) := by
  rw [value, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
    PoolAdvice.average_eq_integral,
    ← integral_indicator_one ((AffineCode.measurableSet_event c).inter
      (measurableSet_cylinder v))]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with X
  have ha := StageFiniteProbability.accepts_code_inputPrefix c
    (max (AffineCode.width c) v.length) (Nat.le_max_left _ _) X
  have hp := EffectiveBlockProduct.prefixTest_inputPrefix v X
    (max (AffineCode.width c) v.length) (Nat.le_max_right _ _)
  have he : (AffineCode.accepts c
      (ScanRule.inputPrefix X (max (AffineCode.width c) v.length)) &&
      EffectiveBlockProduct.prefixTest v
        (ScanRule.inputPrefix X (max (AffineCode.width c) v.length))) = true ↔
      X ∈ AffineCode.event c ∩ cylinder v := by
    simp only [Bool.and_eq_true, ha, hp, Set.mem_inter_iff]
  by_cases hx : X ∈ AffineCode.event c ∩ cylinder v
  · simp [he.mpr hx, Set.indicator_of_mem hx]
  · simp [mt he.mp hx, Set.indicator_of_notMem hx]

theorem value_nonneg (c : AffineCode.Data) (v : List Bool) : 0 ≤ value c v := by
  apply (Rat.cast_nonneg (K := ℝ)).mp
  rw [value_eq_measure]
  positivity

theorem value_fair (c : AffineCode.Data) (v : List Bool) :
    value c (v ++ [false]) + value c (v ++ [true]) = 2 * value c v := by
  apply (Rat.cast_injective (α := ℝ))
  push_cast
  rw [value_eq_measure, value_eq_measure, value_eq_measure]
  have hd : Disjoint (AffineCode.event c ∩ cylinder (v ++ [false]))
      (AffineCode.event c ∩ cylinder (v ++ [true])) :=
    (Splitting.cylinder_children_disjoint v).mono
      Set.inter_subset_right Set.inter_subset_right
  have hm := measureReal_union (μ := fairCoin) hd
    ((AffineCode.measurableSet_event c).inter (measurableSet_cylinder (v ++ [true])))
  rw [← Set.inter_union_distrib_left, Splitting.cylinder_children_union] at hm
  simp only [List.length_append, List.length_singleton, pow_succ]
  rw [hm]
  ring

theorem value_initial {c : AffineCode.Data} (hc : AffineCode.valid c = true) :
    value c [] = (1 / 2 : ℚ) ^ AffineCode.rank c := by
  apply (Rat.cast_injective (α := ℝ))
  rw [value_eq_measure]
  simp only [List.length_nil, pow_zero, cylinder_nil, Set.inter_univ, one_mul,
    measureReal_def, AffineCode.fairCoin_event c hc, ENNReal.toReal_pow,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  simp only [Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]

theorem value_eq_one {c : AffineCode.Data} {X : Cantor}
    (hX : X ∈ AffineCode.event c) {n : ℕ} (hn : AffineCode.width c ≤ n) :
    value c (ScanRule.inputPrefix X n) = 1 := by
  have hs : cylinder (ScanRule.inputPrefix X n) ⊆ AffineCode.event c :=
    AffineCode.cylinder_subset_event
      ((StageFiniteProbability.accepts_code_inputPrefix c n hn X).mpr hX)
  apply (Rat.cast_injective (α := ℝ))
  rw [value_eq_measure, Set.inter_eq_right.mpr hs]
  simp only [measureReal_def, fairCoin_cylinder, ENNReal.toReal_pow,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, Rat.cast_one]
  rw [← mul_pow]
  norm_num

theorem computable_value : Computable₂ value := by
  let α := AffineCode.Data × List Bool
  have hc : Computable (fun p : α × List Bool => p.1.1) :=
    Computable.fst.comp Computable.fst
  have hv : Computable (fun p : α × List Bool => p.1.2) :=
    Computable.snd.comp Computable.fst
  have hb := Primrec.and.to_comp.comp
    (AffineCode.computable_accepts.comp hc Computable.snd)
    (EffectiveBlockProduct.computable_prefixTest.comp hv Computable.snd)
  have hi : Computable (fun p : α × List Bool =>
      if AffineCode.accepts p.1.1 p.2 &&
          EffectiveBlockProduct.prefixTest p.1.2 p.2 then (1 : ℚ) else 0) :=
    (Computable.cond hb (Computable.const (1 : ℚ)) (Computable.const 0)).of_eq
      fun _ => by simp only [Bool.cond_eq_ite]
  have hn : Computable (fun p : α => max (AffineCode.width p.1) p.2.length) :=
    Primrec.nat_max.to_comp.comp
      (AffineCode.computable_width.comp Computable.fst)
      (Computable.list_length.comp Computable.snd)
  have hav := PoolAdvice.computable_average hn hi.to₂
  have hpow : Computable (fun p : α => (2 : ℚ) ^ p.2.length) := by
    apply (primrec_rat_natCast.to_comp.comp
      (Computable.list_length.comp (computable_words.comp
        (Computable.list_length.comp Computable.snd)))).of_eq
    intro p
    simp only [PoolAdvice.length_words, Nat.cast_pow, Nat.cast_ofNat]
  exact (primrec_rat_mul.to_comp.comp hpow hav).to₂

/-- A bounded run contributes an account only if its output has the requested rank. -/
def account (r t : ℕ) (p v : List Bool) : ℚ :=
  match FiniteStageCandidate.boundedRun p t with
  | none => 0
  | some c => if AffineCode.valid c && decide (AffineCode.rank c = r)
      then value c v else 0

theorem account_nonneg (r t : ℕ) (p v : List Bool) : 0 ≤ account r t p v := by
  cases h : FiniteStageCandidate.boundedRun p t with
  | none => simp [account, h]
  | some c =>
    by_cases hc : (AffineCode.valid c && decide (AffineCode.rank c = r)) = true
    · simpa [account, h, hc] using value_nonneg c v
    · simp [account, h, hc]

theorem account_fair (r t : ℕ) (p v : List Bool) :
    account r t p (v ++ [false]) + account r t p (v ++ [true]) =
      2 * account r t p v := by
  cases h : FiniteStageCandidate.boundedRun p t with
  | none => simp [account, h]
  | some c =>
    by_cases hc : (AffineCode.valid c && decide (AffineCode.rank c = r)) = true
    · simpa [account, h, hc] using value_fair c v
    · simp [account, h, hc]

theorem account_initial_le (r t : ℕ) (p : List Bool) :
    account r t p [] ≤ (1 / 2 : ℚ) ^ r := by
  cases h : FiniteStageCandidate.boundedRun p t with
  | none => simp only [account, h]; positivity
  | some c =>
    by_cases hc : (AffineCode.valid c && decide (AffineCode.rank c = r)) = true
    · have hh := hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
      obtain ⟨hv, hr⟩ := hh
      simp [account, h, hv, value_initial hv, hr]
    · simp only [account, h, hc]; positivity

theorem account_eq_one {r t : ℕ} {p : List Bool} {c : AffineCode.Data}
    (hrun : FiniteStageCandidate.boundedRun p t = some c)
    (hc : AffineCode.valid c = true) (hr : AffineCode.rank c = r)
    {X : Cantor} (hX : X ∈ AffineCode.event c) {n : ℕ} (hn : AffineCode.width c ≤ n) :
    account r t p (ScanRule.inputPrefix X n) = 1 := by
  simp only [account, hrun, hc, hr, decide_true, Bool.and_self, ite_true]
  exact value_eq_one hX hn

theorem computable_account : Computable
    (fun a : (ℕ × ℕ) × (List Bool × List Bool) => account a.1.1 a.1.2 a.2.1 a.2.2) := by
  let α := (ℕ × ℕ) × (List Bool × List Bool)
  have hp : Computable (fun a : α => a.2.1) := Computable.fst.comp Computable.snd
  have ht : Computable (fun a : α => a.1.2) := Computable.snd.comp Computable.fst
  have hr : Computable (fun a : α × AffineCode.Data => a.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hv : Computable (fun a : α × AffineCode.Data => a.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have he := Primrec.eq.decide.to_comp.comp
    (AffineCode.computable_rank.comp Computable.snd) hr
  have hb := Primrec.and.to_comp.comp
    (AffineCode.computable_valid.comp Computable.snd) he
  have hval := computable_value.comp Computable.snd hv
  have hc := Computable.cond hb hval (Computable.const (0 : ℚ))
  exact (Computable.option_casesOn
    (FiniteStageCandidate.computable_boundedRun.comp hp ht)
    (Computable.const (0 : ℚ)) hc.to₂).of_eq fun a => by
      cases h : FiniteStageCandidate.boundedRun a.2.1 a.1.2 <;>
        simp [account, h, Bool.cond_eq_ite]

end Klr.TimedAffineCapital
