module

public import Klr.RelativizedScanMeasure
public import Klr.MaximalInequality
public import Mathlib.MeasureTheory.Measure.Continuity

/-!
# The maximal inequality for oracle-computable adaptive fair capital

Finite hitting events are expanded down the transcript tree. Fairness preserves
the capital-weighted cylinder mass at each split. This gives the probability
bound for ever exceeding `2^m`, without introducing a separate filtration.
-/

@[expose] public section

namespace Klr.CapitalProcess

open MeasureTheory
open _root_.Klr.Computability

variable {A : Oracle}
open scoped ENNReal

/-- Inputs on which the capital ever strictly exceeds a threshold. -/
def exceedsIn (d : CapitalProcess) (π : ScanRuleIn A) (a : ℝ) : Set Cantor :=
  {X | ∃ n, a < d.value (π.transcript X n)}

/-- The finite transcript subtree obtained by stopping as soon as capital exceeds `a`. -/
noncomputable def finiteHitIn (d : CapitalProcess) (π : ScanRuleIn A) (a : ℝ) :
    List Bool → ℕ → Set Cantor
  | v, 0 => if a < d.value v then {X | π.transcript X v.length = v} else ∅
  | v, n + 1 => if a < d.value v then {X | π.transcript X v.length = v}
      else d.finiteHitIn π a (v ++ [false]) n ∪ d.finiteHitIn π a (v ++ [true]) n

/-- The weighted maximal inequality on every finite transcript subtree. -/
theorem finiteHitIn_bound (d : CapitalProcess) (π : ScanRuleIn A) (a : ℝ)
    (v : List Bool) (n : ℕ) :
    ENNReal.ofReal a * fairCoin (d.finiteHitIn π a v n) ≤
      ENNReal.ofReal (d.value v) * (1 / 2 : ℝ≥0∞) ^ v.length := by
  induction n generalizing v with
  | zero =>
    by_cases h : a < d.value v
    · simp only [finiteHitIn, ite_eq_left h, π.fairCoin_transcript]
      gcongr
    · simp [finiteHitIn, h]
  | succ n ih =>
    by_cases h : a < d.value v
    · simp only [finiteHitIn, ite_eq_left h, π.fairCoin_transcript]
      gcongr
    · rw [finiteHitIn, ite_eq_right h]
      calc
        _ ≤ ENNReal.ofReal a * (fairCoin (d.finiteHitIn π a (v ++ [false]) n) +
            fairCoin (d.finiteHitIn π a (v ++ [true]) n)) :=
          by
            gcongr
            exact measure_union_le _ _
        _ = _ := mul_add _ _ _
        _ ≤ _ := add_le_add (ih (v ++ [false])) (ih (v ++ [true]))
        _ = _ := d.weighted_children v

theorem finiteHitIn_subset_exceedsIn (d : CapitalProcess) (π : ScanRuleIn A) (a : ℝ)
    (v : List Bool) (n : ℕ) : d.finiteHitIn π a v n ⊆ d.exceedsIn π a := by
  induction n generalizing v with
  | zero =>
    by_cases h : a < d.value v
    · intro X hX
      have hv : π.transcript X v.length = v := by simpa [finiteHitIn, h] using hX
      exact ⟨v.length, by simpa [hv] using h⟩
    · simp [finiteHitIn, h]
  | succ n ih =>
    by_cases h : a < d.value v
    · intro X hX
      have hv : π.transcript X v.length = v := by simpa [finiteHitIn, h] using hX
      exact ⟨v.length, by simpa [hv] using h⟩
    · simpa only [finiteHitIn, ite_eq_right h] using Set.union_subset (ih _) (ih _)

theorem mem_finiteHitIn_of_prefix (d : CapitalProcess) (π : ScanRuleIn A) (a : ℝ)
    (X : Cantor) (v : List Bool) (n : ℕ) (hv : π.transcript X v.length = v)
    (h : ∃ k ≤ n, a < d.value (π.transcript X (v.length + k))) :
    X ∈ d.finiteHitIn π a v n := by
  induction n generalizing v with
  | zero =>
    obtain ⟨k, hk, h⟩ := h
    have : k = 0 := by omega
    subst k
    have ha : a < d.value v := by simpa [hv] using h
    simpa [finiteHitIn, ha] using hv
  | succ n ih =>
    by_cases ha : a < d.value v
    · simpa [finiteHitIn, ha] using hv
    · obtain ⟨k, hk, h⟩ := h
      have hk0 : k ≠ 0 := by
        intro heq
        subst k
        exact ha (by simpa [hv] using h)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      let b := X (π.query v)
      have hvb : π.transcript X (v ++ [b]).length = v ++ [b] := by
        simp [ScanRuleIn.transcript_succ, hv, b]
      have hb : X ∈ d.finiteHitIn π a (v ++ [b]) n := by
        apply ih (v ++ [b]) hvb
        refine ⟨j, by omega, ?_⟩
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using h
      rw [finiteHitIn, ite_eq_right ha]
      cases hbval : b
      · exact Or.inl (by simpa [hbval] using hb)
      · exact Or.inr (by simpa [hbval] using hb)

theorem finiteHitIn_mono (d : CapitalProcess) (π : ScanRuleIn A) (a : ℝ) (v : List Bool) :
    Monotone (d.finiteHitIn π a v) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing v with
  | zero =>
    by_cases h : a < d.value v <;> simp [finiteHitIn, h]
  | succ n ih =>
    by_cases h : a < d.value v
    · simp [finiteHitIn, h]
    · simp only [finiteHitIn, ite_eq_right h]
      exact Set.union_subset_union (ih _) (ih _)

theorem exceedsIn_eq_iUnion_finiteHitIn (d : CapitalProcess) (π : ScanRuleIn A) (a : ℝ) :
    d.exceedsIn π a = ⋃ n, d.finiteHitIn π a [] n := by
  ext X
  constructor
  · rintro ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n, d.mem_finiteHitIn_of_prefix π a X [] n (by simp)
      ⟨n, le_rfl, by simpa using hn⟩⟩
  · intro h
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
    exact d.finiteHitIn_subset_exceedsIn π a [] n hn

/-- Every adaptive fair strategy exceeds `2^m` on a set of measure at most `2^-m`. -/
theorem measure_exceedsIn_pow_le (d : CapitalProcess) (π : ScanRuleIn A) (m : ℕ) :
    fairCoin (d.exceedsIn π ((2 : ℝ) ^ m)) ≤ (1 / 2 : ℝ≥0∞) ^ m := by
  rw [d.exceedsIn_eq_iUnion_finiteHitIn, (d.finiteHitIn_mono π ((2 : ℝ) ^ m) []).measure_iUnion]
  apply iSup_le
  intro n
  have h := d.finiteHitIn_bound π ((2 : ℝ) ^ m) [] n
  simp only [d.initial, ENNReal.ofReal_one, List.length_nil, pow_zero, mul_one,
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] at h
  have hc : (1 / 2 : ℝ≥0∞) ^ m * (2 : ℝ≥0∞) ^ m = 1 := by
    rw [← mul_pow, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
  calc
    _ = (1 / 2 : ℝ≥0∞) ^ m *
        ((2 : ℝ≥0∞) ^ m * fairCoin (d.finiteHitIn π ((2 : ℝ) ^ m) [] n)) := by
      rw [← mul_assoc, hc, one_mul]
    _ ≤ (1 / 2 : ℝ≥0∞) ^ m * 1 := by gcongr
    _ = _ := mul_one _

end Klr.CapitalProcess
