module

public import Klr.RelativizedMartinLof
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Finite-prefix invariance of relative Martin-Löf randomness

Deleting finitely many initial bits preserves fair-coin measure. Prepending one
fixed bit increases the measure of a preimage by at most a factor of two; shifting
test levels absorbs that factor. Effective cylinder enumerations are transformed
using genuine oracle computations. Iteration gives invariance under arbitrary
finite prefixes and under equality of tails with possibly different offsets.
-/

@[expose] public section

namespace Klr

open MeasureTheory
open _root_.Klr.Computability
open scoped ENNReal

namespace CantorPrefix

/-- Prepend one bit to an infinite binary sequence. -/
def cons (b : Bool) (X : Cantor) : Cantor
  | 0 => b
  | n + 1 => X n

@[simp] theorem cons_zero (b : Bool) (X : Cantor) : cons b X 0 = b := rfl

@[simp] theorem cons_succ (b : Bool) (X : Cantor) (n : ℕ) :
    cons b X (n + 1) = X n := rfl

/-- Delete a fixed finite initial segment. -/
def drop (n : ℕ) (X : Cantor) : Cantor := fun k => X (n + k)

@[simp] theorem drop_zero (X : Cantor) : drop 0 X = X := by
  funext k
  simp [drop]

@[simp] theorem drop_one_cons (b : Bool) (X : Cantor) : drop 1 (cons b X) = X := by
  funext k
  simp [drop, Nat.add_comm]

@[simp] theorem cons_head_drop (X : Cantor) : cons (X 0) (drop 1 X) = X := by
  funext k
  cases k <;> simp [drop, Nat.add_comm]

theorem drop_succ (n : ℕ) (X : Cantor) : drop (n + 1) X = drop n (drop 1 X) := by
  funext k
  simp [drop, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Concatenate a finite binary string with an infinite binary sequence. -/
def prepend : List Bool → Cantor → Cantor
  | [], X => X
  | b :: s, X => cons b (prepend s X)

@[simp] theorem prepend_nil (X : Cantor) : prepend [] X = X := rfl

@[simp] theorem prepend_cons (b : Bool) (s : List Bool) (X : Cantor) :
    prepend (b :: s) X = cons b (prepend s X) := rfl

theorem measurable_drop (n : ℕ) : Measurable (drop n) := by
  unfold drop
  fun_prop

theorem measurable_cons (b : Bool) : Measurable (cons b) := by
  apply measurable_pi_iff.mpr
  intro n
  cases n <;> simp only [cons] <;> fun_prop

theorem fairCoin_map_drop (n : ℕ) : fairCoin.map (drop n) = fairCoin := by
  have hi : Function.Injective (fun k : ℕ => n + k) := fun _ _ h => Nat.add_left_cancel h
  change (Measure.infinitePi (fun _ : ℕ => fairBit)).map
    (fun X k => X (n + k)) = Measure.infinitePi (fun _ : ℕ => fairBit)
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => fairBit) hi

theorem fairCoin_drop_preimage (n : ℕ) {U : Set Cantor} (hU : MeasurableSet U) :
    fairCoin (drop n ⁻¹' U) = fairCoin U := by
  rw [← Measure.map_apply (measurable_drop n) hU, fairCoin_map_drop]

/-- Change the first bit and leave the remaining coordinates untouched. -/
def flipHead (X : Cantor) : Cantor := fun n => if n = 0 then !(X n) else X n

theorem measurable_flipHead : Measurable flipHead := by
  apply measurable_pi_iff.mpr
  intro n
  by_cases hn : n = 0
  · simp only [flipHead, ite_eq_left hn]
    exact (measurable_of_finite Bool.not).comp (measurable_pi_apply n)
  · simpa only [flipHead, ite_eq_right hn] using measurable_pi_apply n

private theorem fairBit_map_not : fairBit.map Bool.not = fairBit := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  change (ProbabilityTheory.bernoulliMeasure true false p).map Bool.not =
    ProbabilityTheory.bernoulliMeasure true false p
  rw [ProbabilityTheory.map_bernoulliMeasure]
  simp only [Bool.not_true, Bool.not_false, ProbabilityTheory.bernoulliMeasure_def]
  have hp : unitInterval.toNNReal (unitInterval.symm p) = unitInterval.toNNReal p := by
    apply Subtype.ext
    norm_num [p, unitInterval.toNNReal, unitInterval.symm]
  rw [hp]
  exact add_comm _ _

theorem fairCoin_map_flipHead : fairCoin.map flipHead = fairCoin := by
  change (Measure.infinitePi (fun _ : ℕ => fairBit)).map
    (fun X n => (fun b : Bool => if n = 0 then !b else b) (X n)) = _
  rw [Measure.infinitePi_map_pi (f := fun (n : ℕ) (b : Bool) => if n = 0 then !b else b)
    (fun _ : ℕ => fairBit) (fun _ => measurable_of_finite _)]
  have hm : (fun n : ℕ => fairBit.map (fun b : Bool => if n = 0 then !b else b)) =
      (fun _ : ℕ => fairBit) := by
    funext n
    by_cases hn : n = 0
    · simpa [hn] using fairBit_map_not
    · simp [hn]
  rw [hm]
  rfl

theorem fairCoin_flipHead_preimage {U : Set Cantor} (hU : MeasurableSet U) :
    fairCoin (flipHead ⁻¹' U) = fairCoin U := by
  rw [← Measure.map_apply measurable_flipHead hU, fairCoin_map_flipHead]

/-- Conditioning the first bit has density at most two. The proof compares
an event with the union of that event and its first-bit reflection. -/
theorem fairCoin_cons_preimage_le (b : Bool) {U : Set Cantor} (hU : MeasurableSet U) :
    fairCoin (cons b ⁻¹' U) ≤ 2 * fairCoin U := by
  have hsub : drop 1 ⁻¹' (cons b ⁻¹' U) ⊆ U ∪ flipHead ⁻¹' U := by
    intro X hX
    change cons b (drop 1 X) ∈ U at hX
    by_cases hb : X 0 = b
    · left
      simpa only [← hb, cons_head_drop] using hX
    · right
      have he : cons b (drop 1 X) = flipHead X := by
        funext n
        cases n with
        | zero =>
          simp only [cons_zero, flipHead, ite_true]
          cases h0 : X 0 <;> cases b <;> simp_all
        | succ n => simp [cons, drop, flipHead, Nat.add_comm]
      change flipHead X ∈ U
      rwa [← he]
  calc
    fairCoin (cons b ⁻¹' U) = fairCoin (drop 1 ⁻¹' (cons b ⁻¹' U)) :=
      (fairCoin_drop_preimage 1 ((measurable_cons b) hU)).symm
    _ ≤ fairCoin (U ∪ flipHead ⁻¹' U) := measure_mono hsub
    _ ≤ fairCoin U + fairCoin (flipHead ⁻¹' U) := measure_union_le _ _
    _ = fairCoin U + fairCoin U := by rw [fairCoin_flipHead_preimage hU]
    _ = 2 * fairCoin U := (two_mul _).symm

theorem mem_cylinder_cons (b : Bool) (s : List Bool) (X : Cantor) :
    X ∈ cylinder (b :: s) ↔ X 0 = b ∧ drop 1 X ∈ cylinder s := by
  constructor
  · intro h
    constructor
    · simpa using h 0 (by simp)
    · intro i hi
      have hh := h (i + 1) (by simpa using hi)
      simpa [drop, Nat.add_comm] using hh
  · rintro ⟨hb, hs⟩ i hi
    cases i with
    | zero => simpa using hb
    | succ i =>
      have hh := hs i (by simpa using hi)
      simpa [drop, Nat.add_comm] using hh

@[simp] theorem cons_mem_cylinder_cons (a b : Bool) (s : List Bool) (X : Cantor) :
    cons a X ∈ cylinder (b :: s) ↔ a = b ∧ X ∈ cylinder s := by
  rw [mem_cylinder_cons]
  simp

end CantorPrefix

namespace IsUniformlyEffectivelyOpenRelative

variable {A : Oracle} {U : ℕ → Set Cantor}

/-- A computable change of the level index preserves uniform relative enumeration. -/
theorem reindex (hU : IsUniformlyEffectivelyOpenRelative A U) {f : ℕ → ℕ}
    (hf : ComputableIn {oracleFunction A} f) :
    IsUniformlyEffectivelyOpenRelative A (fun n => U (f n)) := by
  obtain ⟨W, hW, h⟩ := hU
  have hi : ComputableIn {oracleFunction A} (fun p : ℕ × List Bool => (f p.1, p.2)) :=
    RelativeComputable.pair
      (RelativeComputable.comp (f := f) (g := fun p : ℕ × List Bool => p.1)
        hf ComputableIn.fst) ComputableIn.snd
  exact ⟨fun p => W (f p.1, p.2), hW.comp hi, fun n => h (f n)⟩

/-- Deleting one initial bit pulls relative effective open families back effectively. -/
theorem preimage_drop_one (hU : IsUniformlyEffectivelyOpenRelative A U) :
    IsUniformlyEffectivelyOpenRelative A (fun n => CantorPrefix.drop 1 ⁻¹' U n) := by
  obtain ⟨W, hW, h⟩ := hU
  refine ⟨fun p => W (p.1, p.2.tail),
    hW.comp (Primrec.fst.pair (Primrec.list_tail.comp Primrec.snd)).computableIn, fun n => ?_⟩
  dsimp only
  rw [h n]
  ext X
  constructor
  · rintro ⟨s, hs, hX⟩
    refine ⟨X 0 :: s, hs, ?_⟩
    exact (CantorPrefix.mem_cylinder_cons _ _ _).mpr ⟨rfl, hX⟩
  · rintro ⟨s, hs, hX⟩
    cases s with
    | nil => exact ⟨[], hs, by simp⟩
    | cons b s => exact ⟨s, hs, (CantorPrefix.mem_cylinder_cons b s X).mp hX |>.2⟩

/-- Prepending a fixed bit pulls relative effective open families back effectively. -/
theorem preimage_cons (hU : IsUniformlyEffectivelyOpenRelative A U) (b : Bool) :
    IsUniformlyEffectivelyOpenRelative A (fun n => CantorPrefix.cons b ⁻¹' U n) := by
  obtain ⟨W, hW, h⟩ := hU
  have hi : Primrec (fun p : (ℕ × List Bool) × Bool =>
      (p.1.1, cond p.2 (b :: p.1.2) [])) :=
    (Primrec.fst.comp Primrec.fst).pair
      (Primrec.cond Primrec.snd
        (Primrec.list_cons.comp (Primrec.const b) (Primrec.snd.comp Primrec.fst))
        (Primrec.const []))
  have hW' : REPredRelative A (fun p : (ℕ × List Bool) × Bool =>
      W (p.1.1, cond p.2 (b :: p.1.2) [])) := hW.comp hi.computableIn
  refine ⟨fun p => ∃ c : Bool, W (p.1, cond c (b :: p.2) []),
    hW'.exists_projection, fun n => ?_⟩
  dsimp only
  rw [h n]
  ext X
  constructor
  · rintro ⟨s, hs, hX⟩
    cases s with
    | nil => exact ⟨[], ⟨false, hs⟩, by simp⟩
    | cons a s =>
      have hh := (CantorPrefix.cons_mem_cylinder_cons b a s X).mp hX
      have hb : b = a := hh.1
      subst a
      exact ⟨s, ⟨true, hs⟩, hh.2⟩
  · rintro ⟨s, ⟨c, hs⟩, hX⟩
    cases c with
    | false => exact ⟨[], hs, by simp⟩
    | true => exact ⟨b :: s, hs,
        (CantorPrefix.cons_mem_cylinder_cons b b s X).mpr ⟨rfl, hX⟩⟩

end IsUniformlyEffectivelyOpenRelative

variable {A : Oracle}

/-- A fixed initial bit does not affect relative Martin-Löf randomness. -/
theorem martinLofRandomRelative_cons_iff (b : Bool) (X : Cantor) :
    MartinLofRandomRelative A (CantorPrefix.cons b X) ↔ MartinLofRandomRelative A X := by
  constructor
  · intro hX
    rw [martinLofRandomRelative_iff] at hX ⊢
    intro U hU hbound
    obtain ⟨n, hn⟩ := hX (fun n => CantorPrefix.drop 1 ⁻¹' U n) hU.preimage_drop_one
      (fun n => by rw [CantorPrefix.fairCoin_drop_preimage 1 (hU.level n).measurableSet]
                   exact hbound n)
    exact ⟨n, fun h => hn (by simpa using h)⟩
  · intro hX
    rw [martinLofRandomRelative_iff] at hX ⊢
    intro U hU hbound
    have hV : IsUniformlyEffectivelyOpenRelative A
        (fun n => CantorPrefix.cons b ⁻¹' U (n + 1)) :=
      (hU.reindex Primrec.succ.computableIn).preimage_cons b
    have hb : ∀ n, fairCoin (CantorPrefix.cons b ⁻¹' U (n + 1)) ≤ (1 / 2 : ℝ≥0∞) ^ n := by
      intro n
      calc
        _ ≤ 2 * fairCoin (U (n + 1)) :=
          CantorPrefix.fairCoin_cons_preimage_le b (hU.level (n + 1)).measurableSet
        _ ≤ 2 * (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
          gcongr
          exact hbound (n + 1)
        _ = (1 / 2 : ℝ≥0∞) ^ n := by
          rw [pow_succ, mul_left_comm, one_div,
            ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num), mul_one]
    obtain ⟨n, hn⟩ := hX _ hV hb
    exact ⟨n + 1, hn⟩

/-- Adding any fixed finite prefix preserves relative Martin-Löf randomness. -/
theorem martinLofRandomRelative_prepend_iff (s : List Bool) (X : Cantor) :
    MartinLofRandomRelative A (CantorPrefix.prepend s X) ↔ MartinLofRandomRelative A X := by
  induction s with
  | nil => rfl
  | cons b s ih => rw [CantorPrefix.prepend_cons, martinLofRandomRelative_cons_iff, ih]

/-- Deleting any fixed finite prefix preserves relative Martin-Löf randomness. -/
theorem martinLofRandomRelative_drop_iff (n : ℕ) (X : Cantor) :
    MartinLofRandomRelative A (CantorPrefix.drop n X) ↔ MartinLofRandomRelative A X := by
  have hOne (Y : Cantor) :
      MartinLofRandomRelative A (CantorPrefix.drop 1 Y) ↔ MartinLofRandomRelative A Y := by
    rw [← martinLofRandomRelative_cons_iff (Y 0) (CantorPrefix.drop 1 Y),
      CantorPrefix.cons_head_drop]
  induction n generalizing X with
  | zero => simp
  | succ n ih =>
    rw [CantorPrefix.drop_succ]
    exact (ih (CantorPrefix.drop 1 X)).trans (hOne X)

/-- Two sequences with equal tails, allowing different initial lengths, have the
same relative Martin-Löf randomness status. -/
theorem martinLofRandomRelative_iff_of_tail_eq {X Y : Cantor}
    (h : ∃ m n, ∀ k, X (m + k) = Y (n + k)) :
    MartinLofRandomRelative A X ↔ MartinLofRandomRelative A Y := by
  obtain ⟨m, n, h⟩ := h
  have ht : CantorPrefix.drop m X = CantorPrefix.drop n Y := funext h
  rw [← martinLofRandomRelative_drop_iff m X, ht, martinLofRandomRelative_drop_iff n Y]

end Klr
