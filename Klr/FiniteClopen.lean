module

public import Klr.EffectiveOpen
public import Klr.PoolAdviceComputable
public import Klr.PoolAdviceMeasure

/-!
# Finite unions of cylinders and exact rational probabilities

A finite list of cylinders may contain repetitions and overlapping prefixes.
At the maximum listed length, membership in their union is a Boolean test on
one finite word. Counting the accepted words therefore gives its exact
fair-coin probability. The count, rational probability, and dyadic budget check
are all computable; no oracle for real-valued measure is used.
-/

@[expose] public section

namespace Klr.FiniteClopen

open MeasureTheory SparseSearch RationalComputability
open scoped ENNReal

local instance : Encodable ℚ := (inferInstance : Primcodable ℚ).toEncodable

/-- The union of the listed cylinders, allowing overlap and repetition. -/
def event (L : List (List Bool)) : Set Cantor :=
  cylinderUnion (fun s => s ∈ L)

@[simp] theorem event_nil : event [] = ∅ := by
  ext X
  simp [event, cylinderUnion]

@[simp] theorem event_cons (s : List Bool) (L : List (List Bool)) :
    event (s :: L) = cylinder s ∪ event L := by
  ext X
  simp [event, cylinderUnion]

@[simp] theorem event_append (L M : List (List Bool)) :
    event (L ++ M) = event L ∪ event M := by
  ext X
  simp [event, cylinderUnion, or_and_right, exists_or]

theorem event_mono {L M : List (List Bool)} (h : L ⊆ M) : event L ⊆ event M := by
  rintro X ⟨s, hs, hX⟩
  exact ⟨s, h hs, hX⟩

theorem cylinder_subset_event {s : List Bool} {L : List (List Bool)} (hs : s ∈ L) :
    cylinder s ⊆ event L := fun _ hX => ⟨s, hs, hX⟩

theorem isClopen_event (L : List (List Bool)) : IsClopen (event L) := by
  induction L with
  | nil => simpa using (show IsClopen (∅ : Set Cantor) from ⟨isClosed_empty, isOpen_empty⟩)
  | cons s L ih =>
    rw [event_cons]
    exact ⟨(isClosed_cylinder s).union ih.1, (isOpen_cylinder s).union ih.2⟩

theorem measurableSet_event (L : List (List Bool)) : MeasurableSet (event L) :=
  (isClopen_event L).2.measurableSet

/-- A common depth containing every listed prefix. -/
def depth (L : List (List Bool)) : ℕ :=
  L.foldr (fun s n => max s.length n) 0

@[simp] theorem depth_nil : depth [] = 0 := rfl

@[simp] theorem depth_cons (s : List Bool) (L : List (List Bool)) :
    depth (s :: L) = max s.length (depth L) := rfl

theorem length_le_depth {s : List Bool} {L : List (List Bool)} (hs : s ∈ L) :
    s.length ≤ depth L := by
  induction L with
  | nil => simp at hs
  | cons t L ih =>
    rcases List.mem_cons.mp hs with rfl | hs
    · exact Nat.le_max_left _ _
    · exact (ih hs).trans (Nat.le_max_right _ _)

theorem depth_primrec : Primrec depth := by
  have hh : Primrec₂ (fun (_ : List (List Bool)) (p : List Bool × ℕ) =>
      max p.1.length p.2) :=
    (Primrec.nat_max.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  exact Primrec.list_foldr Primrec.id (Primrec.const 0) hh

theorem depth_computable : Computable depth := depth_primrec.to_comp

/-- A finite word is covered when one listed cylinder prefix is a prefix of it. -/
def covered (L : List (List Bool)) (v : List Bool) : Bool :=
  L.any fun s => decide (v.take s.length = s)

theorem covered_iff (L : List (List Bool)) (v : List Bool) :
    covered L v = true ↔ ∃ s ∈ L, v.take s.length = s := by
  simp [covered, List.any_eq_true]

theorem covered_primrec : Primrec₂ covered := by
  have hp : Primrec₂ (fun p : List (List Bool) × List Bool => fun s : List Bool =>
      decide (p.2.take s.length = s)) :=
    (Primrec.eq.decide.comp
      (Primrec.list_take.comp (Primrec.list_length.comp Primrec.snd)
        (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂
  exact Primrec.list_any Primrec.fst hp

theorem covered_computable : Computable₂ covered := covered_primrec.to_comp

theorem covered_inputPrefix_iff (L : List (List Bool)) (X : Cantor) {n : ℕ}
    (hn : ∀ s ∈ L, s.length ≤ n) :
    covered L (ScanRule.inputPrefix X n) = true ↔ X ∈ event L := by
  rw [covered_iff]
  constructor
  · rintro ⟨s, hs, h⟩
    rw [PoolAdvice.inputPrefix_take X (hn s hs)] at h
    exact ⟨s, hs, (PoolAdvice.inputPrefix_eq_iff_mem_cylinder X s.length s rfl).mp h⟩
  · rintro ⟨s, hs, hX⟩
    refine ⟨s, hs, ?_⟩
    rw [PoolAdvice.inputPrefix_take X (hn s hs)]
    exact (PoolAdvice.inputPrefix_eq_iff_mem_cylinder X s.length s rfl).mpr hX

/-- Exact mass: count covered words at the common depth and divide by their total number. -/
def mass (L : List (List Bool)) : ℚ :=
  ((words (depth L)).countP (covered L) : ℚ) / (2 : ℚ) ^ depth L

private theorem cast_countP_eq_sum {α : Type*} (L : List α) (p : α → Bool) :
    (L.countP p : ℚ) = (L.map (fun x => if p x then (1 : ℚ) else 0)).sum := by
  induction L with
  | nil => simp
  | cons x L ih => cases hp : p x <;> simp [hp, ih, add_comm]

theorem mass_eq_average (L : List (List Bool)) :
    mass L = PoolAdvice.average (depth L) (fun s => if covered L s then 1 else 0) := by
  rw [mass, cast_countP_eq_sum]
  rfl

theorem mass_computable : Computable mass := by
  have hf : Computable₂ (fun L : List (List Bool) => fun s =>
      if covered L s then (1 : ℚ) else 0) :=
    (Computable.cond covered_computable (Computable.const 1) (Computable.const 0)).of_eq
      (fun _ => by simp only [Bool.cond_eq_ite])
  exact (PoolAdvice.computable_average depth_computable hf).of_eq fun L =>
    (mass_eq_average L).symm

/-- The executable rational count is the actual fair-coin measure, as a real number. -/
theorem mass_eq_measureReal (L : List (List Bool)) :
    (mass L : ℝ) = fairCoin.real (event L) := by
  rw [mass_eq_average, PoolAdvice.average_eq_integral,
    ← integral_indicator_one (measurableSet_event L)]
  apply integral_congr_ae
  filter_upwards [] with X
  have h := covered_inputPrefix_iff L X (fun _ hs => length_le_depth hs)
  by_cases hX : X ∈ event L
  · simp [h.mpr hX, Set.indicator_of_mem hX]
  · simp [mt h.mp hX, Set.indicator_of_notMem hX]

theorem mass_nonneg (L : List (List Bool)) : 0 ≤ mass L := by
  unfold mass
  positivity

/-- The exact rational mass also agrees with the extended nonnegative measure. -/
theorem measure_event (L : List (List Bool)) :
    fairCoin (event L) = ENNReal.ofReal (mass L : ℝ) := by
  rw [mass_eq_measureReal, ofReal_measureReal]

@[simp] theorem mass_nil : mass [] = 0 := by
  apply (Rat.cast_injective (α := ℝ))
  rw [mass_eq_measureReal, event_nil]
  simp

theorem mass_mono {L M : List (List Bool)} (h : event L ⊆ event M) : mass L ≤ mass M := by
  apply (Rat.cast_le (K := ℝ)).mp
  rw [mass_eq_measureReal, mass_eq_measureReal]
  exact measureReal_mono h

theorem mass_le_one (L : List (List Bool)) : mass L ≤ 1 := by
  apply (Rat.cast_le (K := ℝ)).mp
  rw [mass_eq_measureReal]
  simp

/-- A dyadic threshold is itself a computable rational. -/
theorem dyadic_computable : Computable (fun n : ℕ => (1 / 2 : ℚ) ^ n) := by
  have hs : Computable₂ (fun (_ : ℕ) (p : ℕ × ℚ) => p.2 * (1 / 2)) :=
    (primrec_rat_mul.to_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.const (1 / 2))).to₂
  apply (Computable.nat_rec Computable.id (Computable.const (1 : ℚ)) hs).of_eq
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    simpa only [id_eq, Nat.rec_add_one, pow_succ] using
      congrArg (fun q : ℚ => q * (1 / 2)) ih

/-- The finite-union budget check requires only exact rational arithmetic. -/
theorem budgetCheck_computable :
    Computable (fun p : ℕ × List (List Bool) => decide (mass p.2 ≤ (1 / 2 : ℚ) ^ p.1)) :=
  primrec_rat_le.decide.to_comp.comp (mass_computable.comp Computable.snd)
    (dyadic_computable.comp Computable.fst)

/-- The decidable rational check has exactly the desired fair-coin interpretation. -/
theorem mass_le_dyadic_iff_measure_le (L : List (List Bool)) (n : ℕ) :
    mass L ≤ (1 / 2 : ℚ) ^ n ↔ fairCoin (event L) ≤ (1 / 2 : ℝ≥0∞) ^ n := by
  rw [measure_event]
  have hn : (0 : ℝ) ≤ ((1 / 2 : ℚ) ^ n : ℚ) := by positivity
  have he : ENNReal.ofReal (((1 / 2 : ℚ) ^ n : ℚ) : ℝ) = (1 / 2 : ℝ≥0∞) ^ n := by
    push_cast
    rw [ENNReal.ofReal_pow (by positivity)]
    congr 1
    norm_num [ENNReal.ofReal_div_of_pos]
  rw [← he, ENNReal.ofReal_le_ofReal_iff hn]
  exact Rat.cast_le.symm

end Klr.FiniteClopen
