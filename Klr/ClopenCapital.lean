module

public import Klr.FiniteClopen
public import Klr.SplittingClopen

/-!
# Exact conditional capital of a finite clopen event

Intersecting a finite cylinder union with a prefix cylinder is an effective
operation on finite lists. Multiplying its rational mass by the reciprocal
mass of the prefix cylinder gives a uniformly computable fair capital. Along
each member of the event this capital is eventually exactly one.
-/

@[expose] public section

namespace Klr.ClopenCapital

open MeasureTheory RationalComputability
open scoped ENNReal

local instance : Encodable ℚ := (inferInstance : Primcodable ℚ).toEncodable

/-- The intersection of two cylinders is empty or is their longer cylinder. -/
def intersectionPiece (s v : List Bool) : List (List Bool) :=
  if v.take s.length = s then [v]
  else if s.take v.length = v then [s]
  else []

theorem event_intersectionPiece (s v : List Bool) :
    FiniteClopen.event (intersectionPiece s v) = cylinder s ∩ cylinder v := by
  by_cases hs : v.take s.length = s
  · have hsub : cylinder v ⊆ cylinder s :=
      cylinder_subset_of_prefix (List.prefix_iff_eq_take.mpr hs.symm)
    simp only [intersectionPiece, hs, ite_true, FiniteClopen.event_cons,
      FiniteClopen.event_nil, Set.union_empty, Set.inter_eq_right.mpr hsub]
  · by_cases hv : s.take v.length = v
    · have hsub : cylinder s ⊆ cylinder v :=
        cylinder_subset_of_prefix (List.prefix_iff_eq_take.mpr hv.symm)
      simp only [intersectionPiece, hs, hv, ite_false, ite_true,
        FiniteClopen.event_cons, FiniteClopen.event_nil, Set.union_empty,
        Set.inter_eq_left.mpr hsub]
    · simp only [intersectionPiece, hs, hv, ite_false, FiniteClopen.event_nil]
      apply Eq.symm
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro X ⟨hXs, hXv⟩
      rw [cylinder_eq_monotone_inputEvent] at hXs hXv
      rcases StoppingTranscript.comparable_of_mem_inputEvent
        ScanRule.monotone hXs hXv with h | h
      · exact hs (List.prefix_iff_eq_take.mp h).symm
      · exact hv (List.prefix_iff_eq_take.mp h).symm

theorem intersectionPiece_primrec : Primrec₂ intersectionPiece := by
  have hs : Primrec (fun p : List Bool × List Bool =>
      decide (p.2.take p.1.length = p.1)) :=
    Primrec.eq.decide.comp
      (Primrec.list_take.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd)
      Primrec.fst
  have hv : Primrec (fun p : List Bool × List Bool =>
      decide (p.1.take p.2.length = p.2)) :=
    Primrec.eq.decide.comp
      (Primrec.list_take.comp (Primrec.list_length.comp Primrec.snd) Primrec.fst)
      Primrec.snd
  apply (Primrec.cond hs (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
    (Primrec.cond hv (Primrec.list_cons.comp Primrec.fst (Primrec.const []))
      (Primrec.const []))).of_eq
  intro p
  simp only [intersectionPiece, Bool.cond_eq_ite, decide_eq_true_eq]

/-- A finite list presenting the actual intersection with a prefix cylinder. -/
def intersection (L : List (List Bool)) (v : List Bool) : List (List Bool) :=
  L.flatMap (fun s => intersectionPiece s v)

theorem event_intersection (L : List (List Bool)) (v : List Bool) :
    FiniteClopen.event (intersection L v) = FiniteClopen.event L ∩ cylinder v := by
  induction L with
  | nil => simp [intersection]
  | cons s L ih =>
    change FiniteClopen.event (intersectionPiece s v ++ intersection L v) = _
    rw [FiniteClopen.event_append, event_intersectionPiece, ih,
      FiniteClopen.event_cons, Set.union_inter_distrib_right]

theorem intersection_primrec : Primrec₂ intersection := by
  have hp : Primrec (fun p : (List (List Bool) × List Bool) × List Bool =>
      intersectionPiece p.2 p.1.2) :=
    intersectionPiece_primrec.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  exact Primrec.list_flatMap Primrec.fst hp.to₂

/-- The fair conditional probability of the finite event after reading `v`. -/
def conditional (L : List (List Bool)) (v : List Bool) : ℚ :=
  (2 : ℚ) ^ v.length * FiniteClopen.mass (intersection L v)

theorem conditional_eq_measure (L : List (List Bool)) (v : List Bool) :
    (conditional L v : ℝ) =
      (2 : ℝ) ^ v.length * fairCoin.real (FiniteClopen.event L ∩ cylinder v) := by
  rw [conditional, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
    FiniteClopen.mass_eq_measureReal, event_intersection]

theorem conditional_nonneg (L : List (List Bool)) (v : List Bool) :
    0 ≤ conditional L v :=
  mul_nonneg (by positivity) (FiniteClopen.mass_nonneg _)

@[simp] theorem conditional_nil (L : List (List Bool)) :
    conditional L [] = FiniteClopen.mass L := by
  apply (Rat.cast_injective (α := ℝ))
  rw [conditional_eq_measure, FiniteClopen.mass_eq_measureReal]
  simp

theorem conditional_fair (L : List (List Bool)) (v : List Bool) :
    conditional L (v ++ [false]) + conditional L (v ++ [true]) =
      2 * conditional L v := by
  apply (Rat.cast_injective (α := ℝ))
  push_cast
  rw [conditional_eq_measure, conditional_eq_measure, conditional_eq_measure]
  have hd : Disjoint (FiniteClopen.event L ∩ cylinder (v ++ [false]))
      (FiniteClopen.event L ∩ cylinder (v ++ [true])) :=
    (Splitting.cylinder_children_disjoint v).mono
      Set.inter_subset_right Set.inter_subset_right
  have hm := measureReal_union (μ := fairCoin) hd
    ((FiniteClopen.measurableSet_event L).inter (measurableSet_cylinder (v ++ [true])))
  rw [← Set.inter_union_distrib_left, Splitting.cylinder_children_union] at hm
  simp only [List.length_append, List.length_singleton, pow_succ]
  rw [hm]
  ring

/-- A prefix can amplify the initial mass by at most its inverse probability. -/
theorem conditional_le (L : List (List Bool)) (v : List Bool) :
    conditional L v ≤ (2 : ℚ) ^ v.length * FiniteClopen.mass L := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply FiniteClopen.mass_mono
  rw [event_intersection]
  exact Set.inter_subset_left

theorem conditional_eq_one_of_subset {L : List (List Bool)} {v : List Bool}
    (hv : cylinder v ⊆ FiniteClopen.event L) : conditional L v = 1 := by
  apply (Rat.cast_injective (α := ℝ))
  rw [conditional_eq_measure, Set.inter_eq_right.mpr hv]
  simp only [measureReal_def, fairCoin_cylinder, ENNReal.toReal_pow,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, Rat.cast_one]
  rw [← mul_pow]
  norm_num

theorem conditional_eq_one_of_covered {L : List (List Bool)} {v : List Bool}
    (hv : FiniteClopen.covered L v = true) : conditional L v = 1 := by
  obtain ⟨s, hs, hvs⟩ := (FiniteClopen.covered_iff L v).mp hv
  apply conditional_eq_one_of_subset
  exact (cylinder_subset_of_prefix (List.prefix_iff_eq_take.mpr hvs.symm)).trans
    (FiniteClopen.cylinder_subset_event hs)

theorem conditional_eq_one_inputPrefix {L : List (List Bool)} {X : Cantor}
    (hX : X ∈ FiniteClopen.event L) {n : ℕ} (hn : FiniteClopen.depth L ≤ n) :
    conditional L (ScanRule.inputPrefix X n) = 1 := by
  apply conditional_eq_one_of_covered
  exact (FiniteClopen.covered_inputPrefix_iff L X
    (fun _ hs => (FiniteClopen.length_le_depth hs).trans hn)).mpr hX

/-- Once an event member's prefix is sufficiently long, its capital is one forever. -/
theorem eventually_conditional_eq_one {L : List (List Bool)} {X : Cantor}
    (hX : X ∈ FiniteClopen.event L) :
    ∃ N, ∀ n ≥ N, conditional L (ScanRule.inputPrefix X n) = 1 :=
  ⟨FiniteClopen.depth L, fun _ hn => conditional_eq_one_inputPrefix hX hn⟩

/-- Both the event and the observed prefix are ordinary finite computable inputs. -/
theorem conditional_computable : Computable₂ conditional := by
  have hp : Primrec (fun n : ℕ => (2 : ℚ) ^ n) :=
    (primrec_rat_natCast.comp
      ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id)).of_eq
        (fun _ => by simp)
  have hpow : Computable (fun p : List (List Bool) × List Bool =>
      (2 : ℚ) ^ p.2.length) :=
    hp.to_comp.comp (Primrec.list_length.comp Primrec.snd).to_comp
  have hm : Computable (fun p : List (List Bool) × List Bool =>
      FiniteClopen.mass (intersection p.1 p.2)) :=
    FiniteClopen.mass_computable.comp intersection_primrec.to_comp
  exact primrec_rat_mul.to_comp.comp hpow hm

end Klr.ClopenCapital
