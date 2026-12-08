module

public import Klr.StagedMartinLof
public import Klr.RelativeOpenStages
public import Klr.TrimmedOpenStages

/-!
# A universal relative Martin-Löf test with finite stages

Every oracle program is first clipped, level by level, using exact rational
finite-union probabilities. Clipping preserves a level whenever its original
measure already meets the required bound. The universal level `n` combines
level `n + e + 1` of clipped program `e`; the geometric sum of these budgets is
`2⁻ⁿ`. Only finitely many programs and candidates are processed at each stage.

This construction supplies the concrete staged universal test used by the
adaptive source router. It does not rely on recognizing which oracle programs
enumerate valid tests.
-/

@[expose] public section

namespace Klr

open MeasureTheory
open _root_.Klr.Computability
open scoped ENNReal

namespace UniversalMartinLof

/-- Finite stages of a single program level after the exact budget checks. -/
def componentStage (A : Oracle) (code n s : ℕ) : List (List Bool) :=
  TrimmedOpenStages.stage (RelativeOpenStages.candidate A code n) n s

theorem componentStage_computableIn (A : Oracle) :
    ComputableIn₂ {oracleFunction A}
      (fun p : ℕ × ℕ => componentStage A p.1 p.2) :=
  TrimmedOpenStages.stage_computableIn (RelativeOpenStages.candidate_computableIn A)
    ComputableIn.snd

theorem componentStage_mono (A : Oracle) (code n : ℕ) {s t : ℕ} (hst : s ≤ t) :
    componentStage A code n s ⊆ componentStage A code n t :=
  TrimmedOpenStages.stage_mono _ _ hst

/-- One clipped open level. -/
def component (A : Oracle) (code n : ℕ) : Set Cantor :=
  ⋃ s, FiniteClopen.event (componentStage A code n s)

theorem component_measure_le (A : Oracle) (code n : ℕ) :
    fairCoin (component A code n) ≤ (1 / 2 : ℝ≥0∞) ^ n := by
  have hm : Monotone (fun s => FiniteClopen.event (componentStage A code n s)) :=
    fun _ _ h => FiniteClopen.event_mono (componentStage_mono A code n h)
  rw [component, hm.measure_iUnion]
  exact iSup_le fun s => TrimmedOpenStages.stage_measure_le _ _ s

theorem generated_eq_programOpen (A : Oracle) (code n : ℕ) :
    TrimmedOpenStages.generated (RelativeOpenStages.candidate A code n) =
      programOpenRelative A code n := by
  ext X
  change (∃ s σ, RelativeOpenStages.candidate A code n s = some σ ∧ X ∈ cylinder σ) ↔
    ∃ σ, programAcceptsRelative A code (n, σ) ∧ X ∈ cylinder σ
  constructor
  · rintro ⟨s, σ, hs, hX⟩
    exact ⟨σ, RelativeOpenStages.candidate_sound hs, hX⟩
  · rintro ⟨σ, hσ, hX⟩
    obtain ⟨s, hs⟩ := RelativeOpenStages.candidate_complete hσ
    exact ⟨s, σ, hs, hX⟩

/-- Valid levels are preserved exactly, including their overlapping cylinders. -/
theorem component_eq_of_measure_le {A : Oracle} {code n : ℕ}
    (h : fairCoin (programOpenRelative A code n) ≤ (1 / 2 : ℝ≥0∞) ^ n) :
    component A code n = programOpenRelative A code n := by
  have hg : fairCoin (TrimmedOpenStages.generated
      (RelativeOpenStages.candidate A code n)) ≤ (1 / 2 : ℝ≥0∞) ^ n := by
    simpa only [generated_eq_programOpen] using h
  exact (TrimmedOpenStages.complete_of_bound _ _ hg).trans
    (generated_eq_programOpen A code n)

/-- The universal level combines all programs with a summable shifted budget. -/
def level (A : Oracle) (n : ℕ) : Set Cantor :=
  ⋃ code, component A code (n + code + 1)

/-- Stage `s` has processed the first `s` programs and first `s` proposals of each. -/
def stage (A : Oracle) (n s : ℕ) : List (List Bool) :=
  (List.range s).flatMap fun code => componentStage A code (n + code + 1) s

theorem stage_computableIn (A : Oracle) :
    ComputableIn₂ {oracleFunction A} (stage A) := by
  have hi : Primrec (fun p : (ℕ × ℕ) × ℕ =>
      ((p.2, p.1.1 + p.2 + 1), p.1.2)) :=
    (Primrec.snd.pair
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.const 1))).pair (Primrec.snd.comp Primrec.fst)
  have hr : ComputableIn₂ {oracleFunction A}
      (fun p : ℕ × ℕ => fun code => componentStage A code (p.1 + code + 1) p.2) :=
    RelativeComputable.comp
      (f := fun p : (ℕ × ℕ) × ℕ => componentStage A p.1.1 p.1.2 p.2)
      (g := fun p : (ℕ × ℕ) × ℕ => ((p.2, p.1.1 + p.2 + 1), p.1.2))
      (componentStage_computableIn A) hi.computableIn
  have htab : ComputableIn {oracleFunction A} (fun p : (ℕ × ℕ) × ℕ =>
      (List.range p.2).map (fun code => componentStage A code (p.1.1 + code + 1) p.1.2)) :=
    RelativeComputable.tabulate
      (f := fun p : ℕ × ℕ => fun code => componentStage A code (p.1 + code + 1) p.2) hr
  have ht : ComputableIn {oracleFunction A} (fun p : ℕ × ℕ =>
      (List.range p.2).map (fun code => componentStage A code (p.1 + code + 1) p.2)) :=
    RelativeComputable.comp
      (f := fun p : (ℕ × ℕ) × ℕ => (List.range p.2).map
        (fun code => componentStage A code (p.1.1 + code + 1) p.1.2))
      (g := fun p : ℕ × ℕ => (p, p.2))
      htab (Primrec.id.pair Primrec.snd).computableIn
  have hf : ComputableIn {oracleFunction A} (fun p : ℕ × ℕ =>
      ((List.range p.2).map
        (fun code => componentStage A code (p.1 + code + 1) p.2)).flatten) :=
    RelativeComputable.comp
      (f := List.flatten)
      (g := fun p : ℕ × ℕ => (List.range p.2).map
        (fun code => componentStage A code (p.1 + code + 1) p.2))
      Primrec.list_flatten.computableIn ht
  exact RelativeComputable.of_eq
    (f := fun p : ℕ × ℕ => ((List.range p.2).map
      (fun code => componentStage A code (p.1 + code + 1) p.2)).flatten)
    (g := fun p : ℕ × ℕ => stage A p.1 p.2) hf (fun _ => rfl)

theorem stage_mono (A : Oracle) (n : ℕ) {s t : ℕ} (hst : s ≤ t) :
    stage A n s ⊆ stage A n t := by
  intro σ hσ
  obtain ⟨code, hc, hσ⟩ := List.mem_flatMap.mp hσ
  exact List.mem_flatMap.mpr ⟨code,
    List.mem_range.mpr ((List.mem_range.mp hc).trans_le hst),
    componentStage_mono A code (n + code + 1) hst hσ⟩

theorem stage_union_eq_level (A : Oracle) (n : ℕ) :
    (⋃ s, FiniteClopen.event (stage A n s)) = level A n := by
  ext X
  simp only [level, component, Set.mem_iUnion, FiniteClopen.event,
    cylinderUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, σ, hσ, hX⟩
    obtain ⟨code, _, hσ⟩ := List.mem_flatMap.mp hσ
    exact ⟨code, s, σ, hσ, hX⟩
  · rintro ⟨code, s, σ, hσ, hX⟩
    refine ⟨max (code + 1) s, σ, ?_, hX⟩
    exact List.mem_flatMap.mpr ⟨code,
      List.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self code) (le_max_left _ _)),
      componentStage_mono A code (n + code + 1) (le_max_right _ _) hσ⟩

theorem uniform (A : Oracle) : IsUniformlyEffectivelyOpenRelative A (level A) := by
  have he : (fun n => ⋃ s, cylinderUnion (fun σ => σ ∈ stage A n s)) = level A :=
    funext fun n => stage_union_eq_level A n
  rw [← he]
  exact isUniformlyEffectivelyOpenRelative_of_stages (stage A) (stage_computableIn A)

theorem tsum_budget (n : ℕ) :
    (∑' code : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + code + 1)) = (1 / 2 : ℝ≥0∞) ^ n := by
  simp_rw [show ∀ code : ℕ, n + code + 1 = code + (n + 1) by omega, pow_add]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, pow_succ]
  norm_num
  calc
    _ = ((2 : ℝ≥0∞) * 2⁻¹) * 2⁻¹ ^ n := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- The geometric budgets give the full universal level the genuine test bound. -/
theorem measure_level_le (A : Oracle) (n : ℕ) :
    fairCoin (level A n) ≤ (1 / 2 : ℝ≥0∞) ^ n := by
  calc
    fairCoin (level A n) ≤ ∑' code, fairCoin (component A code (n + code + 1)) :=
      measure_iUnion_le _
    _ ≤ ∑' code : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + code + 1) :=
      tsum_le_tsum fun code => component_measure_le A code (n + code + 1)
    _ = _ := tsum_budget n

/-- Any sequence failing any relative test lies in every universal level. -/
theorem mem_level_of_not_random {A : Oracle} {X : Cantor}
    (hX : ¬MartinLofRandomRelative A X) (n : ℕ) : X ∈ level A n := by
  obtain ⟨T, hT⟩ := (not_martinLofRandomRelative_iff X).mp hX
  apply Set.mem_iUnion.mpr
  refine ⟨T.code, ?_⟩
  rw [component_eq_of_measure_le (T.measure_le (n + T.code + 1))]
  exact hT (n + T.code + 1)

theorem universal (A : Oracle) (X : Cantor) :
    ¬MartinLofRandomRelative A X ↔ ∀ n, X ∈ level A n := by
  constructor
  · exact mem_level_of_not_random
  · exact not_martinLofRandomRelative_of_uniform (uniform A) (measure_level_le A)

end UniversalMartinLof

/-- A universal relative test with actual uniformly oracle-computable finite
stages. Only the code representing the effective open family is selected by
choice; the stage function is the explicit clipping-and-mixing algorithm. -/
noncomputable def universalMartinLofTestRelative (A : Oracle) :
    UniversalMartinLofTestRelative A := by
  let h := MartinLofTestRelative.exists_of_uniform
    (UniversalMartinLof.uniform A) (UniversalMartinLof.measure_level_le A)
  let T := Classical.choose h
  have hT := Classical.choose_spec h
  refine {
    test := T
    stage := UniversalMartinLof.stage A
    computable_stage := UniversalMartinLof.stage_computableIn A
    stage_mono := UniversalMartinLof.stage_mono A
    level_eq := ?_
    universal := ?_ }
  · intro n
    exact (hT n).trans (UniversalMartinLof.stage_union_eq_level A n).symm
  · intro X
    rw [UniversalMartinLof.universal]
    exact forall_congr' fun n => by rw [MartinLofTestRelative.level, hT n]

@[simp] theorem universalMartinLofTestRelative_stage (A : Oracle) :
    (universalMartinLofTestRelative A).stage = UniversalMartinLof.stage A := rfl

/-- The stage interface is inhabited by the concrete construction. -/
theorem nonempty_universalMartinLofTestRelative (A : Oracle) :
    Nonempty (UniversalMartinLofTestRelative A) :=
  ⟨universalMartinLofTestRelative A⟩

end Klr
