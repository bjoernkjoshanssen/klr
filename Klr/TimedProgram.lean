module

public import Klr.FiniteStageCandidate
public import Klr.StageProgramLength
public import Klr.Computability.Hyperimmune

/-!
# Ordinary runtime bounds for the timed affine construction

For a fixed stage header, all candidate descriptions halt at every sufficiently
large rank. Bounded evaluation and ordinary minimization give one computable
runtime bound for the whole finite candidate list. A function escaping every
computable bound exceeds it at arbitrarily large admissible ranks.
-/

@[expose] public section

namespace Klr.TimedProgram

open Filter AffineDescription FiniteStageCandidate

/-- The old three-parameter encoding, with unused horizon advice fixed to zero. -/
def input (r q : ℕ) : ℕ := Nat.pair r (Nat.pair q 0)

def program (e : Nat.Partrec.Code) (r q : ℕ) : List Bool :=
  programFor e (input r q)

theorem computable_input : Computable₂ input :=
  Primrec₂.natPair.to_comp.comp Computable.fst
    (Primrec₂.natPair.to_comp.comp Computable.snd (Computable.const 0))

/-- A stronger length bound used by the finite rational reserve martingale. -/
theorem eventually_quarter_budget (e : Nat.Partrec.Code) :
    ∀ᶠ r : ℕ in atTop, ∀ q < r ^ 24, 4 * (program e r q).length ≤ r := by
  filter_upwards [AffineProgramLength.eventually_linear_size_le 768
    (8 * Nat.size (Encodable.encode e) + 32)] with r hr
  intro q hq
  have hi := StageProgramLength.size_input_le 0 r q 0 hq le_rfl
  have hp := AffineProgramLength.programFor_length_le e (input r q)
  simp only [Nat.size_zero, Nat.mul_zero, Nat.add_zero] at hi
  change 4 * (programFor e (input r q)).length ≤ r
  dsimp [input] at hp ⊢
  nlinarith

/-- Successful bounded executions remain successful at every larger bound. -/
theorem boundedRun_mono {p : List Bool} {s t : ℕ} (hst : s ≤ t)
    {c : AffineCode.Data} (hc : c ∈ boundedRun p s) : c ∈ boundedRun p t := by
  obtain ⟨v, hv, hvc⟩ := Option.mem_map.mp hc
  exact Option.mem_map.mpr ⟨v, Nat.Partrec.Code.evaln_mono hst hv, hvc⟩

/-- One finite test verifies termination for every candidate at a given rank. -/
def check (e : Nat.Partrec.Code) (r t : ℕ) : Bool :=
  EffectiveScan.boundedAll
    (fun q => (Nat.Partrec.Code.evaln t e (input r q)).isSome) (r ^ 24)

theorem check_eq_true (e : Nat.Partrec.Code) (r t : ℕ) :
    check e r t = true ↔
      ∀ q < r ^ 24, (Nat.Partrec.Code.evaln t e (input r q)).isSome = true :=
  EffectiveScan.boundedAll_eq_true _ _

theorem computable_check (e : Nat.Partrec.Code) : Computable₂ (check e) := by
  have hi : Computable (fun p : (ℕ × ℕ) × ℕ => input p.1.1 p.2) :=
    computable_input.comp (Computable.fst.comp Computable.fst) Computable.snd
  have he : Computable (fun p : (ℕ × ℕ) × ℕ =>
      Nat.Partrec.Code.evaln p.1.2 e (input p.1.1 p.2)) :=
    Nat.Partrec.Code.primrec_evaln.to_comp.comp
      (((Computable.snd.comp Computable.fst).pair (Computable.const e)).pair hi)
  have hb := EffectiveScan.computable_boundedAll
    (Primrec.option_isSome.to_comp.comp he).to₂
  have hr : Computable (fun p : ℕ × ℕ => p.1 ^ 24) :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).to_comp.comp Computable.fst
      (Computable.const 24)
  exact (hb.comp (Computable.id.pair hr)).to₂

theorem exists_check (e : Nat.Partrec.Code) (r : ℕ)
    (hh : ∀ q < r ^ 24, (run (program e r q)).Dom) :
    ∃ t, check e r t = true := by
  classical
  have ht : ∀ q : Fin (r ^ 24), ∃ t,
      (Nat.Partrec.Code.evaln t e (input r q.val)).isSome = true := by
    intro q
    have hd : (e.eval (input r q.val)).Dom := by
      simpa only [program, run_programFor, Part.map] using hh q.val q.isLt
    obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp hv
    exact ⟨t, Option.isSome_iff_exists.mpr ⟨v, ht⟩⟩
  choose time htime using ht
  refine ⟨Finset.univ.sup time, (check_eq_true e r _).mpr ?_⟩
  intro q hq
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (htime ⟨q, hq⟩)
  exact Option.isSome_iff_exists.mpr ⟨v,
    Nat.Partrec.Code.evaln_mono (Finset.le_sup (f := time) (Finset.mem_univ ⟨q, hq⟩)) hv⟩

/-- Eventual termination for the complete finite candidate family yields an
ordinary total computable runtime bound. The finite initial cutoff is fixed
before this function is constructed. -/
theorem exists_runtime_bound (e : Nat.Partrec.Code)
    (hh : ∀ᶠ r : ℕ in atTop, ∀ q < r ^ 24, (run (program e r q)).Dom) :
    ∃ h : ℕ → ℕ, Computable h ∧
      ∀ᶠ r : ℕ in atTop, ∀ q < r ^ 24, ∀ c ∈ run (program e r q),
        c ∈ boundedRun (program e r q) (h r) := by
  classical
  obtain ⟨R, hR⟩ := eventually_atTop.mp hh
  let P (r t : ℕ) : Prop := r < R ∨ check e r t = true
  have hP : ComputablePred (fun p : ℕ × ℕ => P p.1 p.2) := by
    have hb : Computable (fun p : ℕ × ℕ =>
        decide (p.1 < R) || check e p.1 p.2) :=
      Primrec.or.to_comp.comp
        (Primrec.nat_lt.decide.to_comp.comp Computable.fst (Computable.const R))
        (computable_check e)
    exact ComputablePred.computable_iff.mpr ⟨_, hb, by
      funext p
      apply propext
      simp [P]⟩
  have hex : ∀ r, ∃ t, P r t := by
    intro r
    by_cases hr : r < R
    · exact ⟨0, Or.inl hr⟩
    · obtain ⟨t, ht⟩ := exists_check e r (hR r (Nat.le_of_not_gt hr))
      exact ⟨t, Or.inr ht⟩
  refine ⟨fun r => Nat.find (hex r), Computable.find hP hex, ?_⟩
  filter_upwards [eventually_ge_atTop R] with r hr
  intro q hq c hc
  have ht : check e r (Nat.find (hex r)) = true :=
    (Nat.find_spec (hex r)).resolve_left (Nat.not_lt.mpr hr)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((check_eq_true e r _).mp ht q hq)
  have hv' : decodeOutput v ∈ boundedRun (program e r q) (Nat.find (hex r)) := by
    simpa only [boundedRun, program, programCode_programFor, programInput_programFor]
      using (Option.mem_map.mpr ⟨v, hv, rfl⟩ :
        decodeOutput v ∈ (Nat.Partrec.Code.evaln (Nat.find (hex r)) e
          (input r q)).map decodeOutput)
  have heq : c = decodeOutput v := Part.mem_unique hc (boundedRun_sound hv')
  simpa only [heq] using hv'

end Klr.TimedProgram
