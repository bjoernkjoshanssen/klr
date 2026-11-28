module

public import Klr.StageReconstruction
public import Klr.TimedPool

/-!
# Stage reconstruction using the pool's own horizon

The variable input is a rank and a candidate index. A third, ignored input
is retained so the existing short-program pairing estimates apply verbatim.
After the two eventually terminating searches, every valid list entry is
finished by an ordinary total finite syndrome computation.
-/

@[expose] public section

noncomputable section

namespace Klr.TimedStageReconstruction

open SparseListSearch

abbrev Input := StageReconstruction.Input

def decodeCandidate (n : ℕ) : PoolAdvice.Candidate :=
  (@Encodable.decode PoolAdvice.Candidate
    (inferInstance : Primcodable PoolAdvice.Candidate).toEncodable n).getD ([], 0)

theorem computable_decodeCandidate : Computable decodeCandidate :=
  Primrec.option_getD_default.to_comp.comp Computable.decode

@[simp] theorem decodeCandidate_encodeCandidate (C : PoolAdvice.Candidate) :
    decodeCandidate (PoolAdvice.encodeCandidate C) = C := by
  unfold decodeCandidate PoolAdvice.encodeCandidate
  rw [Encodable.encodek]
  rfl

def readPool (e : Nat.Partrec.Code) (r : ℕ) : Part PoolAdvice.Candidate :=
  (e.eval (r ^ 8)).map decodeCandidate

theorem partrec_readPool (e : Nat.Partrec.Code) : Partrec (readPool e) :=
  (Nat.Partrec.Code.eval_part.comp (Computable.const e)
    (SparseListConstruction.computable_pow_const 8)).map
      (computable_decodeCandidate.comp Computable.snd)

theorem mem_readPool {e : Nat.Partrec.Code} {r : ℕ} {C : PoolAdvice.Candidate}
    (h : PoolAdvice.encodeCandidate C ∈ e.eval (r ^ 8)) : C ∈ readPool e r := by
  simpa only [readPool, decodeCandidate_encodeCandidate] using Part.mem_map decodeCandidate h

def afterPool (rules : List BettingStrategy) (cs : List AffineCode.Data)
    (τ θ : ℚ) (p : Input × PoolAdvice.Candidate) : Part AffineCode.Data :=
  (SparseListConstruction.construct τ θ p.1.1).bind fun L =>
    StageSyndromeObjective.finish rules cs ((p.2.1, L.getD p.1.2.1 default), p.2.2)

theorem partrec_afterPool (rules : List BettingStrategy) (cs : List AffineCode.Data)
    (τ θ : ℚ) : Partrec (afterPool rules cs τ θ) := by
  have hs : Partrec (fun p : Input × PoolAdvice.Candidate =>
      SparseListConstruction.construct τ θ p.1.1) :=
    (SparseListConstruction.partrec_construct τ θ).comp
      (Computable.fst.comp Computable.fst)
  have hG : Computable (fun p : (Input × PoolAdvice.Candidate) × CodeList => p.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hV : Computable (fun p : (Input × PoolAdvice.Candidate) × CodeList => p.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hq : Computable (fun p : (Input × PoolAdvice.Candidate) × CodeList => p.1.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have ha := (Primrec.list_getD (default : Entry)).to_comp.comp Computable.snd hq
  have hf := (StageSyndromeObjective.partrec_finish rules cs).comp ((hG.pair ha).pair hV)
  exact hs.bind hf.to₂

def run (rules : List BettingStrategy) (cs : List AffineCode.Data)
    (poolProgram : Nat.Partrec.Code) (τ θ : ℚ) (input : Input) : Part AffineCode.Data :=
  (readPool poolProgram input.1).bind fun C => afterPool rules cs τ θ (input, C)

theorem partrec_run (rules : List BettingStrategy) (cs : List AffineCode.Data)
    (poolProgram : Nat.Partrec.Code) (τ θ : ℚ) :
    Partrec (run rules cs poolProgram τ θ) :=
  ((partrec_readPool poolProgram).comp Computable.fst).bind
    (partrec_afterPool rules cs τ θ).to₂

theorem exists_fixed_program (rules : List BettingStrategy) (cs : List AffineCode.Data)
    (poolProgram : Nat.Partrec.Code) (τ θ : ℚ) :
    ∃ e : Nat.Partrec.Code, ∀ r q b,
      AffineDescription.run (AffineDescription.programFor e (Nat.pair r (Nat.pair q b))) =
        run rules cs poolProgram τ θ (r, (q, b)) := by
  have hp := (partrec_run rules cs poolProgram τ θ).comp
    StageReconstruction.computable_inputOfNat
  obtain ⟨e, he⟩ := Nat.Partrec.Code.exists_code.mp hp
  refine ⟨e, fun r q b => ?_⟩
  rw [AffineDescription.run_programFor, he]
  simp only [Encodable.decode_nat, Part.coe_some, Part.bind_some,
    StageReconstruction.inputOfNat_pair, Part.map_map]
  exact Part.map_id' (fun _ => AffineDescription.decodeOutput_encode _) _

theorem mem_run_of_witnesses (rules : List BettingStrategy) (cs : List AffineCode.Data)
    (poolProgram : Nat.Partrec.Code) (τ θ : ℚ)
    {r q b V : ℕ} {G : List ℕ} {L : CodeList} {c : AffineCode.Data}
    (hG : PoolAdvice.encodeCandidate (G, V) ∈ poolProgram.eval (r ^ 8))
    (hL : L ∈ SparseListConstruction.construct τ θ r)
    (hc : c ∈ StageSyndromeObjective.finish rules cs ((G, L.getD q default), V)) :
    c ∈ run rules cs poolProgram τ θ (r, (q, b)) :=
  Part.mem_bind (mem_readPool hG) (Part.mem_bind hL hc)

end Klr.TimedStageReconstruction
