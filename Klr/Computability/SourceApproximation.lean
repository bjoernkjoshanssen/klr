module

public import Klr.Computability.FiniteSource

/-!
# Computing from a finite source prefix

A computation using `A ⊕ S` can be approximated using `A` and a finite prefix
of `S`. The approximator searches every available shorter source prefix, so a
successful finite computation remains available as the source prefix grows.
This gives simultaneous eventual completeness in source length and time.
-/

@[expose] public section

namespace Klr.Computability

open Encodable

local instance : Encodable ℚ := (inferInstance : Primcodable ℚ).toEncodable

/-- A total finite-source approximation to a rational-valued oracle computation.
The first word is the known source prefix and the second is the function input. -/
structure SourceApproximation (A S : Oracle) (f : List Bool → ℚ) where
  approx : List Bool → List Bool → ℕ → Option ℚ
  computable_approx : ComputableIn {oracleFunction A}
    (fun p : (List Bool × List Bool) × ℕ => approx p.1.1 p.1.2 p.2)
  sound : ∀ {u v t q}, S ∈ cylinder u → approx u v t = some q → q = f v
  complete : ∀ v, ∃ M T, ∀ u, S ∈ cylinder u → M ≤ u.length →
    ∀ t, T ≤ t → approx u v t = some (f v)

namespace SourceApproximation

variable {A S : Oracle} {f : List Bool → ℚ}

/-- Reading one more source bit at every wait is enough to make the next
fixed computation ready; no separate time counter is needed. -/
theorem eventually_at_length (P : SourceApproximation A S f) (v : List Bool) :
    ∃ N, ∀ u, S ∈ cylinder u → N ≤ u.length →
      P.approx u v u.length = some (f v) := by
  obtain ⟨M, T, h⟩ := P.complete v
  exact ⟨max M T, fun u hu hlen =>
    h u hu ((le_max_left _ _).trans hlen) u.length ((le_max_right _ _).trans hlen)⟩

theorem eventually_inputPrefix (P : SourceApproximation A S f) (v : List Bool) :
    ∃ N, ∀ n, N ≤ n → P.approx (ScanRule.inputPrefix S n) v n = some (f v) := by
  obtain ⟨N, h⟩ := P.eventually_at_length v
  refine ⟨N, fun n hn => ?_⟩
  simpa using h (ScanRule.inputPrefix S n) (ScanRule.mem_cylinder_inputPrefix S n)
    (by simpa using hn)

/-- Compile an actual computation in `A ⊕ S` to a total bounded approximator
using only `A` and the supplied source word. -/
noncomputable def of_computableIn
    (hf : ComputableIn {oracleFunction (join A S)} f) : SourceApproximation A S f := by
  let h := FiniteSource.exists_code hf
  let d := Classical.choose h
  have hd : FiniteSource.Realizes A S f d := Classical.choose_spec h
  exact {
    approx := FiniteSource.approx A d
    computable_approx := FiniteSource.approx_computableIn A d
    sound := fun hu ha => FiniteSource.approx_sound hd hu ha
    complete := FiniteSource.approx_complete hd }

/-- The concrete compiler additionally preserves successful outputs when both
the valid source prefix and the time budget grow. -/
theorem of_computableIn_persistent
    (hf : ComputableIn {oracleFunction (join A S)} f)
    {u w v : List Bool} {s t : ℕ} {q : ℚ}
    (hu : S ∈ cylinder u) (hw : S ∈ cylinder w) (hlen : u.length ≤ w.length)
    (hst : s ≤ t) (h : (of_computableIn hf).approx u v s = some q) :
    (of_computableIn hf).approx w v t = some q :=
  FiniteSource.approx_persistent (Classical.choose_spec (FiniteSource.exists_code hf))
    hu hw hlen hst h

end SourceApproximation

end Klr.Computability
