module

public import Klr.Computability.RelativeComputable
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Hyperimmune-free oracles

Hyperimmune-freeness is stated using Mathlib's actual relative computability
relation. Its negation supplies a total oracle-computable function escaping
every ordinary computable bound at arbitrarily large arguments.
-/

@[expose] public section

namespace Klr.Computability

open Filter

/-- A computable characteristic function adds no computational power. -/
theorem computableIn_iff_of_computable_oracle
    {α β : Type*} [Primcodable α] [Primcodable β]
    {A : Oracle} (hA : Computable A) {f : α → β} :
    ComputableIn {oracleFunction A} f ↔ Computable f := by
  constructor
  · intro hf
    exact RecursiveIn.partrec_of_oracle (fun g hg => by
      rw [Set.mem_singleton_iff.mp hg]
      exact bit_primrec.to_comp.comp hA) hf
  · exact Computable.computableIn

theorem computable_zeroOracle : Computable zeroOracle := Computable.const false

/-- The typed total-function form of computation with the empty oracle. -/
theorem computableIn_zeroOracle_iff
    {α β : Type*} [Primcodable α] [Primcodable β] {f : α → β} :
    ComputableIn {oracleFunction zeroOracle} f ↔ Computable f :=
  computableIn_iff_of_computable_oracle computable_zeroOracle

/-- Every total function computable from the oracle is eventually bounded
by an ordinary computable function. -/
def HyperimmuneFree (A : Oracle) : Prop :=
  ∀ f : ℕ → ℕ, ComputableIn {oracleFunction A} f →
    ∃ h : ℕ → ℕ, Computable h ∧ ∀ᶠ n in atTop, f n ≤ h n

/-- An ordinary computable upper bound fails at arbitrarily large inputs. -/
def EscapesComputableBounds (g : ℕ → ℕ) : Prop :=
  ∀ h : ℕ → ℕ, Computable h → ∀ N : ℕ,
    ∃ n : ℕ, N ≤ n ∧ h n < g n

theorem not_eventually_le_iff {f h : ℕ → ℕ} :
    (¬ ∀ᶠ n in atTop, f n ≤ h n) ↔
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ h n < f n := by
  constructor
  · intro hf N
    by_contra! hN
    exact hf (eventually_atTop.mpr ⟨N, fun n hn => hN n hn⟩)
  · intro hf hh
    obtain ⟨N, hN⟩ := eventually_atTop.mp hh
    obtain ⟨n, hn, hlt⟩ := hf N
    exact (not_lt_of_ge (hN n hn)) hlt

/-- The escaping-function form of failure of hyperimmune-freeness. -/
theorem not_hyperimmuneFree_iff (A : Oracle) :
    ¬ HyperimmuneFree A ↔
      ∃ g : ℕ → ℕ, ComputableIn {oracleFunction A} g ∧
        EscapesComputableBounds g := by
  classical
  constructor
  · intro hA
    obtain ⟨g, hg⟩ := not_forall.mp hA
    have hgc : ComputableIn {oracleFunction A} g := by
      by_contra h
      exact hg (fun hc => False.elim (h hc))
    refine ⟨g, hgc, fun h hh => not_eventually_le_iff.mp ?_⟩
    intro hbound
    exact hg (fun _ => ⟨h, hh, hbound⟩)
  · rintro ⟨g, hg, hescape⟩ hA
    obtain ⟨h, hh, hbound⟩ := hA g hg
    exact (not_eventually_le_iff.mpr (hescape h hh)) hbound

theorem HyperimmuneFree.of_reduces {A B : Oracle}
    (hB : HyperimmuneFree B) (hAB : Reduces A B) : HyperimmuneFree A := by
  intro f hf
  exact hB f (RelativeComputable.transfer hf hAB)

theorem hyperimmuneFree_of_computable {A : Oracle} (hA : Computable A) :
    HyperimmuneFree A := by
  intro f hf
  exact ⟨f, (computableIn_iff_of_computable_oracle hA).mp hf,
    Eventually.of_forall (fun _ => le_rfl)⟩

theorem hyperimmuneFree_zeroOracle : HyperimmuneFree zeroOracle :=
  hyperimmuneFree_of_computable computable_zeroOracle

/-- Escaping functions meet every eventual rank requirement while also
exceeding a prescribed computable running-time bound. -/
theorem EscapesComputableBounds.exists_eventually
    {g : ℕ → ℕ} (hg : EscapesComputableBounds g)
    {P : ℕ → Prop} (hP : ∀ᶠ n in atTop, P n)
    {h : ℕ → ℕ} (hh : Computable h) :
    ∃ n, P n ∧ h n ≤ g n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hP
  obtain ⟨n, hn, hlt⟩ := hg h hh N
  exact ⟨n, hN n hn, hlt.le⟩

end Klr.Computability
