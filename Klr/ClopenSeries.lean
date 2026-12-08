module

public import Klr.ClopenCapital
public import Klr.EffectiveClosedCodes
public import Klr.RelativizedBetting
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Computable martingales from rapidly shrinking clopen events

For a uniformly oracle-computable sequence of clopen events with probabilities
at most `2^(-2*(k+1))`, weight the conditional probability of the `k`th event
by `2^(k+1)`. The series has a uniform dyadic tail estimate at each finite
word. Adding a constant reserve makes its initial capital exactly one without
changing fairness or success. Infinitely many clopen hits therefore contradict
computable randomness relative to the same oracle.
-/

@[expose] public section

namespace Klr.ClopenSeries

open ClopenCapital RationalComputability _root_.Klr.Computability
open scoped BigOperators

local instance instEncodableRatClopenSeries : Encodable ℚ :=
  (inferInstance : Primcodable ℚ).toEncodable

/-- The rapidly increasing reward assigned to the `k`th clopen event. -/
def weight (k : ℕ) : ℚ := 2 ^ (k + 1)

theorem primrec_weight : Primrec weight := by
  have hp : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  apply (primrec_rat_natCast.comp (hp.comp (Primrec.const 2) Primrec.succ)).of_eq
  intro k
  simp [weight]

variable (L : ℕ → List (List Bool))

/-- One exact rational summand of the capital. -/
def term (v : List Bool) (k : ℕ) : ℚ := weight k * conditional (L k) v

theorem term_nonneg (v : List Bool) (k : ℕ) : 0 ≤ term L v k := by
  exact mul_nonneg (by unfold weight; positivity) (conditional_nonneg _ _)

theorem term_fair (v : List Bool) (k : ℕ) :
    term L (v ++ [false]) k + term L (v ++ [true]) k = 2 * term L v k := by
  unfold term
  rw [← mul_add, conditional_fair]
  ring

/-- The rational prefix sum is computed by a bounded loop. -/
def partialSum (v : List Bool) (N : ℕ) : ℚ := PoolAdvice.boundedSum (term L v) N

theorem partialSum_eq_sum (v : List Bool) (N : ℕ) :
    partialSum L v N = ∑ k ∈ Finset.range N, term L v k := by
  induction N with
  | zero => simp [partialSum, PoolAdvice.boundedSum]
  | succ N ih =>
    change partialSum L v N + term L v N = _
    rw [Finset.sum_range_succ, ih]

/-- The unnormalized weighted sum of conditional clopen probabilities. -/
noncomputable def raw (v : List Bool) : ℝ := ∑' k, (term L v k : ℝ)

private theorem two_mul_half_pow (n : ℕ) :
    (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by
  rw [← mul_pow]
  norm_num

private theorem summable_geometric_weight :
    Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) := by
  simpa only [pow_succ] using summable_geometric_two.mul_right (1 / 2)

private theorem tsum_geometric_weight :
    (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
  simp only [pow_succ, tsum_mul_right, tsum_geometric_two]
  norm_num

private theorem tsum_geometric_weight_tail (N : ℕ) :
    (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N + 1)) = (1 / 2 : ℝ) ^ N := by
  calc
    (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N + 1)) =
        ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ N := by
      apply tsum_congr
      intro k
      rw [← pow_add]
      congr 1
      omega
    _ = (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) * (1 / 2 : ℝ) ^ N := tsum_mul_right
    _ = (1 / 2 : ℝ) ^ N := by rw [tsum_geometric_weight, one_mul]

variable (hmass : ∀ k, FiniteClopen.mass (L k) ≤ (1 / 2 : ℚ) ^ (2 * (k + 1)))

include hmass

theorem term_le (v : List Bool) (k : ℕ) :
    (term L v k : ℝ) ≤ (2 : ℝ) ^ v.length * (1 / 2 : ℝ) ^ (k + 1) := by
  have hc : (conditional (L k) v : ℝ) ≤
      (2 : ℝ) ^ v.length * (FiniteClopen.mass (L k) : ℝ) := by
    exact_mod_cast conditional_le (L k) v
  have hm : (FiniteClopen.mass (L k) : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * (k + 1)) := by
    have h := (Rat.cast_le (K := ℝ)).mpr (hmass k)
    norm_num only [Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
    exact h
  have hb := hc.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  calc
    (term L v k : ℝ) = (2 : ℝ) ^ (k + 1) * (conditional (L k) v : ℝ) := by
      simp [term, weight]
    _ ≤ (2 : ℝ) ^ (k + 1) *
        ((2 : ℝ) ^ v.length * (1 / 2 : ℝ) ^ (2 * (k + 1))) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (2 : ℝ) ^ v.length *
        ((2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1)) *
          (1 / 2 : ℝ) ^ (k + 1) := by
      rw [two_mul, pow_add]
      ring
    _ = _ := by rw [two_mul_half_pow, mul_one]

theorem summable_term (v : List Bool) : Summable (fun k => (term L v k : ℝ)) :=
  Summable.of_nonneg_of_le
    (fun k => Rat.cast_nonneg.mpr (term_nonneg L v k))
    (term_le L hmass v) (summable_geometric_weight.mul_left ((2 : ℝ) ^ v.length))

omit hmass in
theorem raw_nonneg (v : List Bool) : 0 ≤ raw L v :=
  tsum_nonneg fun k => Rat.cast_nonneg.mpr (term_nonneg L v k)

theorem raw_le (v : List Bool) : raw L v ≤ (2 : ℝ) ^ v.length := by
  calc
    raw L v ≤ ∑' k, (2 : ℝ) ^ v.length * (1 / 2 : ℝ) ^ (k + 1) :=
      (summable_term L hmass v).tsum_le_tsum (term_le L hmass v)
        (summable_geometric_weight.mul_left ((2 : ℝ) ^ v.length))
    _ = (2 : ℝ) ^ v.length := by rw [tsum_mul_left, tsum_geometric_weight, mul_one]

theorem raw_nil_le_one : raw L [] ≤ 1 := by simpa using raw_le L hmass []

theorem raw_fair (v : List Bool) :
    raw L (v ++ [false]) + raw L (v ++ [true]) = 2 * raw L v := by
  unfold raw
  rw [← Summable.tsum_add (summable_term L hmass _) (summable_term L hmass _)]
  calc
    (∑' k, ((term L (v ++ [false]) k : ℝ) + (term L (v ++ [true]) k : ℝ))) =
        ∑' k, 2 * (term L v k : ℝ) := by
      apply tsum_congr
      intro k
      exact_mod_cast term_fair L v k
    _ = _ := tsum_mul_left

/-- The omitted terms have a dyadic bound depending only on word length. -/
theorem tail_le (v : List Bool) (N : ℕ) :
    (∑' k, (term L v (k + N) : ℝ)) ≤
      (2 : ℝ) ^ v.length * (1 / 2 : ℝ) ^ N := by
  have hs := (summable_term L hmass v).comp_injective
    (fun i j (h : i + N = j + N) => Nat.add_right_cancel h)
  have hg := (summable_geometric_weight.mul_left ((2 : ℝ) ^ v.length)).comp_injective
    (fun i j (h : i + N = j + N) => Nat.add_right_cancel h)
  calc
    (∑' k, (term L v (k + N) : ℝ)) ≤
        ∑' k, (2 : ℝ) ^ v.length * (1 / 2 : ℝ) ^ (k + N + 1) :=
      hs.tsum_le_tsum (fun k => term_le L hmass v (k + N)) hg
    _ = _ := by rw [tsum_mul_left, tsum_geometric_weight_tail]

theorem truncation (v : List Bool) (N : ℕ) :
    0 ≤ raw L v - (partialSum L v N : ℝ) ∧
      raw L v - (partialSum L v N : ℝ) ≤
        (2 : ℝ) ^ v.length * (1 / 2 : ℝ) ^ N := by
  have hs := (summable_term L hmass v).sum_add_tsum_nat_add N
  have hp : (partialSum L v N : ℝ) = ∑ k ∈ Finset.range N, (term L v k : ℝ) := by
    simp [partialSum_eq_sum]
  rw [← hp] at hs
  change (partialSum L v N : ℝ) + _ = raw L v at hs
  have h0 : 0 ≤ ∑' k, (term L v (k + N) : ℝ) :=
    tsum_nonneg fun k => Rat.cast_nonneg.mpr (term_nonneg L v (k + N))
  have h1 := tail_le L hmass v N
  constructor <;> linarith

/-- The constant reserve normalizes the initial value while preserving every gain. -/
noncomputable def capital : CapitalProcess where
  value v := raw L v + (1 - raw L [])
  initial := by ring
  nonneg v := add_nonneg (raw_nonneg L v) (sub_nonneg.mpr (raw_nil_le_one L hmass))
  fair v := by
    have hf := raw_fair L hmass v
    linarith

theorem term_le_capital (v : List Bool) (k : ℕ) :
    (term L v k : ℝ) ≤ (capital L hmass).value v := by
  have ht : (term L v k : ℝ) ≤ raw L v :=
    (summable_term L hmass v).le_tsum k
      (fun j _ => Rat.cast_nonneg.mpr (term_nonneg L v j))
  have hr := raw_nil_le_one L hmass
  change _ ≤ raw L v + (1 - raw L [])
  linarith

omit hmass in
/-- Finite rational approximations of the normalized capital. -/
def approximation (v : List Bool) (n : ℕ) : ℚ :=
  partialSum L v (v.length + n + 1) + 1 - partialSum L [] (v.length + n + 1)

theorem approximation_error (v : List Bool) (n : ℕ) :
    |(approximation L v n : ℝ) - (capital L hmass).value v| ≤ (1 / 2 : ℝ) ^ n := by
  change |(approximation L v n : ℝ) - (raw L v + (1 - raw L []))| ≤ _
  have hv := truncation L hmass v (v.length + n + 1)
  have h0 := truncation L hmass [] (v.length + n + 1)
  have he : (2 : ℝ) ^ v.length * (1 / 2 : ℝ) ^ (v.length + n + 1) =
      (1 / 2 : ℝ) ^ (n + 1) := by
    rw [show v.length + n + 1 = v.length + (n + 1) by omega, pow_add]
    rw [← mul_assoc, two_mul_half_pow, one_mul]
  rw [he] at hv
  simp only [List.length_nil, pow_zero, one_mul] at h0
  have hp : (1 : ℝ) ≤ 2 ^ v.length := one_le_pow₀ (by norm_num)
  have h0' : raw L [] - (partialSum L [] (v.length + n + 1) : ℝ) ≤
      (1 / 2 : ℝ) ^ (n + 1) := by
    apply h0.2.trans
    rw [← he]
    exact le_mul_of_one_le_left (by positivity) hp
  have he' : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n := by
    rw [pow_succ]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
  rw [abs_le]
  simp only [approximation, Rat.cast_sub, Rat.cast_add, Rat.cast_one]
  constructor <;> linarith

variable {A : Oracle} (hL : ComputableIn {oracleFunction A} L)

include hL

omit hmass in
theorem term_computableIn : ComputableIn₂ {oracleFunction A} (term L) := by
  have hl : ComputableIn {oracleFunction A}
      (fun p : List Bool × ℕ => L p.2) :=
    RelativeComputable.comp (f := L) (g := fun p : List Bool × ℕ => p.2)
      hL ComputableIn.snd
  have hc : ComputableIn {oracleFunction A}
      (fun p : List Bool × ℕ => conditional (L p.2) p.1) :=
    RelativeComputable.comp₂ (f := conditional)
      (g := fun p : List Bool × ℕ => L p.2)
      (h := fun p : List Bool × ℕ => p.1)
      conditional_computable.computableIn hl ComputableIn.fst
  have hw : ComputableIn {oracleFunction A}
      (fun p : List Bool × ℕ => weight p.2) :=
    RelativeComputable.comp (f := weight) (g := fun p : List Bool × ℕ => p.2)
      primrec_weight.computableIn ComputableIn.snd
  exact RelativeComputable.comp₂ (f := fun a b : ℚ => a * b)
    (g := fun p : List Bool × ℕ => weight p.2)
    (h := fun p : List Bool × ℕ => conditional (L p.2) p.1)
    primrec_rat_mul.computableIn₂ hw hc

omit hmass in
theorem partialSum_computableIn : ComputableIn₂ {oracleFunction A} (partialSum L) :=
  EffectiveClosedCodes.computableIn_boundedSum (term_computableIn L hL)

omit hmass in
theorem approximation_computableIn : ComputableIn₂ {oracleFunction A} (approximation L) := by
  have hn : Primrec (fun p : List Bool × ℕ => p.1.length + p.2 + 1) :=
    Primrec.succ.comp (Primrec.nat_add.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd)
  have hv : ComputableIn {oracleFunction A} (fun p : List Bool × ℕ =>
      partialSum L p.1 (p.1.length + p.2 + 1)) :=
    RelativeComputable.comp₂ (f := partialSum L)
      (g := fun p : List Bool × ℕ => p.1)
      (h := fun p : List Bool × ℕ => p.1.length + p.2 + 1)
      (partialSum_computableIn L hL) ComputableIn.fst hn.computableIn
  have h0 : ComputableIn {oracleFunction A} (fun p : List Bool × ℕ =>
      partialSum L [] (p.1.length + p.2 + 1)) :=
    RelativeComputable.comp₂ (f := partialSum L)
      (g := fun _ : List Bool × ℕ => ([] : List Bool))
      (h := fun p : List Bool × ℕ => p.1.length + p.2 + 1)
      (partialSum_computableIn L hL) (ComputableIn.const []) hn.computableIn
  have ha : ComputableIn {oracleFunction A} (fun p : List Bool × ℕ =>
      partialSum L p.1 (p.1.length + p.2 + 1) + 1) :=
    RelativeComputable.comp₂ (f := fun a b : ℚ => a + b)
      (g := fun p : List Bool × ℕ => partialSum L p.1 (p.1.length + p.2 + 1))
      (h := fun _ : List Bool × ℕ => (1 : ℚ))
      primrec_rat_add.computableIn₂ hv (ComputableIn.const 1)
  exact RelativeComputable.comp₂ (f := fun a b : ℚ => a - b)
    (g := fun p : List Bool × ℕ => partialSum L p.1 (p.1.length + p.2 + 1) + 1)
    (h := fun p : List Bool × ℕ => partialSum L [] (p.1.length + p.2 + 1))
    primrec_rat_sub.computableIn₂ ha h0

theorem computable_capital : ComputableRealCapitalIn A (capital L hmass).value :=
  ⟨approximation L, approximation_computableIn L hL, approximation_error L hmass⟩

omit hL in
/-- Every hit of the `k`th clopen eventually pays its full reward. -/
theorem capital_at_hit {X : Cantor} {k : ℕ} (hX : X ∈ FiniteClopen.event (L k)) :
    ∃ n, (2 : ℝ) ^ (k + 1) ≤ (capital L hmass).value (ScanRule.inputPrefix X n) := by
  obtain ⟨N, hN⟩ := eventually_conditional_eq_one hX
  refine ⟨N, ?_⟩
  have h := term_le_capital L hmass (ScanRule.inputPrefix X N) k
  simpa [term, weight, hN N le_rfl] using h

omit hL in
/-- Arbitrarily high clopen hits force unbounded capital. -/
theorem capital_succeeds_of_hits {X : Cantor}
    (hhit : ∀ K, ∃ k, K ≤ k ∧ X ∈ FiniteClopen.event (L k)) :
    ∀ B : ℝ, ∃ n, B < (capital L hmass).value (ScanRule.inputPrefix X n) := by
  intro B
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
  obtain ⟨k, hk, hX⟩ := hhit K
  obtain ⟨n, hn⟩ := capital_at_hit L hmass hX
  exact ⟨n, (hK.trans_le (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (by omega : K ≤ k + 1))).trans_le hn⟩

/-- A uniformly oracle-computable rapidly shrinking sequence of clopens cannot
contain an oracle-computably-random sequence at arbitrarily high indices. -/
theorem not_computablyRandom_of_clopen_hits {X : Cantor}
    (hhit : ∀ K, ∃ k, K ≤ k ∧ X ∈ FiniteClopen.event (L k)) :
    ¬ ComputablyRandomRelative A X := by
  intro hX
  exact hX (capital L hmass) (computable_capital L hmass hL)
    (capital_succeeds_of_hits L hmass hhit)

end Klr.ClopenSeries
