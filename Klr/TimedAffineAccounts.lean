module

public import Klr.TimedAffineCapital
public import Klr.SplittingReserve
public import Klr.EffectiveClosedCodes

/-!
# Small rational accounts from bounded affine programs

Account `k` contains all descriptions of length at most `k` whose output rank
lies between `4*k` and `4*k+3`. Its initial cost is small enough for the
already proved finite reserve construction. Thus no infinite sum of capital
functions is needed in the eventual relative gambler.
-/

@[expose] public section

namespace Klr.TimedAffineAccounts

open SparseSearch RationalComputability _root_.Klr.Computability

local instance : Encodable ℚ := (inferInstance : Primcodable ℚ).toEncodable

def programs : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => programs k ++ words (k + 1)

theorem mem_programs (p : List Bool) (k : ℕ) : p ∈ programs k ↔ p.length ≤ k := by
  induction k with
  | zero => simp [programs]
  | succ k ih => simp only [programs, List.mem_append, ih, mem_words_iff]; omega

theorem programs_length_le (k : ℕ) : (programs k).length ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => simp [programs]
  | succ k ih =>
    simp only [programs, List.length_append, PoolAdvice.length_words]
    rw [pow_succ (2 : ℕ) (k + 1)]
    omega

theorem computable_programs : Computable programs := by
  have hn : Computable (fun p : ℕ × (ℕ × List (List Bool)) => p.2.1 + 1) :=
    Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd)
  have hs := Computable.list_append.comp (Computable.snd.comp Computable.snd)
    (computable_words.comp hn)
  apply (Computable.nat_rec Computable.id (Computable.const [[]]) hs.to₂).of_eq
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simpa only [id_eq, Nat.rec_add_one, programs] using
      (congrArg (fun l => l ++ words (k + 1)) ih)

theorem sum_map_nonneg {α : Type*} (l : List α) (f : α → ℚ)
    (hf : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (hf a (by simp)) (ih (fun b hb => hf b (by simp [hb])))

theorem sum_map_le {α : Type*} (l : List α) (f : α → ℚ) (b : ℚ)
    (hf : ∀ a ∈ l, f a ≤ b) : (l.map f).sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hi := ih (fun c hc => hf c (by simp [hc]))
    have ha := hf a (by simp)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem term_le_sum_map {α : Type*} (l : List α) (f : α → ℚ)
    (hf : ∀ a ∈ l, 0 ≤ f a) {a : α} (ha : a ∈ l) : f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.mem_cons] at ha
    simp only [List.map_cons, List.sum_cons]
    rcases ha with rfl | ha
    · have h := sum_map_nonneg l f (fun c hc => hf c (by simp [hc]))
      linarith
    · have hi := ih (fun c hc => hf c (by simp [hc])) ha
      have hb := hf b (by simp)
      linarith

theorem sum_map_fair {α : Type*} (l : List α) (f : α → List Bool → ℚ)
    (hf : ∀ a v, f a (v ++ [false]) + f a (v ++ [true]) = 2 * f a v)
    (v : List Bool) :
    (l.map (fun a => f a (v ++ [false]))).sum +
        (l.map (fun a => f a (v ++ [true]))).sum =
      2 * (l.map (fun a => f a v)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [hf a v]

def rankValue (r t k : ℕ) (v : List Bool) : ℚ :=
  ((programs k).map fun p => TimedAffineCapital.account r t p v).sum

theorem rankValue_nonneg (r t k : ℕ) (v : List Bool) : 0 ≤ rankValue r t k v :=
  sum_map_nonneg _ _ (fun _ _ => TimedAffineCapital.account_nonneg _ _ _ _)

theorem rankValue_fair (r t k : ℕ) (v : List Bool) :
    rankValue r t k (v ++ [false]) + rankValue r t k (v ++ [true]) =
      2 * rankValue r t k v :=
  sum_map_fair _ _ (fun _ _ => TimedAffineCapital.account_fair _ _ _ _) _

theorem rankValue_initial_le (r t k : ℕ) :
    rankValue r t k [] ≤ (2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ r := by
  have hs := sum_map_le (programs k) (fun p => TimedAffineCapital.account r t p [])
    ((1 / 2 : ℚ) ^ r) (fun _ _ => TimedAffineCapital.account_initial_le _ _ _)
  have hl : ((programs k).length : ℚ) ≤ (2 : ℚ) ^ (k + 1) := by
    exact_mod_cast programs_length_le k
  exact hs.trans (mul_le_mul_of_nonneg_right hl (by positivity))

def value (g : ℕ → ℕ) (k : ℕ) (v : List Bool) : ℚ :=
  ((List.range 4).map fun j => rankValue (4 * k + j) (g (4 * k + j)) k v).sum / 32

theorem value_nonneg (g : ℕ → ℕ) (k : ℕ) (v : List Bool) : 0 ≤ value g k v :=
  div_nonneg (sum_map_nonneg _ _ (fun _ _ => rankValue_nonneg _ _ _ _)) (by norm_num)

theorem value_fair (g : ℕ → ℕ) (k : ℕ) (v : List Bool) :
    value g k (v ++ [false]) + value g k (v ++ [true]) = 2 * value g k v := by
  have hf := sum_map_fair (List.range 4)
    (fun j v => rankValue (4 * k + j) (g (4 * k + j)) k v)
    (fun _ _ => rankValue_fair _ _ _ _) v
  unfold value
  linarith

theorem value_initial_le (g : ℕ → ℕ) (k : ℕ) :
    value g k [] ≤ (1 / 2 : ℚ) ^ (2 * k + 2) := by
  have hs := sum_map_le (List.range 4)
    (fun j => rankValue (4 * k + j) (g (4 * k + j)) k [])
    ((2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (4 * k)) (by
      intro j hj
      apply (rankValue_initial_le _ _ _).trans
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num : (0 : ℚ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℚ) ≤ 1) (Nat.le_add_right _ _)) (by positivity))
  have hcancel : (2 : ℚ) ^ k * (1 / 2 : ℚ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  have he : (4 * ((2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (4 * k))) / 32 =
      (1 / 2 : ℚ) ^ (3 * k + 2) := by
    rw [show 4 * k = k + 3 * k by omega, pow_add (1 / 2 : ℚ) k (3 * k), pow_succ (2 : ℚ) k,
      pow_add (1 / 2 : ℚ) (3 * k) 2]
    calc
      _ = ((2 : ℚ) ^ k * (1 / 2 : ℚ) ^ k) * (1 / 2 : ℚ) ^ (3 * k) / 4 := by ring
      _ = _ := by rw [hcancel]; ring
  have hp : (1 / 2 : ℚ) ^ (3 * k + 2) ≤ (1 / 2 : ℚ) ^ (2 * k + 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc
    value g k [] ≤ (4 * ((2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (4 * k))) / 32 :=
      div_le_div_of_nonneg_right (by simpa using hs) (by norm_num : (0 : ℚ) ≤ 32)
    _ = (1 / 2 : ℚ) ^ (3 * k + 2) := he
    _ ≤ (1 / 2 : ℚ) ^ (2 * k + 2) := hp

def family (g : ℕ → ℕ) : Splitting.SmallMartingales where
  value := value g
  nonneg := value_nonneg g
  fair := value_fair g
  initial_le := value_initial_le g

theorem value_ge_of_description (g : ℕ → ℕ) {p : List Bool} {c : AffineCode.Data}
    (hrun : FiniteStageCandidate.boundedRun p (g (AffineCode.rank c)) = some c)
    (hc : AffineCode.valid c = true) (hp : 4 * p.length ≤ AffineCode.rank c)
    {X : Cantor} (hX : X ∈ AffineCode.event c) {n : ℕ} (hn : AffineCode.width c ≤ n) :
    (1 / 32 : ℚ) ≤ value g (AffineCode.rank c / 4) (ScanRule.inputPrefix X n) := by
  let r := AffineCode.rank c
  let k := r / 4
  let j := r % 4
  have hr : 4 * k + j = r := by dsimp [k, j]; omega
  have hj : j ∈ List.range 4 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hpk : p ∈ programs k := (mem_programs _ _).mpr (by dsimp [k, r]; omega)
  have ha : TimedAffineCapital.account r (g r) p (ScanRule.inputPrefix X n) = 1 :=
    TimedAffineCapital.account_eq_one hrun hc rfl hX hn
  have hterm := term_le_sum_map (programs k)
    (fun p => TimedAffineCapital.account r (g r) p (ScanRule.inputPrefix X n))
    (fun _ _ => TimedAffineCapital.account_nonneg _ _ _ _) hpk
  have hgroup := term_le_sum_map (List.range 4)
    (fun j => rankValue (4 * k + j) (g (4 * k + j)) k (ScanRule.inputPrefix X n))
    (fun _ _ => rankValue_nonneg _ _ _ _) hj
  rw [hr] at hgroup
  rw [ha] at hterm
  change (1 / 32 : ℚ) ≤
    ((List.range 4).map fun j => rankValue (4 * k + j) (g (4 * k + j)) k
      (ScanRule.inputPrefix X n)).sum / 32
  change 1 ≤ rankValue r (g r) k (ScanRule.inputPrefix X n) at hterm
  linarith

end Klr.TimedAffineAccounts
