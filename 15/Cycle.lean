module

public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Dimension-free cyclic bound for OpenContexts 15.
    Put m = n + 1. Only settings 0,...,n are used. Longer lists can be
    filled by repeating setting 0. D is the nonempty finite outcome alphabet.
    Ω is the unrestricted measurable space of output hidden states.
    Because the input is fixed, only the output law of each gate is needed. -/
noncomputable section
open MeasureTheory
namespace CycleWitness
variable {D Ω : Type*} [Fintype D] [MeasurableSpace Ω]

structure Data (D Ω : Type*) [Fintype D] [MeasurableSpace Ω] where
  out : ℕ → D → Measure Ω
  mass : ∀ i a, IsProbabilityMeasure (out i a)
  common : ∀ i, (∑ a, out i a) = ∑ a, out 0 a
  response : ℕ → D → Ω → ℝ
  meas : ∀ i a, Measurable (response i a)
  prob : ∀ i a v, 0 ≤ response i a v ∧ response i a v ≤ 1
  exclusive : ∀ i a b v, a ≠ b → response i a v + response i b v ≤ 1

attribute [instance] Data.mass
variable (M : Data D Ω) (shift : D → D)

def err (i : ℕ) (a : D) (v : Ω) := 1 - M.response i a v

lemma erange (i : ℕ) (a : D) (v : Ω) : 0 ≤ err M i a v ∧ err M i a v ≤ 1 := by
  unfold err
  obtain ⟨h,k⟩ := M.prob i a v
  constructor <;> linarith

lemma disagree (i : ℕ) (a b : D) (v : Ω) (hne : a ≠ b) :
    1 ≤ err M i a v + err M i b v := by
  unfold err
  linarith [M.exclusive i a b v hne]

/-- The two questions asked of a particular gate. Gate zero closes the cycle. -/
def pairLoss (n : ℕ) : ℕ → D → Ω → ℝ
  | 0, a, v => err M 0 a v + err M n (shift a) v
  | i+1, a, v => err M i a v + err M (i+1) a v

def path (n : ℕ) (a : ℕ → D) (v : Ω) :=
  err M 0 (a 0) v + ∑ i ∈ Finset.range n,
    (err M i (a (i+1)) v + err M (i+1) (a (i+1)) v)

/-- Unless one unit of loss has already accumulated, the last label must
    still agree with the first and the last error remains in the sum. -/
lemma path_bound (a : ℕ → D) (v : Ω) (n : ℕ) :
    1 ≤ path M n a v ∨ (a 0 = a n ∧ err M n (a n) v ≤ path M n a v) := by
  induction n with
  | zero => right; simp [path]
  | succ n ih =>
    have step : path M (n+1) a v = path M n a v + err M n (a (n+1)) v +
        err M (n+1) (a (n+1)) v := by
      unfold path
      rw [Finset.sum_range_succ]
      ring
    have h := (erange M n (a (n+1)) v).1
    have k := (erange M (n+1) (a (n+1)) v).1
    rcases ih with H | ⟨he,hle⟩
    · left; linarith
    · by_cases eq : a n = a (n+1)
      · right
        exact ⟨he.trans eq, by linarith [(erange M n (a n) v).1]⟩
      · left; linarith [disagree M n (a n) (a (n+1)) v eq]

lemma one_error (free : ∀ a, shift a ≠ a) (n : ℕ) (a : ℕ → D) (v : Ω) :
    1 ≤ pairLoss M shift n 0 (a 0) v +
      ∑ i ∈ Finset.range n, pairLoss M shift n (i+1) (a (i+1)) v := by
  have h : 1 ≤ path M n a v + err M n (shift (a 0)) v := by
    rcases path_bound M a v n with h | ⟨he,hle⟩
    · linarith [(erange M n (shift (a 0)) v).1]
    · have hn : a n ≠ shift (a 0) := by rw [← he]; exact (free _).symm
      linarith [disagree M n (a n) (shift (a 0)) v hn]
  unfold path at h
  simp only [pairLoss]
  linarith

variable [Nonempty D]

def least (n i : ℕ) (v : Ω) := ⨅ a : D, pairLoss M shift n i a v

lemma attains (n i : ℕ) (v : Ω) : ∃ a, least M shift n i v = pairLoss M shift n i a v := by
  obtain ⟨a,h⟩ := Finite.exists_min (fun a => pairLoss M shift n i a v)
  exact ⟨a, le_antisymm (ciInf_le (Set.finite_range _).bddBelow a) (le_ciInf h)⟩

lemma min_sum (free : ∀ a, shift a ≠ a) (n : ℕ) (v : Ω) :
    1 ≤ least M shift n 0 v + ∑ i ∈ Finset.range n, least M shift n (i+1) v := by
  choose a ha using fun i => attains M shift n i v
  simp_rw [ha]
  exact one_error M shift free n a v

section
omit [Nonempty D]

lemma ranges (n i : ℕ) (a : D) (v : Ω) :
    0 ≤ pairLoss M shift n i a v ∧ pairLoss M shift n i a v ≤ 2 := by
  cases i with
  | zero =>
    simp only [pairLoss]; constructor <;> linarith [erange M 0 a v, erange M n (shift a) v]
  | succ i =>
    simp only [pairLoss]; constructor <;> linarith [erange M i a v, erange M (i+1) a v]

lemma pair_meas (n i : ℕ) (a : D) : Measurable (pairLoss M shift n i a) := by
  have h (k b) : Measurable (err M k b) := measurable_const.sub (M.meas k b)
  cases i
  · exact (h _ _).add (h _ _)
  · exact (h _ _).add (h _ _)

lemma pair_int (n i : ℕ) (a : D) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable (pairLoss M shift n i a) μ :=
  integrable_of_le_of_le (pair_meas M shift n i a).aestronglyMeasurable
    (.of_forall fun v => (ranges M shift n i a v).1)
    (.of_forall fun v => (ranges M shift n i a v).2)
    (integrable_const (0:ℝ)) (integrable_const (2:ℝ))

end

lemma least_int (n i : ℕ) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable (least M shift n i) μ := by
  have hm : Measurable (least M shift n i) := .iInf (pair_meas M shift n i)
  have range (v) : 0 ≤ least M shift n i v ∧ least M shift n i v ≤ 2 := by
    obtain ⟨a,h⟩ := attains M shift n i v
    rw [h]; exact ranges M shift n i a v
  exact integrable_of_le_of_le hm.aestronglyMeasurable
    (.of_forall fun v => (range v).1) (.of_forall fun v => (range v).2)
    (integrable_const (0:ℝ)) (integrable_const (2:ℝ))

def base := ∑ a, M.out 0 a
def cost (n i : ℕ) := ∑ a, ∫ v, pairLoss M shift n i a v ∂M.out i a

lemma integrated (n i : ℕ) :
    (∫ v, least M shift n i v ∂base M) ≤ cost M shift n i := by
  unfold base cost
  rw [← M.common i, integral_finsetSum_measure
    (μ := M.out i) (fun a _ => least_int M shift n i _)]
  apply Finset.sum_le_sum
  intro a _
  exact integral_mono (least_int M shift n i _) (pair_int M shift n i a _)
    (fun v => ciInf_le (Set.finite_range (fun b => pairLoss M shift n i b v)).bddBelow a)

theorem total_cost (free : ∀ a, shift a ≠ a) (n : ℕ) :
    (Fintype.card D : ℝ) ≤ cost M shift n 0 +
        ∑ i ∈ Finset.range n, cost M shift n (i+1) := by
  have hi (i) : Integrable (least M shift n i) (base M) :=
    integrable_finsetSum_measure.mpr (fun a _ => least_int M shift n i _)
  have hs : Integrable (fun v => ∑ i ∈ Finset.range n, least M shift n (i+1) v) (base M) :=
    integrable_finsetSum _ (fun i _ => hi (i+1))
  have hone : Integrable (fun _ => (1:ℝ)) (base M) :=
    integrable_finsetSum_measure.mpr (fun _ _ => integrable_const _)
  have mass : (∫ _ : Ω, (1:ℝ) ∂base M) = Fintype.card D := by
    unfold base
    rw [integral_finsetSum_measure (μ := M.out 0) (fun _ _ => integrable_const _)]
    simp
  have h := integral_mono hone ((hi 0).add hs) (min_sum M shift free n)
  simp only [Pi.add_apply] at h
  rw [mass, integral_add (hi 0) hs, integral_finsetSum _ (fun i _ => hi (i+1))] at h
  exact h.trans (add_le_add (integrated M shift n 0)
    (Finset.sum_le_sum fun i _ => integrated M shift n (i+1)))

def win (n : ℕ) := 1 - (cost M shift n 0 + ∑ i ∈ Finset.range n, cost M shift n (i+1)) /
  (2 * ((n:ℝ)+1) * Fintype.card D)

theorem cyclic_bound (free : ∀ a, shift a ≠ a) (n : ℕ) :
    win M shift n ≤ 1 - 1 / (2 * ((n:ℝ)+1)) := by
  have hd : 0 < (Fintype.card D:ℝ) := by exact_mod_cast Fintype.card_pos
  unfold win
  apply sub_le_sub_left
  calc
    1 / (2 * ((n:ℝ)+1)) = (Fintype.card D:ℝ) / (2 * ((n:ℝ)+1) * Fintype.card D) := by
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (total_cost M shift free n) (by positivity)

#print axioms cyclic_bound
end CycleWitness
