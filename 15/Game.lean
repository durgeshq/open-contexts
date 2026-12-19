module

public import Cycle
public import Dimension

@[expose] public section

/-! One score for the stochastic and quantum realizations. Column i of the
    cycle is tested with questions i and i-1 (with a shift when i = 0).
    We write m = n + 1. Only the first m indices are used. -/
noncomputable section
open MeasureTheory
namespace CycleWitness
variable {D Ω : Type*} [Fintype D] [MeasurableSpace Ω]

abbrev Table (D : Type*) := ℕ → D → ℕ → D → ℝ

def second (n : ℕ) : ℕ → ℕ
  | 0 => n
  | j+1 => j

def target (σ : Equiv.Perm D) : ℕ → Equiv.Perm D
  | 0 => σ
  | _+1 => Equiv.refl D

def block (p : Table D) (σ : Equiv.Perm D) (n i : ℕ) :=
  ∑ a, (p i a i a + p i a (second n i) (target σ i a))

def score (p : Table D) (σ : Equiv.Perm D) (n : ℕ) :=
  (block p σ n 0 + ∑ i ∈ Finset.range n, block p σ n (i+1)) /
    (2 * ((n:ℝ)+1) * Fintype.card D)

def observed (M : Data D Ω) : Table D :=
  fun i a y b => ∫ v, M.response y b v ∂M.out i a

lemma resp_int (M : Data D Ω) (i : ℕ) (a : D) (y : ℕ) (b : D) :
    Integrable (M.response y b) (M.out i a) :=
  integrable_of_le_of_le (M.meas y b).aestronglyMeasurable
    (.of_forall fun v => (M.prob y b v).1) (.of_forall fun v => (M.prob y b v).2)
    (integrable_const (0:ℝ)) (integrable_const (1:ℝ))

lemma block_cost (M : Data D Ω) (σ : Equiv.Perm D) (n i : ℕ) :
    cost M σ n i = 2 * Fintype.card D - block (observed M) σ n i := by
  have h (a) : pairLoss M σ n i a = fun v =>
      2 - (M.response i a v + M.response (second n i) (target σ i a) v) := by
    funext v
    cases i <;> simp [pairLoss, second, target, err] <;> ring
  have h' (a) : (∫ v, pairLoss M σ n i a v ∂M.out i a) =
      2 - (observed M i a i a + observed M i a (second n i) (target σ i a)) := by
    have hsum : Integrable (fun v => M.response i a v +
        M.response (second n i) (target σ i a) v) (M.out i a) :=
      (resp_int M i a i a).add (resp_int M i a (second n i) (target σ i a))
    simp only [h]
    rw [integral_sub (integrable_const (2:ℝ)) hsum,
        integral_add (resp_int M i a _ _) (resp_int M i a _ _)]
    simp [observed]
  unfold cost block
  simp_rw [h']
  rw [Finset.sum_sub_distrib]
  simp [mul_comm]

variable [Nonempty D]

theorem score_eq (M : Data D Ω) (σ : Equiv.Perm D) (n : ℕ) :
    score (observed M) σ n = win M σ n := by
  have hd : 0 < (Fintype.card D:ℝ) := by exact_mod_cast Fintype.card_pos
  unfold win score
  simp_rw [block_cost M σ]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  ring

theorem nc_limit (M : Data D Ω) (σ : Equiv.Perm D) (hf : ∀ a, σ a ≠ a) (n : ℕ) :
    score (observed M) σ n ≤ 1 - 1 / (2 * ((n:ℝ)+1)) := by
  rw [score_eq]
  exact cyclic_bound M σ hf n

def quantum {k : ℕ} (ρ E : ℕ → D → Mat k) : Table D :=
  fun i a y b => born (ρ i a) (E y b)

theorem dimension_limit {k : ℕ} (ρ E : ℕ → D → Mat k) (σ : Equiv.Perm D) (n : ℕ)
    (states : ∀ i, i ≤ n → ∀ a, State (ρ i a)) (obs : ∀ i, i ≤ n → Povm (E i)) :
    score (quantum ρ E) σ n ≤ (k:ℝ) / Fintype.card D := by
  have hd : 0 < (Fintype.card D:ℝ) := by exact_mod_cast Fintype.card_pos
  have h (i : ℕ) (hi : i ≤ n) : block (quantum ρ E) σ n i ≤ 2 * k := by
    have hy : second n i ≤ n := by cases i <;> simp [second]; omega
    unfold block quantum
    rw [Finset.sum_add_distrib, two_mul]
    exact add_le_add
      (edge_bound (ρ i) (E i) (states i hi) (obs i hi) (Equiv.refl D))
      (edge_bound (ρ i) (E (second n i)) (states i hi) (obs _ hy) (target σ i))
  have hs := Finset.sum_le_sum (s := Finset.range n) (fun i hi =>
    h (i+1) (Finset.mem_range.mp hi))
  unfold score
  apply le_trans (div_le_div_of_nonneg_right (add_le_add (h 0 (Nat.zero_le _)) hs)
    (by positivity))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  apply le_of_eq
  field_simp
  ring

theorem equal_blocks (p : Table D) (σ : Equiv.Perm D) (n : ℕ) (v : ℝ)
    (h : ∀ i, i ≤ n → block p σ n i = 2 * Fintype.card D * v) :
    score p σ n = v := by
  have hd : 0 < (Fintype.card D:ℝ) := by exact_mod_cast Fintype.card_pos
  unfold score
  rw [h 0 (Nat.zero_le _), Finset.sum_congr rfl
    (fun i hi => h (i+1) (Finset.mem_range.mp hi)),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  ring

#print axioms nc_limit
#print axioms dimension_limit
end CycleWitness
