module

public import Waves
public import ClassicalModels

@[expose] public section

/-! The cyclic shift, the actual gates and both kinds of questions.
    The natural number n is always the last index, so m = n+1. -/
noncomputable section
open Matrix
namespace CycleWitness
open Fourier
variable {d : ℕ}

def previous (hd : 2 ≤ d) : Equiv.Perm (Fin d) where
  toFun a := ⟨if a.val = 0 then d-1 else a.val-1, by split <;> omega⟩
  invFun a := ⟨if a.val+1 = d then 0 else a.val+1, by split <;> omega⟩
  left_inv a := by apply Fin.ext; simp only; split_ifs <;> omega
  right_inv a := by
    apply Fin.ext
    by_cases h : a.val+1 = d
    · simp [h]; omega
    · simp [h]

lemma free (hd : 2 ≤ d) (a : Fin d) : previous hd a ≠ a := by
  intro h
  have := congrArg Fin.val h
  simp only [previous, Equiv.coe_fn_mk] at this
  split at this <;> omega

def offset (n i : ℕ) := 1 / (4 * ((n:ℝ)+1)) + i / ((n:ℝ)+1)
def step (n : ℕ) := 1 / (2 * ((n:ℝ)+1))
def label (n i : ℕ) (a : Fin d) := (a.val:ℝ) + offset n i
def test (n i : ℕ) (a : Fin d) := (a.val:ℝ) + (offset n i + step n)
def outputs (d n i : ℕ) (a : Fin d) := channel d (label n i a) (proj d 0)
def effects (d n y : ℕ) (b : Fin d) := proj d (test n y b)
def experiment (d n : ℕ) := quantum (outputs d n) (effects d n)

theorem gates (d n i : ℕ) (a : Fin d) :
    (gate d (label n i a))ᴴ * gate d (label n i a) = 1 ∧
      gate d (label n i a) * (gate d (label n i a))ᴴ = 1 :=
  Fourier.unitary _ _

theorem common_channel (hd : 0 < d) (n i : ℕ) (A : Mat d) :
    (d:ℂ)⁻¹ • (∑ a : Fin d, channel d (label n i a) A) = diagonal (fun j => A j j) :=
  dephasing hd (offset n i) A

theorem valid (hd : 0 < d) (n : ℕ) :
    State (proj d 0) ∧ (∀ i a, State (outputs d n i a)) ∧
    (∀ y, Povm (effects d n y)) ∧
    (∀ y b, effects d n y b * effects d n y b = effects d n y b) := by
  refine ⟨input hd _, fun i a => ?_, fun y => measurement hd (offset n y + step n),
    fun y b => projective hd _⟩
  rw [outputs, output]; exact input hd _

lemma probability (d n i : ℕ) (a : Fin d) (y : ℕ) (b : Fin d) :
    experiment d n i a y b = (‖S d (label n i a - test n y b)‖ / d)^2 := by
  unfold experiment quantum outputs effects
  rw [output, overlap]

theorem stochastic (hd : 0 < d) (n : ℕ) : Stochastic (experiment d n) n := by
  intro i a y
  constructor
  · intro b; rw [probability]; exact sq_nonneg _
  · unfold experiment quantum born
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
        ((valid hd n).2.2.1 y).2, one_mul, ((valid hd n).2.1 i a).2]
    rfl

lemma offset_second (hd : 2 ≤ d) (n i : ℕ) (a : Fin d) :
    S d (label n i a - test n (second n i) (target (previous hd) i a)) =
      S d (step n) := by
  cases i with
  | zero =>
    simp only [label, test, second, target, previous, Equiv.coe_fn_mk]
    split
    next h =>
      rw [h, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_zero, Nat.cast_one]
      have e : (0:ℝ) + offset n 0 - (d-1 + (offset n n + step n)) + d = step n := by
        unfold offset step
        push_cast
        field_simp
        ring
      exact (S_period (by omega : 0 < d) _).symm.trans (congrArg (S d) e)
    next h =>
      rw [Nat.cast_sub (by omega : 1 ≤ a.val), Nat.cast_one]
      congr 1
      unfold offset step
      push_cast
      field_simp
      ring
  | succ i =>
    simp only [second, target, Equiv.refl_apply, label, test]
    congr 1
    unfold offset step
    push_cast
    field_simp
    ring

theorem successes (hd : 2 ≤ d) {n : ℕ} (hn : 1 ≤ n) (i : ℕ) (a : Fin d) :
    experiment d n i a i a = ratio d ((n:ℝ)+1) ∧
    experiment d n i a (second n i) (target (previous hd) i a) = ratio d ((n:ℝ)+1) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have r : (‖S d (step n)‖ / d)^2 = ratio d ((n:ℝ)+1) :=
    amplitude (by omega) (by linarith)
  have h : label n i a - test n i a = -step n := by unfold label test; ring
  rw [probability, probability, h, S_neg, Complex.norm_conj, offset_second]
  exact ⟨r, r⟩

theorem quantum_score (hd : 2 ≤ d) {n : ℕ} (hn : 1 ≤ n) :
    score (experiment d n) (previous hd) n = ratio d ((n:ℝ)+1) := by
  have : NeZero d := ⟨by omega⟩
  apply equal_blocks
  intro i _
  unfold block
  simp_rw [fun a => (successes hd hn i a).1, fun a => (successes hd hn i a).2]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

#print axioms common_channel
#print axioms valid
#print axioms stochastic
#print axioms successes
#print axioms quantum_score
end CycleWitness
