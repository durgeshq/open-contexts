module

public import Channels

@[expose] public section

/-! With one Hilbert space dimension, one classical state suffices.
    The scalar at the single matrix entry preserves linear identities. -/
noncomputable section
open Matrix
open scoped ComplexOrder
namespace CycleWitness.OneDimension

theorem scalar (A : Mat 1) : A = A.trace • (1 : Mat 1) := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  simp [hi, hj, trace_fin_one]

theorem state {ρ : Mat 1} (h : State ρ) : ρ = 1 := by
  rw [scalar ρ, h.2, one_smul]

theorem channel {T : Mat 1 → Mat 1} (h : Channel T) (A : Mat 1) : T A = A := by
  rw [scalar (T A), h.trace]
  exact (scalar A).symm

/-- For any finite lists, the hidden state stays fixed. Only the readout
    probabilities depend on the experiment. -/
theorem classical {X T Y B : Type*} [Fintype B]
    (ρ : X → Mat 1) (U : T → Mat 1 → Mat 1) (E : Y → B → Mat 1)
    (hρ : ∀ x, State (ρ x)) (hU : ∀ t, Channel (U t)) (hE : ∀ y, Povm (E y)) :
    (∀ x, ρ x = 1) ∧ (∀ t A, U t A = A) ∧
    (∀ y, (∀ b, 0 ≤ (E y b).trace.re) ∧ ∑ b, (E y b).trace.re = 1) ∧
    ∀ x t y b, born (U t (ρ x)) (E y b) = (E y b).trace.re := by
  refine ⟨fun x => state (hρ x), fun t => channel (hU t), ?_, ?_⟩
  · intro y
    constructor
    · intro b
      rw [trace_fin_one]
      exact (Complex.nonneg_iff.mp (((hE y).1 b).diag_nonneg (i := 0))).1
    · rw [← Complex.re_sum, ← Matrix.trace_sum, (hE y).2]
      simp
  · intro x t y b
    simp only [born, channel (hU t), state (hρ x), Matrix.mul_one]

/-- Apply this to preparations, to effects, or to channels evaluated on 1.
    A linear identity is a linear combination that vanishes. -/
theorem identities {I : Type*} [Fintype I] (c : I → ℝ) (A : I → Mat 1)
    (h : (∑ i, (c i : ℂ) • A i) = 0) :
    (∑ i, c i * (A i).trace.re) = 0 := by
  have t := congrArg (fun B : Mat 1 => B.trace.re) h
  simpa [Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum] using t

#print axioms classical
#print axioms identities
end CycleWitness.OneDimension
