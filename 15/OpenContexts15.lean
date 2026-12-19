module

public import Construction

@[expose] public section

/-! A dimension-d witness for the fixed-list deletion test of Problem 15.
    The model of the reduced scenario keeps the input and effect lists. -/
noncomputable section
open Matrix
namespace CycleWitness
open Fourier
universe u v

def last (d : ℕ) := settings d - 1
def limit (d : ℕ) := 1 - 1 / (2 * (settings d:ℝ))
def value {d : ℕ} (hd : 2 ≤ d) (p : Table (Fin d)) := score p (previous hd) (last d)

/-- A fixed input, unitary gates with identical uniform mixtures as maps
    on all matrices, and projective measurements, producing p. -/
def Realized (d n : ℕ) (p : Table (Fin d)) : Prop :=
  ∃ (ρ : Mat d) (U E : ℕ → Fin d → Mat d),
    State ρ ∧
    (∀ i a, (U i a)ᴴ * U i a = 1 ∧ U i a * (U i a)ᴴ = 1) ∧
    (∀ i (A : Mat d),
      (d:ℂ)⁻¹ • (∑ a, U i a * A * (U i a)ᴴ) =
      (d:ℂ)⁻¹ • (∑ a, U 0 a * A * (U 0 a)ᴴ)) ∧
    (∀ y, Povm (E y)) ∧ (∀ y b, E y b * E y b = E y b) ∧
    p = quantum (fun i a => U i a * ρ * (U i a)ᴴ) E ∧ Stochastic p n

theorem realization {d : ℕ} (hd : 0 < d) (n : ℕ) : Realized d n (experiment d n) := by
  obtain ⟨h, _, e, pr⟩ := valid hd n
  exact ⟨proj d 0, fun i a => gate d (label n i a), effects d n, h, gates d n,
    fun i A => (common_channel hd n i A).trans (common_channel hd n 0 A).symm, e, pr,
    rfl, stochastic hd n⟩

/-- The bound, its attainment, the exclusion of all lower dimensions,
    the violating realization and the model after deleting the identities.
    For the lower bound on dimension we even allow arbitrary output states. -/
theorem witness (d : ℕ) (hd : 2 ≤ d) :
    (∀ {A : Type u} {B : Type v} [MeasurableSpace A] [MeasurableSpace B]
      (M : Model A B d (last d)), value hd (observed (reduce M)) ≤ limit d) ∧
    value hd (observed (reduce (writer d (last d)))) = limit d ∧
    (∀ k : ℕ, k < d → ∀ ρ E : ℕ → Fin d → Mat k,
      (∀ i, i ≤ last d → ∀ a, State (ρ i a)) →
      (∀ y, y ≤ last d → Povm (E y)) → value hd (quantum ρ E) ≤ limit d) ∧
    Realized d (last d) (experiment d (last d)) ∧
    limit d < value hd (experiment d (last d)) ∧
    (∀ p : Table (Fin d), Stochastic p (last d) → ReducedModel p (last d)) := by
  have : NeZero d := ⟨by omega⟩
  have hm := (settings_spec d).1
  have hl : 1 ≤ last d := by unfold last; omega
  have he : (last d:ℝ) + 1 = settings d := by
    exact_mod_cast (show last d + 1 = settings d by unfold last; omega)
  have z : 0 < d := by omega
  refine ⟨?_, ?_, ?_, realization z _, ?_, fun p hp => deletion p _ hp⟩
  · intro A B _ _ M
    unfold value limit
    rw [← he]
    exact nc_limit (reduce M) _ (free hd) _
  · unfold value limit
    rw [← he]
    exact attained z _ (free hd) _
  · intro k hk ρ E hρ hE
    have h := dimension_limit ρ E (previous hd) (last d) hρ hE
    rw [Fintype.card_fin] at h
    exact h.trans ((threshold d hd).1 k hk)
  · unfold value
    rw [quantum_score hd hl, he]
    exact (threshold d hd).2

#print axioms realization
#print axioms witness
end CycleWitness
