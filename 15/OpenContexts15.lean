module

public import OneDimension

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

/-- Conditions (i) and (ii), using explicit quantum channels for Q and
    stochastic kernels on the register after deletion. We prove (ii)
    for every table, without assuming a violation. -/
theorem solution (d : ℕ) (hd : 2 ≤ d) :
    (∀ {A : Type u} {B : Type v} [MeasurableSpace A] [MeasurableSpace B]
      (M : Model A B d (last d)), value hd (observed (reduce M)) ≤ limit d) ∧
    value hd (observed (reduce (writer d (last d)))) = limit d ∧
    (∃ p, InQ d (last d) p ∧ limit d < value hd p) ∧
    (∀ k : ℕ, k < d → ∀ p, InQ k (last d) p → value hd p ≤ limit d) ∧
    (∀ p : Table (Fin d), Stochastic p (last d) → AfterDeletion p (last d)) := by
  have h := witness.{u,v} d hd
  have pos : 0 < d := by omega
  refine ⟨h.1, h.2.1, ⟨experiment d (last d), in_quantum_set pos _, h.2.2.2.2.1⟩,
    ?_, fun p hp => deletion_kernels pos p hp⟩
  intro k hk p hp
  exact (quantum_bound hd p hp).trans ((threshold d hd).1 k hk)

/-- If one instead retains the common law of the composite preparations,
    the cycle inequality still applies, even after discarding the gates. -/
theorem retained_preparations {d : ℕ} (hd : 2 ≤ d)
    {B : Type*} [MeasurableSpace B] (M : Data (Fin d) B) :
    value hd (observed M) ≤ limit d := by
  have : NeZero d := ⟨by omega⟩
  have hm := (settings_spec d).1
  have he : (last d:ℝ) + 1 = settings d := by
    exact_mod_cast (show last d + 1 = settings d by unfold last; omega)
  unfold value limit
  rw [← he]
  exact nc_limit M _ (free hd) _

/-- The three-outcome example in the paper, with the shift 0 ↦ 2. -/
theorem qutrit :
    previous (d := 3) (by decide) 0 = 2 ∧ limit 3 = 3/4 ∧
    value (d := 3) (by decide) (experiment 3 (last 3)) =
      (4 + 2 * Real.sqrt 3) / 9 := by
  refine ⟨by decide, by norm_num [limit, settings], ?_⟩
  unfold value
  rw [quantum_score (by decide) (by decide)]
  have h : Real.sin (Real.pi / 12) ^ 2 = (2 - Real.sqrt 3) / 4 := by
    have hc := Real.cos_two_mul' (Real.pi/12)
    rw [show 2 * (Real.pi/12) = Real.pi/6 by ring, Real.cos_pi_div_six] at hc
    linarith [Real.sin_sq_add_cos_sq (Real.pi / 12)]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : 2 - Real.sqrt 3 ≠ 0 := by intro he; nlinarith
  norm_num [ratio, last, settings]
  rw [show Real.pi / 4 / 3 = Real.pi / 12 by ring, div_pow, mul_pow, h,
      div_pow, Real.sq_sqrt (by norm_num)]
  field_simp
  nlinarith

#print axioms solution
#print axioms retained_preparations
#print axioms qutrit

#print axioms realization
#print axioms witness
end CycleWitness
