module

public import Construction
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

/-! A direct translation of the quantum set in Problem 15 for the cycle.
    The list of preparations has one entry. A channel is a complex-linear,
    trace-preserving map positive on all finite matrix amplifications. -/
noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder Kronecker
namespace CycleWitness
variable {k n d : ℕ}

abbrev Joint (k r : ℕ) := Matrix (Fin k × Fin r) (Fin k × Fin r) ℂ

/-- Apply T to each system block, keeping the reference indices fixed. -/
def amplify (T : Mat k → Mat k) (r : ℕ) (R : Joint k r) : Joint k r :=
  Matrix.of fun i j => T (Matrix.of fun a b => R (a,i.2) (b,j.2)) i.1 j.1

structure Channel (T : Mat k → Mat k) : Prop where
  add : ∀ A B, T (A + B) = T A + T B
  scale : ∀ (c : ℂ) A, T (c • A) = c • T A
  trace : ∀ A, (T A).trace = A.trace
  positive : ∀ A, A.PosSemidef → (T A).PosSemidef
  complete : ∀ r (R : Joint k r), R.PosSemidef → (amplify T r R).PosSemidef

theorem unitary_channel (U : Mat k) (h : Uᴴ * U = 1) :
    Channel (fun A => U * A * Uᴴ) := by
  constructor
  · intro A B; rw [Matrix.mul_add, Matrix.add_mul]
  · intro c A; rw [Matrix.mul_smul, Matrix.smul_mul]
  · intro A; rw [trace_mul_cycle, h, one_mul]
  · intro A hA; exact hA.mul_mul_conjTranspose_same U
  · intro r R hR
    let V := U ⊗ₖ (1 : Mat r)
    have e : amplify (fun A => U * A * Uᴴ) r R = V * R * Vᴴ := by
      ext ⟨i,a⟩ ⟨j,b⟩
      simp only [V, amplify, Matrix.of_apply, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.kronecker_apply, Matrix.one_apply]
      simp [mul_ite, ite_mul]
    rw [e]
    exact hR.mul_mul_conjTranspose_same V

/-- The table belongs to the k-dimensional quantum set for this scenario.
    Only rows and columns indexed by 0,...,n occur in the experiment. -/
def InQ (k n : ℕ) (p : Table (Fin d)) : Prop :=
  Stochastic p n ∧
  ∃ (ρ : Mat k) (T : Fin (n+1) → Fin d → Mat k → Mat k)
      (E : Fin (n+1) → Fin d → Mat k),
    State ρ ∧ (∀ i a, Channel (T i a)) ∧ (∀ y, Povm (E y)) ∧
    (∀ i A, (d:ℂ)⁻¹ • (∑ a, T i a A) = (d:ℂ)⁻¹ • (∑ a, T 0 a A)) ∧
    ∀ (i : Fin (n+1)) a (y : Fin (n+1)) b,
      p i.val a y.val b = born (T i a ρ) (E y b)

theorem in_quantum_set (hd : 0 < d) (n : ℕ) : InQ d n (experiment d n) := by
  refine ⟨stochastic hd n, Fourier.proj d 0,
    fun i a => Fourier.channel d (label n i a), fun y => effects d n y,
    (valid hd n).1, ?_, fun y => (valid hd n).2.2.1 y, ?_, ?_⟩
  · intro i a
    exact unitary_channel _ (gates d n i a).1
  · intro i A
    exact (common_channel hd n i A).trans (common_channel hd n 0 A).symm
  · intro i a y b; rfl

theorem score_congr {p q : Table (Fin d)} (σ : Equiv.Perm (Fin d))
    (h : ∀ i, i ≤ n → ∀ a y, y ≤ n → ∀ b, p i a y b = q i a y b) :
    score p σ n = score q σ n := by
  have hb (i) (hi : i ≤ n) : block p σ n i = block q σ n i := by
    have hy : second n i ≤ n := by cases i <;> simp [second]; omega
    unfold block
    simp_rw [fun a => h i hi a i hi a, fun a => h i hi a (second n i) hy (target σ i a)]
  unfold score
  rw [hb 0 (Nat.zero_le _), Finset.sum_congr rfl (fun i hi => hb (i+1) (Finset.mem_range.mp hi))]

/-- The dimension estimate even permits separately chosen output states.
    This specializes it to the actual channels of an arbitrary table in Q_k. -/
theorem quantum_bound (hd : 2 ≤ d) (p : Table (Fin d)) (hp : InQ k n p) :
    score p (previous hd) n ≤ (k:ℝ)/d := by
  obtain ⟨_,ρ,T,E,hρ,hT,hE,_,h⟩ := hp
  have : NeZero d := ⟨by omega⟩
  let states := fun i a => T (index n i) a ρ
  let tests := fun y => E (index n y)
  have hq : score p (previous hd) n = score (quantum states tests) (previous hd) n := by
    apply score_congr
    intro i hi a y hy b
    simpa [states, tests, quantum, index, hi, hy] using h ⟨i,by omega⟩ a ⟨y,by omega⟩ b
  rw [hq]
  have hs (i : ℕ) (_ : i ≤ n) (a : Fin d) : State (states i a) :=
    ⟨(hT _ _).positive _ hρ.1, ((hT _ _).trace ρ).trans hρ.2⟩
  simpa using dimension_limit states tests (previous hd) n hs (fun y _ => hE _)

/-- With the channel identities removed, the register holds a list index
    and a label. Here we exhibit a probability law and actual Markov kernels,
    including their action on every possible input of the register. -/
abbrev Register (n d : ℕ) := Fin (n+1) × Fin d

def AfterDeletion (p : Table (Fin d)) (n : ℕ) : Prop :=
  ∃ (μ : Measure (Register n d))
    (T : Fin (n+1) → Fin d → Kernel (Register n d) (Register n d))
    (E : Fin (n+1) → Fin d → Register n d → ℝ),
    IsProbabilityMeasure μ ∧ (∀ i a, IsMarkovKernel (T i a)) ∧
    (∀ y b, Measurable (E y b)) ∧
    (∀ y v, (∀ b, 0 ≤ E y b v) ∧ ∑ b, E y b v = 1) ∧
    ∀ (i : Fin (n+1)) a (y : Fin (n+1)) b,
      p i.val a y.val b = ∫ v, E y b v ∂(T i a ∘ₘ μ)

theorem deletion_kernels (hd : 0 < d) (p : Table (Fin d)) (hp : Stochastic p n) :
    AfterDeletion p n := by
  obtain ⟨write,read,hread,h⟩ := deletion p n hp
  refine ⟨Measure.dirac (0,⟨0,hd⟩),
    fun i a => Kernel.deterministic (fun _ => write i a) measurable_const,
    fun y b v => read v y b, by infer_instance, fun _ _ => by infer_instance,
    fun _ _ => measurable_of_finite _, fun y v => hread v y, ?_⟩
  intro i a y b
  simpa [Measure.deterministic_comp_eq_map] using h i a y b

#print axioms unitary_channel
#print axioms in_quantum_set
#print axioms score_congr
#print axioms quantum_bound
#print axioms deletion_kernels
end CycleWitness
