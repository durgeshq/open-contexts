module

public import Kernels

@[expose] public section

/-! Classical devices with and without the channel identities. The input is
    fixed, so a state update can simply overwrite the register. -/
noncomputable section
open MeasureTheory
namespace CycleWitness
variable {d : ℕ}

theorem attained (hd : 0 < d) (σ : Equiv.Perm (Fin d)) (hf : ∀ a, σ a ≠ a) (n : ℕ) :
    score (observed (reduce (writer d n))) σ n = 1 - 1 / (2 * ((n:ℝ)+1)) := by
  have z : 0 < (d:ℝ) := by exact_mod_cast hd
  have init : block (observed (reduce (writer d n))) σ n 0 = d := by
    simp [block, target, writer_table, fun a => (hf a).symm]
  have rest (i) : block (observed (reduce (writer d n))) σ n (i+1) = (d:ℝ) * (1+1) := by
    simp [block, target, writer_table, mul_add]
  unfold score
  simp_rw [init, rest]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Fintype.card_fin]
  field_simp
  ring

/-- Probability tables on the finite experiment. The type Table may also
    hold rows outside the experiment. Those rows are never consulted. -/
def Stochastic (p : Table (Fin d)) (n : ℕ) : Prop :=
  ∀ (i : Fin (n+1)) (a : Fin d) (y : Fin (n+1)),
    (∀ b, 0 ≤ p i a y b) ∧ ∑ b, p i a y b = 1

/-- A finite classical register. Each transformation overwrites its
    contents. Responses depend only on the resulting state and setting.
    The readouts respect the only remaining identities, normalization. -/
def ReducedModel (p : Table (Fin d)) (n : ℕ) : Prop :=
  ∃ (write : Fin (n+1) → Fin d → Fin (n+1) × Fin d)
    (read : Fin (n+1) × Fin d → Fin (n+1) → Fin d → ℝ),
    (∀ v y, (∀ b, 0 ≤ read v y b) ∧ ∑ b, read v y b = 1) ∧
    ∀ i a y b, p i.val a y.val b = read (write i a) y b

theorem deletion (p : Table (Fin d)) (n : ℕ) (hp : Stochastic p n) :
    ReducedModel p n := by
  exact ⟨fun i a => (i,a), fun v y b => p v.1 v.2 y b,
    fun v y => hp v.1 v.2 y, fun _ _ _ _ => rfl⟩

#print axioms attained
#print axioms deletion
end CycleWitness
