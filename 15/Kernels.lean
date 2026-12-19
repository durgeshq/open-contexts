module

public import Game
public import Mathlib.Probability.Kernel.Composition.CompNotation

@[expose] public section

/-! Start with the actual finite list of preparations, kernels and readouts.
    The input and output hidden state spaces may be arbitrary. -/
noncomputable section
open ProbabilityTheory MeasureTheory
namespace CycleWitness
universe u v
variable {A : Type u} {B : Type v} [MeasurableSpace A] [MeasurableSpace B] {d n : ℕ}

structure Model (A : Type u) (B : Type v) [MeasurableSpace A] [MeasurableSpace B]
    (d n : ℕ) where
  input : Measure A
  mass : IsProbabilityMeasure input
  gate : Fin (n+1) → Fin d → Kernel A B
  markov : ∀ i a, IsMarkovKernel (gate i a)
  common : ∀ i u, (∑ a, gate i a u) = ∑ a, gate 0 a u
  read : Fin (n+1) → Fin d → B → ℝ
  meas : ∀ y b, Measurable (read y b)
  pos : ∀ y b v, 0 ≤ read y b v
  normalized : ∀ y v, ∑ b, read y b v = 1

attribute [instance] Model.mass Model.markov

variable (M : Model A B d n)

theorem propagated (i : Fin (n+1)) :
    (∑ a, M.gate i a ∘ₘ M.input) = ∑ a, M.gate 0 a ∘ₘ M.input := by
  ext s hs
  have integrate (j : Fin (n+1)) :
      (∑ a, M.gate j a ∘ₘ M.input) s =
        ∫⁻ u, (∑ a, M.gate j a u) s ∂M.input := by
    simp only [sum_apply, Measure.bind_apply hs (Kernel.aemeasurable _)]
    exact (lintegral_finsetSum Finset.univ (f := fun a u => M.gate j a u s)
      (fun a _ => (M.gate j a).measurable_coe hs)).symm
  rw [integrate i, integrate 0]
  simp_rw [M.common i]

/-- Extend unused indices by the first setting. -/
def index (n i : ℕ) : Fin (n+1) :=
  if h : i ≤ n then ⟨i, by omega⟩ else 0

lemma index_val (i : Fin (n+1)) : index n i.val = i := by
  simp [index, Nat.le_of_lt_succ i.isLt]

def reduce : Data (Fin d) B where
  out i a := M.gate (index n i) a ∘ₘ M.input
  mass i a := by constructor; simp
  common i := by
    rw [propagated M (index n i), propagated M (index n 0)]
  response y := M.read (index n y)
  meas y := M.meas (index n y)
  prob y a v := by
    refine ⟨M.pos _ _ _, ?_⟩
    exact (Finset.single_le_sum (f := fun b => M.read (index n y) b v)
      (fun b _ => M.pos _ b _) (Finset.mem_univ a)).trans_eq (M.normalized _ _)
  exclusive y a b v h := by
    have l := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({a,b} : Finset (Fin d)))
      (f := fun c => M.read (index n y) c v) (fun c _ _ => M.pos _ c _)
    rw [Finset.sum_pair h, M.normalized] at l
    exact l

theorem observed_eq (i : Fin (n+1)) (a : Fin d) (y : Fin (n+1)) (b : Fin d) :
    observed (reduce M) i a y b =
      ∫ v, M.read y b v ∂(M.gate i a ∘ₘ M.input) := by
  simp only [observed, reduce, index_val]

def writer (d n : ℕ) : Model Unit (Fin d) d n where
  input := Measure.dirac ()
  mass := by infer_instance
  gate _ a := Kernel.deterministic (fun _ => a) measurable_const
  markov _ _ := by infer_instance
  common _ _ := rfl
  read _ b v := if v = b then 1 else 0
  meas _ _ := measurable_of_finite _
  pos _ _ _ := by split <;> simp
  normalized _ _ := by simp

theorem writer_table (d n : ℕ) (i : ℕ) (a : Fin d) (y : ℕ) (b : Fin d) :
    observed (reduce (writer d n)) i a y b = if a = b then 1 else 0 := by
  simp [observed, reduce, writer, Measure.deterministic_comp_eq_map]

#print axioms writer_table
#print axioms propagated
#print axioms observed_eq
end CycleWitness
