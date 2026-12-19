module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! A single edge of the cycle is an equiprobable state discrimination
    problem. We permit arbitrary mixed states and arbitrary POVMs. -/
noncomputable section
open Matrix
open scoped ComplexOrder
namespace CycleWitness

abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) ℂ

def State {k : ℕ} (ρ : Mat k) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

def Povm {k : ℕ} {D : Type*} [Fintype D] (E : D → Mat k) : Prop :=
  (∀ a, (E a).PosSemidef) ∧ ∑ a, E a = 1

def born {k : ℕ} (ρ E : Mat k) : ℝ := (E * ρ).trace.re

theorem trace_bound {k : ℕ} {ρ E : Mat k} (hρ : State ρ) (he : E.PosSemidef) :
    born ρ E ≤ E.trace.re := by
  let U := hρ.1.1.eigenvectorUnitary
  let V := (U : Mat k)
  let F := Vᴴ * E * V
  have Fpos : F.PosSemidef := he.conjTranspose_mul_mul_same V
  have hv : V * Vᴴ = 1 := U.property.2
  have ft : F.trace = E.trace := by
    unfold F
    rw [trace_mul_cycle, hv, one_mul]
  have ht : ∑ i, hρ.1.1.eigenvalues i = 1 := by
    have t := hρ.1.1.trace_eq_sum_eigenvalues
    simpa [Complex.re_sum] using congrArg Complex.re (t.symm.trans hρ.2)
  have upper (i : Fin k) : hρ.1.1.eigenvalues i ≤ 1 := by
    rw [← ht]
    exact Finset.single_le_sum (f := hρ.1.1.eigenvalues)
      (fun j _ => hρ.1.eigenvalues_nonneg j) (Finset.mem_univ i)
  let diagVals := fun i => (hρ.1.1.eigenvalues i : ℂ)
  have hspec : ρ = V * diagonal diagVals * Vᴴ := hρ.1.1.spectral_theorem
  have prod : (E * ρ).trace = (F * diagonal diagVals).trace := by
    rw [hspec, ← Matrix.mul_assoc, trace_mul_cycle]
    simp only [F, Matrix.mul_assoc]
  unfold born
  rw [prod, ← ft]
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Matrix.mul_diagonal]
  refine Finset.sum_le_sum fun i _ => ?_
  have pos := (Complex.nonneg_iff.mp (Fpos.diag_nonneg (i := i))).1
  simpa [diagVals, Complex.mul_re] using mul_le_of_le_one_right pos (upper i)

theorem edge_bound {k : ℕ} {D : Type*} [Fintype D] (ρ E : D → Mat k)
    (states : ∀ a, State (ρ a)) (obs : Povm E) (σ : Equiv.Perm D) :
    (∑ a, born (ρ a) (E (σ a))) ≤ k := by
  calc
    _ ≤ ∑ a, (E (σ a)).trace.re :=
      Finset.sum_le_sum fun a _ => trace_bound (states a) (obs.1 _)
    _ = ∑ a, (E a).trace.re := Equiv.sum_comp σ (fun a => (E a).trace.re)
    _ = (k:ℝ) := by rw [← Complex.re_sum, ← Matrix.trace_sum, obs.2]; simp

#print axioms trace_bound
#print axioms edge_bound
end CycleWitness
