module

public import Attainment
public import Qubit
public import Rules

@[expose] public section

/-! The comparison uses exactly the same questions and target signs on both sides. -/
noncomputable section
open Matrix
namespace ParityGame
open Axis Qubit

def stabilizerScore : ℝ :=
  let axisTotal := fun i =>
    ∑ s : Bool, ∑ f : Bool, ∑ p : Mask,
      (proj (question f i) (target i s f p) * evolve f p (proj i s)).trace.re
  (axisTotal X + axisTotal Y + axisTotal Z) / 48

theorem stabilizer_score : stabilizerScore = 1 := by
  unfold stabilizerScore
  simp only [Qubit.perfect, Complex.one_re]
  norm_num [Mask]

theorem comparison {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (M : Model A B) :
    score M ≤ score eight ∧ score eight = (5:ℝ)/6 ∧
      score eight < stabilizerScore ∧ stabilizerScore = 1 := by
  rw [score_eq_win, score_eq_win]
  exact ⟨optimal M, attained, by rw [attained, stabilizer_score]; norm_num, stabilizer_score⟩

#print axioms stabilizer_score
#print axioms comparison
end ParityGame
