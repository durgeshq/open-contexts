module

public import Bound

@[expose] public section

/-! Match the loss calculation to the literal uniform average of the
    conditional success probabilities. Only Charlie receives the question. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace ParityGame
open Axis
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
variable (M : Model A B)

def response (z : Axis) (t : Bool) (b : B) : ℝ :=
  if t then M.minus z b else 1 - M.minus z b

def success (i : Axis) (s f : Bool) (p : Mask) : ℝ :=
  ∫ a, ∫ b, response M (question f i) (target i s f p) b ∂M.gate f p a ∂M.prep i s

def score : ℝ :=
  let total := fun i => ∑ s : Bool, ∑ f : Bool, ∑ p : Mask, success M i s f p
  (total X + total Y + total Z) / 48

lemma complement (i : Axis) (s f : Bool) (p : Mask) :
    success M i s f p = 1 - ∫ a, term M i s f p a ∂M.prep i s := by
  have eq1 (a : A) : (∫ b, response M (question f i) (target i s f p) b ∂M.gate f p a)
      = 1 - term M i s f p a := by
    have e (b : B) :
        response M (question f i) (target i s f p) b = 1 - err M i s f p b := by
      unfold response err miss
      cases target i s f p <;> simp
    simp_rw [e]
    rw [integral_sub (integrable_const _) (eint M i s f p _),
      integral_const, probReal_univ, one_smul]
    rfl
  unfold success
  simp_rw [eq1]
  rw [integral_sub (integrable_const _) (term_int M i s f p _),
    integral_const, probReal_univ, one_smul]

lemma branch_score (i : Axis) (s f : Bool) :
    (∑ p, success M i s f p) = 4 - ∫ a, subloss M i s f a ∂M.prep i s := by
  simp_rw [complement]
  unfold subloss
  rw [Finset.sum_sub_distrib, integral_finsetSum _ (fun p _ => term_int M i s f p _)]
  simp [Mask]

lemma sign_score (i : Axis) (s : Bool) :
    (∑ f : Bool, ∑ p, success M i s f p) = 8 - ∫ a, loss M i s a ∂M.prep i s := by
  have hi (f) : Integrable (subloss M i s f) (M.prep i s) :=
    integrable_finsetSum _ fun p _ => term_int M i s f p _
  rw [Fintype.sum_bool, branch_score, branch_score]
  unfold loss
  rw [integral_add (hi false) (hi true)]
  ring

lemma axis_score (i : Axis) :
    (∑ s : Bool, ∑ f : Bool, ∑ p, success M i s f p) = 16 - axisLoss M i := by
  rw [Fintype.sum_bool, sign_score, sign_score]
  unfold axisLoss
  ring

theorem score_eq_win : score M = win M := by
  unfold score win
  simp only [axis_score]
  ring

/-- The two binary constraints on Alice force equality of all three sign
    averages. Apply to the probabilities of any event in a test. -/
theorem hide_two_predicates (x y z : ℝ)
    (hx : x = (y+z)/2) (hy : y = (x+z)/2) : x = y ∧ y = z := by
  constructor <;> linarith

#print axioms score_eq_win
#print axioms hide_two_predicates
end ParityGame
