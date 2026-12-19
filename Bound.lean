module

public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
The upper bound in OpenContexts 45.  No finiteness, discreteness or reference
measure is assumed for the input or output hidden state space. The preparation
and transformation equalities are unnormalised (both sides have equal mass).
False denotes +1, true denotes -1.  A pair of bits names a Pauli by the signs
of its conjugation action on X and Y. Its sign on Z is their exclusive or.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace ParityGame

inductive Axis | X | Y | Z
open Axis
abbrev Mask := Bool × Bool

def flip (p : Mask) : Axis → Bool
  | X => p.1
  | Y => p.2
  | Z => p.1 ^^ p.2

def question (f : Bool) (i : Axis) : Axis :=
  if f then (match i with | X => Z | Y => Y | Z => X) else i

def target (i : Axis) (s f : Bool) (p : Mask) : Bool :=
  (s ^^ flip p i) ^^ (match i with | Y => f | _ => false)

/-- In output order, at least one question has opposite target signs. -/
theorem disagree : ∀ (x y z : Bool) (p q : Mask),
    target X x false p ≠ target Z z true q ∨
    target Y y false p ≠ target Y y true q ∨
    target Z z false p ≠ target X x true q := by
  decide

/-- If the probability of minus is r, this is the chance of missing sign s. -/
def miss (r : ℝ) (s : Bool) := if s then 1 - r else r

lemma miss_range {r : ℝ} (h : 0 ≤ r ∧ r ≤ 1) (s : Bool) :
    0 ≤ miss r s ∧ miss r s ≤ 1 := by
  cases s <;> simp [miss] <;> constructor <;> linarith

lemma opposite (r : ℝ) {s t : Bool} (h : s ≠ t) : miss r s + miss r t = 1 := by
  cases s <;> cases t <;> simp [miss] at h ⊢

universe u v
variable {A : Type u} {B : Type v} [MeasurableSpace A] [MeasurableSpace B]

structure Model (A : Type u) (B : Type v) [MeasurableSpace A] [MeasurableSpace B] where
  prep : Axis → Bool → Measure A
  prob : ∀ i s, IsProbabilityMeasure (prep i s)
  hideAxis : ∀ i, prep i false + prep i true = prep X false + prep X true
  gate : Bool → Mask → Kernel A B
  markov : ∀ f p, IsMarkovKernel (gate f p)
  hideBit : ∀ a, (∑ p, gate false p a) = ∑ p, gate true p a
  minus : Axis → B → ℝ
  meas : ∀ i, Measurable (minus i)
  bounds : ∀ i b, 0 ≤ minus i b ∧ minus i b ≤ 1

attribute [instance] Model.prob Model.markov
variable (M : Model A B)

/-- Conditional loss for one of the 48 inputs at a particular outgoing state. -/
def err (i : Axis) (s f : Bool) (p : Mask) (b : B) :=
  miss (M.minus (question f i) b) (target i s f p)

def three (x y z f : Bool) (p : Mask) (b : B) :=
  err M X x f p b + err M Y y f p b + err M Z z f p b

lemma erange (i : Axis) (s f : Bool) (p : Mask) (b : B) :
    0 ≤ err M i s f p b ∧ err M i s f p b ≤ 1 :=
  miss_range (M.bounds _ _) _

lemma six (x y z : Bool) (p q : Mask) (b : B) :
    1 ≤ three M x y z false p b + three M x y z true q b := by
  have hx := (erange M X x false p b).1
  have hy := (erange M Y y false p b).1
  have hz := (erange M Z z false p b).1
  have hx' := (erange M X x true q b).1
  have hy' := (erange M Y y true q b).1
  have hz' := (erange M Z z true q b).1
  unfold three
  rcases disagree x y z p q with h | h | h
  · have h' : err M X x false p b + err M Z z true q b = 1 :=
      opposite (M.minus X b) h
    linarith
  · have h' : err M Y y false p b + err M Y y true q b = 1 :=
      opposite (M.minus Y b) h
    linarith
  · have h' : err M Z z false p b + err M X x true q b = 1 :=
      opposite (M.minus Z b) h
    linarith

lemma emeas (i : Axis) (s f : Bool) (p : Mask) : Measurable (err M i s f p) := by
  unfold err miss
  cases target i s f p
  · exact M.meas _
  · exact measurable_const.sub (M.meas _)

lemma eint (i : Axis) (s f : Bool) (p : Mask) (ν : Measure B) [IsFiniteMeasure ν] :
    Integrable (err M i s f p) ν :=
  integrable_of_le_of_le (emeas M i s f p).aestronglyMeasurable
    (.of_forall fun b => (erange M i s f p b).1)
    (.of_forall fun b => (erange M i s f p b).2)
    (integrable_const (0:ℝ)) (integrable_const (1:ℝ))

lemma tint (x y z f : Bool) (p : Mask) (ν : Measure B) [IsFiniteMeasure ν] :
    Integrable (three M x y z f p) ν :=
  ((eint M X x f p ν).add (eint M Y y f p ν)).add (eint M Z z f p ν)

/-- A common, measurable lower bound for the four losses in the first branch. -/
def floorLoss (x y z : Bool) (b : B) :=
  let g := fun p => three M x y z false p b
  min (min (g (false,false)) (g (false,true))) (min (g (true,false)) (g (true,true)))

lemma floor_le (x y z : Bool) (p : Mask) (b : B) :
    floorLoss M x y z b ≤ three M x y z false p b := by
  unfold floorLoss
  obtain ⟨u,v⟩ := p
  cases u <;> cases v <;> simp [min_le_iff]

lemma floor_ge (x y z : Bool) (q : Mask) (b : B) :
    1 - floorLoss M x y z b ≤ three M x y z true q b := by
  have h (p) : 1 - three M x y z true q b ≤ three M x y z false p b := by
    linarith [six M x y z p q b]
  have g : 1 - three M x y z true q b ≤ floorLoss M x y z b := by
    exact le_min (le_min (h _) (h _)) (le_min (h _) (h _))
  linarith

lemma fint (x y z : Bool) (ν : Measure B) [IsFiniteMeasure ν] :
    Integrable (floorLoss M x y z) ν :=
  ((tint M x y z false (false,false) ν).inf (tint M x y z false (false,true) ν)).inf
    ((tint M x y z false (true,false) ν).inf (tint M x y z false (true,true) ν))

/-- Sum over the four labels in each branch, with the same function of
    the outgoing state integrated against either sum of kernels. -/
lemma branches (x y z : Bool) (a : A) :
    4 ≤ (∑ p, ∫ b, three M x y z false p b ∂M.gate false p a) +
        (∑ p, ∫ b, three M x y z true p b ∂M.gate true p a) := by
  have avg :
      (∑ p, ∫ b, floorLoss M x y z b ∂M.gate false p a) =
      (∑ p, ∫ b, floorLoss M x y z b ∂M.gate true p a) := by
    rw [← integral_finsetSum_measure (μ := fun p => M.gate false p a)
      (f := floorLoss M x y z) (fun p _ => fint M x y z _),
      ← integral_finsetSum_measure (μ := fun p => M.gate true p a)
      (f := floorLoss M x y z) (fun p _ => fint M x y z _), M.hideBit a]
  have left : (∑ p, ∫ b, floorLoss M x y z b ∂M.gate false p a) ≤
      (∑ p, ∫ b, three M x y z false p b ∂M.gate false p a) :=
    Finset.sum_le_sum fun p _ =>
      integral_mono (fint M x y z _) (tint M x y z false p _) (floor_le M x y z p)
  have right : (∑ p, (1 - ∫ b, floorLoss M x y z b ∂M.gate true p a)) ≤
      (∑ p, ∫ b, three M x y z true p b ∂M.gate true p a) := by
    refine Finset.sum_le_sum fun p _ => ?_
    have r := integral_mono ((integrable_const (μ := M.gate true p a) (1:ℝ)).sub
      (fint M x y z _)) (tint M x y z true p _) (floor_ge M x y z p)
    simp only [Pi.sub_apply, integral_sub (integrable_const (1:ℝ)) (fint M x y z _),
      integral_const, probReal_univ, one_smul] at r
    exact r
  have four : (∑ _ : Mask, (1:ℝ)) = 4 := by
    simp [Mask]
  rw [Finset.sum_sub_distrib, four] at right
  linarith

def term (i : Axis) (s f : Bool) (p : Mask) (a : A) :=
  ∫ b, err M i s f p b ∂M.gate f p a

def subloss (i : Axis) (s f : Bool) (a : A) := ∑ p, term M i s f p a

/-- This is 8 times the conditional loss given an input state and Alice's label. -/
def loss (i : Axis) (s : Bool) (a : A) :=
  subloss M i s false a + subloss M i s true a

lemma expand_three (x y z f : Bool) (a : A) :
    (∑ p, ∫ b, three M x y z f p b ∂M.gate f p a) =
    subloss M X x f a + subloss M Y y f a + subloss M Z z f a := by
  unfold subloss term
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold three
  rw [integral_add (f := fun b => err M X x f p b + err M Y y f p b)
      ((eint M X x f p _).add (eint M Y y f p _)) (eint M Z z f p _),
      integral_add (eint M X x f p _) (eint M Y y f p _)]

theorem input_bound (x y z : Bool) (a : A) :
    4 ≤ loss M X x a + loss M Y y a + loss M Z z a := by
  have h := branches M x y z a
  rw [expand_three, expand_three] at h
  unfold loss
  linarith

lemma term_int (i : Axis) (s f : Bool) (p : Mask) (μ : Measure A) [IsFiniteMeasure μ] :
    Integrable (term M i s f p) μ := by
  have hm : StronglyMeasurable (term M i s f p) :=
    (emeas M i s f p).stronglyMeasurable.integral_kernel (κ := M.gate f p)
  refine integrable_of_le_of_le hm.aestronglyMeasurable ?_ ?_
    (integrable_const (0:ℝ)) (integrable_const (1:ℝ))
  · exact .of_forall fun a => integral_nonneg fun b => (erange M i s f p b).1
  · refine .of_forall fun a => ?_
    have h := integral_mono (eint M i s f p (M.gate f p a)) (integrable_const (1:ℝ))
      (fun b => (erange M i s f p b).2)
    rw [integral_const, probReal_univ, one_smul] at h
    exact h

lemma loss_int (i : Axis) (s : Bool) (μ : Measure A) [IsFiniteMeasure μ] :
    Integrable (loss M i s) μ := by
  have h (f : Bool) : Integrable (subloss M i s f) μ :=
    integrable_finsetSum _ fun p _ => term_int M i s f p μ
  exact (h false).add (h true)

def best (i : Axis) (a : A) := min (loss M i false a) (loss M i true a)

lemma best_int (i : Axis) (μ : Measure A) [IsFiniteMeasure μ] :
    Integrable (best M i) μ := (loss_int M i false μ).inf (loss_int M i true μ)

lemma best_attained (i : Axis) (a : A) : ∃ s, best M i a = loss M i s a := by
  rcases le_total (loss M i false a) (loss M i true a) with h | h
  · exact ⟨false, min_eq_left h⟩
  · exact ⟨true, min_eq_right h⟩

lemma best_bound (a : A) : 4 ≤ best M X a + best M Y a + best M Z a := by
  obtain ⟨x, hx⟩ := best_attained M X a
  obtain ⟨y, hy⟩ := best_attained M Y a
  obtain ⟨z, hz⟩ := best_attained M Z a
  rw [hx, hy, hz]
  exact input_bound M x y z a

def axisLoss (i : Axis) :=
  (∫ a, loss M i false a ∂M.prep i false) + (∫ a, loss M i true a ∂M.prep i true)

def common := M.prep X false + M.prep X true

instance common_finite : IsFiniteMeasure (common M) := by unfold common; infer_instance

lemma average_le (i : Axis) : (∫ a, best M i a ∂common M) ≤ axisLoss M i := by
  unfold common axisLoss
  rw [← M.hideAxis i, integral_add_measure (best_int M i _) (best_int M i _)]
  exact add_le_add
    (integral_mono (best_int M i _) (loss_int M i false _) (fun _ => min_le_left _ _))
    (integral_mono (best_int M i _) (loss_int M i true _) (fun _ => min_le_right _ _))

/-- Equal weights for 3 axes, 2 signs, 2 branches and 4 Paulis. -/
def win := 1 - (axisLoss M X + axisLoss M Y + axisLoss M Z) / 48

theorem noncontextual_bound : win M ≤ (5:ℝ) / 6 := by
  have mass : (∫ _ : A, (4:ℝ) ∂common M) = 8 := by
    unfold common
    rw [integral_add_measure (integrable_const _) (integrable_const _)]
    simp [integral_const, probReal_univ]
    norm_num
  have h := integral_mono (μ := common M) (integrable_const (4:ℝ))
    (((best_int M X _).add (best_int M Y _)).add (best_int M Z _)) (best_bound M)
  simp only [Pi.add_apply] at h
  rw [mass, integral_add (f := fun a => best M X a + best M Y a)
    ((best_int M X _).add (best_int M Y _)) (best_int M Z _),
    integral_add (best_int M X _) (best_int M Y _)] at h
  unfold win
  linarith [average_le M X, average_le M Y, average_le M Z]

#print axioms noncontextual_bound
end ParityGame
