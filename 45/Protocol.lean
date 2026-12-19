module

public import Rules
public import Attainment
public import Qubit

@[expose] public section

/-! The referee's distribution and the two kinds of hiding.
    We start with normalized probabilities of measurable events, before
    clearing denominators in the upper bound. -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix
namespace ParityGame
open Axis
universe u v

/-- The two extra bits specify a Pauli. The parity of all three specifies the branch. -/
def encode (b : Bool × Bool × Bool) : Bool × Mask :=
  (b.1 ^^ b.2.1 ^^ b.2.2, b.1, b.2.1)

theorem parity_labels : Function.Bijective encode := by
  have h : ∀ b c : Bool × Bool × Bool, encode b = encode c → b = c := by decide
  have k : ∀ y : Bool × Mask, ∃ b, encode b = y := by decide
  exact ⟨fun _ _ => h _ _, k⟩

abbrev Behavior := Axis → Bool → Bool → Mask → Axis → Bool → ℝ

def axisSum (g : Axis → ℝ) := g X + g Y + g Z

/-- Only z is given to Charlie. The target can be extended constantly to
    the two unasked questions, since both have probability zero. -/
def ask (i : Axis) (f : Bool) (z : Axis) : ℝ := by
  classical
  exact if z = question f i then 1 else 0

theorem ask_normalized (i : Axis) (f : Bool) :
    (∀ z, 0 ≤ ask i f z) ∧ axisSum (ask i f) = 1 := by
  constructor
  · intro z; unfold ask; split <;> norm_num
  · unfold axisSum ask
    cases question f i <;> simp

/-- The input probabilities are 1/6 for (i,s) and 1/8 for (f,p).
    We sum explicitly over the three possible questions. -/
def taskScore (p : Behavior) : ℝ :=
  (1/6) * (1/8) * axisSum (fun i =>
    ∑ s : Bool, ∑ f : Bool, ∑ P : Mask,
      axisSum (fun z => ask i f z * p i s f P z (target i s f P)))

lemma evaluate (p : Behavior) :
    taskScore p = axisSum (fun i =>
      ∑ s : Bool, ∑ f : Bool, ∑ P : Mask,
        p i s f P (question f i) (target i s f P)) / 48 := by
  have h (i : Axis) (f : Bool) (g : Axis → ℝ) :
      axisSum (fun z => ask i f z * g z) = g (question f i) := by
    unfold axisSum ask
    cases question f i <;> simp
  unfold taskScore
  simp_rw [h]
  ring

/-- Operations before either hiding condition is imposed. -/
structure Devices (A : Type u) (B : Type v) [MeasurableSpace A] [MeasurableSpace B] where
  prep : Axis → Bool → Measure A
  prob : ∀ i s, IsProbabilityMeasure (prep i s)
  gate : Bool → Mask → Kernel A B
  markov : ∀ f p, IsMarkovKernel (gate f p)
  minus : Axis → B → ℝ
  meas : ∀ z, Measurable (minus z)
  bounds : ∀ z b, 0 ≤ minus z b ∧ minus z b ≤ 1

attribute [instance] Devices.prob Devices.markov
variable {A : Type u} {B : Type v} [MeasurableSpace A] [MeasurableSpace B]

namespace Devices
variable (D : Devices A B)

def axisProb (i : Axis) (E : Set A) := (D.prep i false + D.prep i true).real E / 2
def branchProb (f : Bool) (a : A) (E : Set B) := (∑ p, D.gate f p a).real E / 4

/-- In a noncontextual representation, hiding each predicate equates
    the corresponding conditional laws, here tested on every event. -/
def Hides : Prop :=
  (∀ E, MeasurableSet E →
    D.axisProb X E = (D.axisProb Y E + D.axisProb Z E) / 2 ∧
    D.axisProb Y E = (D.axisProb X E + D.axisProb Z E) / 2) ∧
  (∀ a E, MeasurableSet E → D.branchProb false a E = D.branchProb true a E)

def behavior : Behavior := fun i s f p z t =>
  ∫ a, ∫ b, (if t then D.minus z b else 1 - D.minus z b) ∂D.gate f p a ∂D.prep i s

def model (h : D.Hides) : Model A B where
  prep := D.prep
  prob := D.prob
  gate := D.gate
  markov := D.markov
  minus := D.minus
  meas := D.meas
  bounds := D.bounds
  hideAxis i := by
    ext E hE
    obtain ⟨hx,hy⟩ := h.1 E hE
    obtain ⟨hxy,hyz⟩ := hide_two_predicates _ _ _ hx hy
    have e : D.axisProb i E = D.axisProb X E := by
      cases i
      · rfl
      · exact hxy.symm
      · exact (hxy.trans hyz).symm
    apply (measureReal_eq_measureReal_iff _ _).mp
    unfold axisProb at e
    linarith
    all_goals finiteness
  hideBit a := by
    ext E hE
    have e := h.2 a E hE
    apply (measureReal_eq_measureReal_iff _ _).mp
    unfold branchProb at e
    linarith
    all_goals finiteness

theorem score_eq (h : D.Hides) : taskScore D.behavior = score (D.model h) := by
  rw [evaluate]
  rfl
end Devices

def devicesOf (M : Model A B) : Devices A B :=
  ⟨M.prep, M.prob, M.gate, M.markov, M.minus, M.meas, M.bounds⟩

theorem hides_of (M : Model A B) : (devicesOf M).Hides := by
  constructor
  · intro E _
    simp only [Devices.axisProb, devicesOf, M.hideAxis]
    constructor <;> ring
  · intro a E _
    simp only [Devices.branchProb, devicesOf, M.hideBit]

/-- The Born probabilities use the same arguments as a stochastic device. -/
def bornBehavior : Behavior := fun i s f p z t =>
  (Qubit.proj z t * Qubit.evolve f p (Qubit.proj i s)).trace.re

#print axioms parity_labels
#print axioms ask_normalized
#print axioms Devices.score_eq
#print axioms hides_of
end ParityGame
