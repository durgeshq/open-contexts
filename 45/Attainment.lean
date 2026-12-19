module

public import Bound
public import Mathlib.Probability.Kernel.Deterministic

@[expose] public section

/-! A strategy using an ordinary classical register with eight values.
    It inhabits the very same Model type as the dimension-free upper bound. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace ParityGame
open Axis

abbrev Register := Bool × Bool × Bool

def readBit (i : Axis) (u : Register) : Bool :=
  match i with | X => u.1 | Y => u.2.1 | Z => u.2.2

/-- Alice supplies the named bit. The other two are local, fair coins. -/
def writeBits (i : Axis) (s : Bool) (coins : Mask) : Register :=
  match i with
  | X => (s, coins.1, coins.2)
  | Y => (coins.1, s, coins.2)
  | Z => (coins.1, coins.2, s)

def prepare (i : Axis) (s : Bool) : Measure Register :=
  (4:ℝ≥0∞)⁻¹ • ∑ k : Mask, Measure.dirac (writeBits i s k)

instance prepare_prob (i s) : IsProbabilityMeasure (prepare i s) := by
  constructor
  simp only [prepare, smul_apply, sum_apply, smul_eq_mul]
  have h : (∑ k : Mask, Measure.dirac (writeBits i s k) Set.univ) = (4:ℝ≥0∞) := by
    simp [Mask]
  rw [h]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

theorem axis_identity (i) :
    prepare i false + prepare i true = prepare X false + prepare X true := by
  unfold prepare
  rw [← smul_add, ← smul_add]
  congr 1
  cases i <;> simp only [Mask, Fintype.sum_prod_type, Fintype.sum_bool, writeBits]
    <;> ac_rfl

/-- The extra minus on the outgoing X coordinate restores parity. -/
def update (f : Bool) (p : Mask) (u : Register) : Register :=
  if f then (!(target Z u.2.2 true p), target Y u.2.1 true p, target X u.1 true p)
  else (target X u.1 false p, target Y u.2.1 false p, target Z u.2.2 false p)

def transition (f : Bool) (p : Mask) :=
  Kernel.deterministic (update f p) (measurable_of_finite _)

/-- The two averages agree for each input, including registers off the support
    of any particular preparation. -/
theorem bit_identity (u : Register) :
    (∑ p, transition false p u) = ∑ p, transition true p u := by
  simp only [transition, Kernel.deterministic_apply, Mask, Fintype.sum_prod_type,
    Fintype.sum_bool]
  obtain ⟨x,y,z⟩ := u
  cases x <;> cases y <;> cases z <;> simp [update, target, flip] <;> ac_rfl

def eight : Model Register Register where
  prep := prepare
  prob := prepare_prob
  hideAxis := axis_identity
  gate := transition
  markov := by intro f p; unfold transition; infer_instance
  hideBit := bit_identity
  minus := fun i u => if readBit i u then 1 else 0
  meas := fun _ => measurable_of_finite _
  bounds := by intro i u; split <;> simp

def lost : Axis → Bool → Bool
  | Z, f => f
  | _, _ => false

lemma answer (i : Axis) : ∀ (s f : Bool) (p k : Mask),
    readBit (question f i) (update f p (writeBits i s k)) =
      (target i s f p ^^ lost i f) := by
  cases i <;> decide

lemma single (i : Axis) (s f : Bool) (p k : Mask) :
    term eight i s f p (writeBits i s k) = if lost i f then (1:ℝ) else 0 := by
  unfold term
  change (∫ b, err eight i s f p b ∂transition f p (writeBits i s k)) = _
  rw [transition, Kernel.deterministic_apply, integral_dirac]
  change miss (if readBit (question f i) (update f p (writeBits i s k))
    then 1 else 0) (target i s f p) = _
  rw [answer]
  cases target i s f p <;> cases lost i f <;> simp [miss]

lemma count (i : Axis) (s : Bool) (k : Mask) :
    loss eight i s (writeBits i s k) = if lost i true then (4:ℝ) else 0 := by
  unfold loss subloss
  simp_rw [single]
  cases i <;> norm_num [Mask, lost]

lemma total (i : Axis) (s : Bool) :
    (∫ a, loss eight i s a ∂eight.prep i s) = if lost i true then (4:ℝ) else 0 := by
  change (∫ a, loss eight i s a ∂prepare i s) = _
  rw [prepare, integral_smul_measure, integral_finsetSum_measure
    (fun k _ => loss_int eight i s (Measure.dirac (writeBits i s k)))]
  simp_rw [integral_dirac, count]
  cases i <;> norm_num [lost, Mask, ENNReal.toReal_inv]

theorem attained : win eight = (5:ℝ) / 6 := by
  unfold win axisLoss
  simp_rw [total]
  norm_num [lost]

theorem optimal {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (M : Model A B) :
    win M ≤ win eight := attained.symm ▸ noncontextual_bound M

#print axioms attained
#print axioms optimal
end ParityGame
