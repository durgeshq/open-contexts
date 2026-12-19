module

public import Protocol

@[expose] public section

/-! The comparison uses exactly the same questions and target signs on both sides. -/
noncomputable section
open Matrix
open scoped ComplexOrder
namespace ParityGame
open Axis Qubit

deriving instance DecidableEq for Axis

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

/-- Take matrix elements between reference vectors a,b. The qubit gate
    acts on this two by two block alone. Only qubit indices are summed. -/
def onBlocks {D : Type*} (f : Bool) (p : Mask) (R : Joint D) : Joint D :=
  Matrix.of fun i j => evolve f p (block R i.2 j.2) i.1 j.1

theorem finite_extension {D : Type*} [Fintype D] [DecidableEq D]
    (f : Bool) (p : Mask) (R : Joint D) :
    onBlocks f p R = jointAction f p R := by
  ext ⟨i,a⟩ ⟨j,b⟩
  exact (block_action f p R a b i j).symm

/-- No cardinality assumption on the set indexing the reference vectors. -/
theorem reference {D : Type*} (f : Bool) (R : Joint D) :
    (1/4:ℂ) • (∑ p : Mask, onBlocks f p R) =
      Matrix.of fun i j =>
        ((block R i.2 j.2).trace / 2) * (1:Mat) i.1 j.1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  have h := congrArg (fun A : Mat => A i j) (twirl f (block R a b))
  simpa only [onBlocks, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul] using h

theorem quantum_average : taskScore bornBehavior = stabilizerScore := by
  rw [evaluate]
  rfl

theorem question_involutive (f : Bool) (i : Axis) : question f (question f i) = i := by
  cases f <;> cases i <;> rfl

theorem total_weight : taskScore (fun _ _ _ _ _ _ => 1) = 1 := by
  rw [evaluate]
  norm_num [axisSum, Mask]

/-- Given z and f there is a unique input axis, namely question f z.
    The received qubit is maximally mixed conditional on either pair. -/
theorem conditioned (f : Bool) (z : Axis) :
    (1/8:ℂ) • (∑ s : Bool, ∑ p : Mask, evolve f p (proj (question f z) s)) =
      (1/2:ℂ) • (1:Mat) := by
  have h (s) :
      (1/4:ℂ) • (∑ p : Mask, evolve f p (proj (question f z) s)) =
      (1/2:ℂ) • (1:Mat) := by rw [twirl, proj_tr]
  rw [Fintype.sum_bool, show (1/8:ℂ) = (1/2) * (1/4) by norm_num, mul_smul,
    smul_add, h, h, smul_add, smul_smul, ← add_smul]
  norm_num

/-- The complete outcome table, including the unasked measurements. -/
theorem born_table (i : Axis) (s f : Bool) (p : Mask) (z : Axis) (t : Bool) :
    bornBehavior i s f p z t =
      if z = question f i then (if t = target i s f p then 1 else 0) else 1/2 := by
  unfold bornBehavior
  rw [output]
  generalize question f i = j
  generalize target i s f p = r
  simp only [proj, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, Matrix.trace_add]
  cases z <;> cases j <;> cases t <;> cases r <;>
    norm_num [signed, sigma, Matrix.trace_fin_two, Matrix.mul_fin_two, Matrix.one_fin_two,
      Complex.I_sq, Complex.mul_re, Complex.mul_im]

/-- The input and readout are the same two Pauli eigenprojectors. The
    two sums of projectors give the preparation and measurement identities. -/
def StabilizerProtocol : Prop :=
  (∀ i s, (proj i s).PosSemidef ∧ (proj i s).trace = 1 ∧
    proj i s * proj i s = proj i s ∧ signed i s * proj i s = proj i s) ∧
  (∀ i, proj i false + proj i true = 1) ∧
  (∀ f p, gate f p * (gate f p)ᴴ = 1 ∧ (gate f p)ᴴ * gate f p = 1) ∧
  (∀ f p i s, evolve f p (signed i s) = signed (question f i) (target i s f p)) ∧
  (∀ f R, (1/4:ℂ) • (∑ p : Mask, evolve f p R) = (R.trace / 2) • (1:Mat)) ∧
  (∀ (D : Type) [Fintype D] [DecidableEq D] (R : Joint D),
    (∑ p : Mask, jointAction false p R) = ∑ p : Mask, jointAction true p R) ∧
  (∀ (D : Type) (R : Joint D),
    (1/4:ℂ) • (∑ p : Mask, onBlocks false p R) =
    (1/4:ℂ) • (∑ p : Mask, onBlocks true p R)) ∧
  (∀ i s f p, bornBehavior i s f p (question f i) (target i s f p) = 1)

theorem stabilizer_protocol : StabilizerProtocol := by
  refine ⟨fun i s => ⟨(proj_valid i s).1, (proj_valid i s).2, proj_sq i s, eigenstate i s⟩,
    complete, unitary, clifford, twirl, fun _ _ _ R => ancilla R, ?_, ?_⟩
  · intro D R; rw [reference, reference]
  · intro i s f p; simp only [bornBehavior, perfect, Complex.one_re]

/-- All stochastic representations with the required conditional laws.
    The upper bound below also works in arbitrary type universes. -/
def ncScores : Set ℝ := {r |
  ∃ (A B : Type) (mA : MeasurableSpace A) (mB : MeasurableSpace B)
    (D : @Devices A B mA mB), D.Hides ∧ taskScore D.behavior = r}

theorem device_bound {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (D : Devices A B) (h : D.Hides) : taskScore D.behavior ≤ (5:ℝ)/6 := by
  rw [D.score_eq h, score_eq_win]
  exact noncontextual_bound _

theorem greatest : IsGreatest ncScores ((5:ℝ)/6) := by
  constructor
  · refine ⟨Register, Register, inferInstance, inferInstance, devicesOf eight, hides_of eight, ?_⟩
    rw [Devices.score_eq _ (hides_of eight), score_eq_win]
    exact attained
  · rintro r ⟨A, B, mA, mB, D, h, rfl⟩
    exact device_bound D h

/-- The task includes both of Alice's predicates and Bob's hidden bit.
    The supremum is a maximum because the classical register attains it. -/
theorem solution :
    StabilizerProtocol ∧ (devicesOf eight).Hides ∧
    taskScore (devicesOf eight).behavior = (5:ℝ)/6 ∧
    sSup ncScores = (5:ℝ)/6 ∧ sSup ncScores < taskScore bornBehavior ∧
    taskScore bornBehavior = 1 := by
  have e : taskScore (devicesOf eight).behavior = (5:ℝ)/6 := by
    rw [Devices.score_eq _ (hides_of eight), score_eq_win]
    exact attained
  exact ⟨stabilizer_protocol, hides_of eight, e, greatest.csSup_eq,
    by rw [greatest.csSup_eq, quantum_average, stabilizer_score]; norm_num,
    quantum_average.trans stabilizer_score⟩

/-- The same optimum for any class of operational strategies that has
    a representation in the upper bound and includes the classical register. -/
theorem operational_supremum (S : Set ℝ) (models : S ⊆ ncScores)
    (register : taskScore (devicesOf eight).behavior ∈ S) :
    sSup S = (5:ℝ)/6 ∧ sSup S < taskScore bornBehavior := by
  have h : IsGreatest S ((5:ℝ)/6) :=
    ⟨solution.2.2.1 ▸ register, fun _ hr => greatest.2 (models hr)⟩
  rw [h.csSup_eq, solution.2.2.2.2.2]
  norm_num

#print axioms question_involutive
#print axioms total_weight
#print axioms conditioned
#print axioms born_table
#print axioms operational_supremum
#print axioms finite_extension
#print axioms reference
#print axioms quantum_average
#print axioms stabilizer_protocol
#print axioms device_bound
#print axioms greatest
#print axioms solution

#print axioms stabilizer_score
#print axioms comparison
end ParityGame
