module

public import Bound
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Module

@[expose] public section

/-! A two-dimensional complex matrix calculation, using exactly the same
    question, target and label convention as the noncontextuality theorem. -/
noncomputable section
open Matrix
open scoped ComplexOrder
namespace ParityGame.Qubit
open Axis

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

def sigma : Axis → Mat
  | X => !![0, 1; 1, 0]
  | Y => !![0, -Complex.I; Complex.I, 0]
  | Z => !![1, 0; 0, -1]

def pauli : Mask → Mat
  | (false,false) => 1
  | (false,true) => sigma X
  | (true,false) => sigma Y
  | (true,true) => sigma Z

def rawH : Mat := !![1, 1; 1, -1]
def c : ℂ := (Real.sqrt 2 : ℝ) / (2:ℂ)
def H : Mat := c • rawH
def gate (f : Bool) (p : Mask) : Mat := if f then H * pauli p else pauli p

def signed (i : Axis) (s : Bool) : Mat := if s then -sigma i else sigma i
def proj (i : Axis) (s : Bool) : Mat := (1 / 2 : ℂ) • (1 + signed i s)
def evolve (f : Bool) (p : Mask) (R : Mat) := gate f p * R * (gate f p)ᴴ

lemma sigma_star (i : Axis) : (sigma i)ᴴ = sigma i := by
  cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    simp [sigma, Matrix.conjTranspose_apply]

lemma sigma_sq (i : Axis) : sigma i * sigma i = 1 := by
  cases i <;> simp [sigma, Matrix.one_fin_two]

lemma sigma_tr (i : Axis) : (sigma i).trace = 0 := by
  cases i <;> simp [sigma, Matrix.trace_fin_two]

lemma pauli_star (p : Mask) : (pauli p)ᴴ = pauli p := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> simp [pauli, sigma_star]

lemma pauli_sq (p : Mask) : pauli p * pauli p = 1 := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> simp [pauli, sigma_sq]

lemma c_sq : c * c = 1/2 := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  unfold c
  rw [div_mul_div_comm, ← pow_two, h]
  norm_num

lemma H_star : Hᴴ = H := by
  have h : rawHᴴ = rawH := by
    ext j k
    fin_cases j <;> fin_cases k <;> simp [rawH, Matrix.conjTranspose_apply]
  simp [H, h, c]

lemma H_sq : H * H = 1 := by
  rw [H, Matrix.smul_mul, Matrix.mul_smul, smul_smul, c_sq]
  ext j k
  fin_cases j <;> fin_cases k <;>
    norm_num [rawH, Matrix.one_fin_two]

theorem unitary (f : Bool) (p : Mask) :
    gate f p * (gate f p)ᴴ = 1 ∧ (gate f p)ᴴ * gate f p = 1 := by
  cases f
  · simp [gate, pauli_star, pauli_sq]
  · simp only [gate, ite_true, Matrix.conjTranspose_mul, H_star, pauli_star]
    constructor
    · rw [← Matrix.mul_assoc, Matrix.mul_assoc H, pauli_sq, Matrix.mul_one, H_sq]
    · rw [← Matrix.mul_assoc, Matrix.mul_assoc (pauli p), H_sq, Matrix.mul_one, pauli_sq]

lemma pauli_action (p : Mask) (i : Axis) :
    pauli p * sigma i * pauli p = signed i (flip p i) := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> cases i <;>
    simp [pauli, sigma, signed, flip, Matrix.one_fin_two]

lemma H_action (i : Axis) :
    H * sigma i * H = signed (question true i) (match i with | Y => true | _ => false) := by
  rw [H, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, c_sq]
  cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    norm_num [rawH, question, signed, sigma, Matrix.mul_fin_two] <;> ring

theorem clifford (f : Bool) (p : Mask) (i : Axis) (s : Bool) :
    evolve f p (signed i s) = signed (question f i) (target i s f p) := by
  have h0 : evolve false p (sigma i) = signed i (flip p i) := by
    simp [evolve, gate, pauli_star, pauli_action]
  have h1 : evolve true p (sigma i) = H * signed i (flip p i) * H := by
    simp only [evolve, gate, ite_true, Matrix.conjTranspose_mul, H_star, pauli_star]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc H _ (sigma i), Matrix.mul_assoc H,
      pauli_action]
  have hn (A : Mat) : evolve f p (-A) = -evolve f p A := by
    simp [evolve]
  cases f
  · cases s <;> simp only [signed, Bool.false_eq_true, ite_false, ite_true, hn, h0]
    all_goals cases i <;> simp [target, question] <;> split <;> simp_all [signed]
  · cases s <;> simp only [signed, Bool.false_eq_true, ite_false, ite_true, hn, h1]
    all_goals
      cases h : flip p i <;> simp only [signed, Bool.false_eq_true, ite_false, ite_true,
        Matrix.mul_neg, Matrix.neg_mul, H_action, neg_neg]
      all_goals cases i <;> simp [target, h]

lemma signed_sq (i : Axis) (s : Bool) : signed i s * signed i s = 1 := by
  cases s <;> simp [signed, sigma_sq]

lemma proj_sq (i : Axis) (s : Bool) : proj i s * proj i s = proj i s := by
  unfold proj
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.one_mul,
    Matrix.mul_add, Matrix.mul_one, signed_sq]
  module

lemma proj_star (i : Axis) (s : Bool) : (proj i s)ᴴ = proj i s := by
  cases s <;> simp [proj, signed, sigma_star]

lemma proj_tr (i : Axis) (s : Bool) : (proj i s).trace = 1 := by
  cases s <;> norm_num [proj, signed, Matrix.trace_smul, Matrix.trace_add,
    sigma_tr, Matrix.trace_one]

theorem proj_valid (i : Axis) (s : Bool) :
    (proj i s).PosSemidef ∧ (proj i s).trace = 1 := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (proj i s)
  rw [proj_star, proj_sq] at h
  exact ⟨h, proj_tr i s⟩

theorem eigenstate (i : Axis) (s : Bool) : signed i s * proj i s = proj i s := by
  unfold proj
  rw [Matrix.mul_smul, Matrix.mul_add, signed_sq, Matrix.mul_one, add_comm]

/-- Both the measurement completeness and the unnormalised preparation identity. -/
theorem complete (i : Axis) : proj i false + proj i true = 1 := by
  simp only [proj, signed, Bool.false_eq_true, ite_false, ite_true]
  module

theorem output (i : Axis) (s f : Bool) (p : Mask) :
    evolve f p (proj i s) = proj (question f i) (target i s f p) := by
  unfold proj evolve
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul,
    (unitary f p).1]
  exact congrArg (fun T : Mat => (1/2:ℂ) • ((1:Mat) + T)) (clifford f p i s)

/-- The Born probability of the required answer, for each possible round. -/
theorem perfect (i : Axis) (s f : Bool) (p : Mask) :
    (proj (question f i) (target i s f p) * evolve f p (proj i s)).trace = 1 := by
  rw [output, proj_sq, proj_tr]

lemma twirl0 (R : Mat) :
    (∑ p : Mask, evolve false p R) = (2 * R.trace) • (1:Mat) := by
  simp only [Mask, Fintype.sum_prod_type, Fintype.sum_bool, evolve, gate,
    Bool.false_eq_true, ite_false, pauli, sigma_star, Matrix.conjTranspose_one]
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] <;>
    simp [sigma] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

lemma afterH (p : Mask) (R : Mat) : evolve true p R = H * evolve false p R * H := by
  simp [evolve, gate, H_star, Matrix.mul_assoc]

/-- The identity holds on arbitrary complex matrices, even off-diagonal
    blocks of a state on the qubit and an arbitrary reference system. -/
theorem twirl (f : Bool) (R : Mat) :
    (1/4:ℂ) • (∑ p : Mask, evolve f p R) = (R.trace / 2) • (1:Mat) := by
  have h : (∑ p : Mask, evolve f p R) = (2 * R.trace) • (1:Mat) := by
    cases f
    · exact twirl0 R
    · simp_rw [afterH]
      rw [← Finset.sum_mul, ← Finset.mul_sum, twirl0, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, H_sq]
  rw [h, smul_smul]
  congr 1
  ring

theorem gap {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (M : Model A B)
    (i : Axis) (s f : Bool) (p : Mask) :
    win M < (proj (question f i) (target i s f p) * evolve f p (proj i s)).trace.re := by
  rw [perfect, Complex.one_re]
  linarith [noncontextual_bound M]


section Ancilla
open scoped Kronecker
variable {D : Type*} [Fintype D] [DecidableEq D]
abbrev Joint (D : Type*) := Matrix (Fin 2 × D) (Fin 2 × D) ℂ
def block (R : Joint D) (a b : D) : Mat := Matrix.of fun i j => R (i,a) (j,b)
def jointAction (f : Bool) (p : Mask) (R : Joint D) : Joint D :=
  let U := gate f p ⊗ₖ (1 : Matrix D D ℂ)
  U * R * Uᴴ

lemma block_action (f : Bool) (p : Mask) (R : Joint D) (a b : D) (i j : Fin 2) :
    jointAction f p R (i,a) (j,b) = evolve f p (block R a b) i j := by
  simp only [jointAction, evolve, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
    block, Matrix.of_apply]
  simp [mul_ite, ite_mul]

/-- Equality for an arbitrary finite ancilla, including inputs entangled with it. -/
theorem ancilla (R : Joint D) :
    (∑ p : Mask, jointAction false p R) = ∑ p : Mask, jointAction true p R := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [Matrix.sum_apply, block_action]
  have h : (∑ p : Mask, evolve false p (block R a b)) =
      ∑ p : Mask, evolve true p (block R a b) := by
    rw [twirl0]
    simp_rw [afterH]
    rw [← Finset.sum_mul, ← Finset.mul_sum, twirl0, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, H_sq]
  simpa only [Matrix.sum_apply] using congrArg (fun A : Mat => A i j) h

end Ancilla

#print axioms ancilla
#print axioms unitary
#print axioms clifford
#print axioms eigenstate
#print axioms proj_valid
#print axioms complete
#print axioms twirl
#print axioms perfect
#print axioms gap
end ParityGame.Qubit
