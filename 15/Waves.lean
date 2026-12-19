module

public import Phase
public import Dimension

@[expose] public section

/-! The complete channel calculation, including off-diagonal matrix entries.
    We keep the phase vectors unnormalized and divide their outer product by d. -/
noncomputable section
open Matrix
open scoped ComplexOrder ComplexConjugate
namespace CycleWitness.Fourier

def wave (d : ℕ) (t : ℝ) (j : Fin d) := phase d (t * j.val)
def gate (d : ℕ) (t : ℝ) : Mat d := diagonal (wave d t)
def channel (d : ℕ) (t : ℝ) (A : Mat d) : Mat d := gate d t * A * (gate d t)ᴴ

def proj (d : ℕ) (t : ℝ) : Mat d :=
  (d:ℂ)⁻¹ • vecMulVec (wave d t) (star (wave d t))

variable {d : ℕ}

theorem unitary (d : ℕ) (t : ℝ) :
    (gate d t)ᴴ * gate d t = 1 ∧ gate d t * (gate d t)ᴴ = 1 := by
  unfold gate
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
  constructor
  · simp only [Pi.star_apply, Complex.star_def, wave, mul_comm (conj _), cancel, diagonal_one]
  · simp only [Pi.star_apply, Complex.star_def, wave, cancel, diagonal_one]

theorem channel_entry (t : ℝ) (A : Mat d) (j k : Fin d) :
    channel d t A j k = phase d (t * ((j.val:ℝ)-k.val)) * A j k := by
  unfold channel gate
  rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul, Pi.star_apply, Complex.star_def,
    mul_sub, sub]
  unfold wave
  ring

lemma entry (t : ℝ) (j k : Fin d) :
    proj d t j k = (d:ℂ)⁻¹ * phase d (t * ((j.val:ℝ)-k.val)) := by
  simp only [proj, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, Pi.star_apply, wave,
    Complex.star_def, mul_sub, sub]

lemma sum_entry (t : ℝ) (j k : Fin d) :
    (∑ a : Fin d, phase d (((a.val:ℝ)+t)*((j.val:ℝ)-k.val))) =
      if j = k then (d:ℂ) else 0 := by
  by_cases h : j = k
  · subst k; simp [zero]
  · have aux (a : Fin d) :
        phase d (((a.val:ℝ)+t)*((j.val:ℝ)-k.val)) =
          phase d (((j.val:ℝ)-k.val)*a.val) * phase d (t*((j.val:ℝ)-k.val)) := by
      rw [add_mul, mul_comm (a.val:ℝ), add]
    simp_rw [aux]
    rw [← Finset.sum_mul, ite_eq_right h]
    exact mul_eq_zero_of_left (orthogonal j k h) _

theorem dephasing (hd : 0 < d) (t : ℝ) (A : Mat d) :
    (d:ℂ)⁻¹ • (∑ a : Fin d, channel d (a.val+t) A) = diagonal (fun i => A i i) := by
  have z : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  ext j k
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, channel_entry,
    ← Finset.sum_mul, sum_entry, diagonal_apply]
  split <;> simp_all

theorem input (hd : 0 < d) (t : ℝ) : State (proj d t) := by
  have z : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  constructor
  · have h : 0 ≤ (d:ℂ)⁻¹ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
      exact Complex.nonneg_iff.mpr ⟨by simp, by simp⟩
    exact (posSemidef_vecMulVec_self_star (wave d t)).smul h
  · simp [Matrix.trace, entry, zero, z]

theorem measurement (hd : 0 < d) (t : ℝ) :
    Povm (fun b : Fin d => proj d (b.val + t)) := by
  have z : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨fun b => (input hd _).1, ?_⟩
  ext j k
  simp only [Matrix.sum_apply, entry, ← Finset.mul_sum, sum_entry, Matrix.one_apply]
  split <;> simp [z]

theorem output (d : ℕ) (t : ℝ) : channel d t (proj d 0) = proj d t := by
  ext j k
  rw [channel_entry, entry, entry, zero_mul, zero]
  ring

theorem projective (hd : 0 < d) (t : ℝ) : proj d t * proj d t = proj d t := by
  have z : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  ext j l
  rw [Matrix.mul_apply]
  have h (k : Fin d) : proj d t j k * proj d t k l = (d:ℂ)⁻¹ * proj d t j l := by
    rw [entry, entry, entry, mul_mul_mul_comm, ← add]
    rw [show t * ((j.val:ℝ)-k.val) + t * ((k.val:ℝ)-l.val) =
      t * ((j.val:ℝ)-l.val) by ring, mul_assoc]
  simp_rw [h]
  simp [z]

lemma product_trace (s t : ℝ) :
    (proj d s * proj d t).trace = (d:ℂ)⁻¹ * (d:ℂ)⁻¹ *
      (S d (t-s) * conj (S d (t-s))) := by
  have h (j k : Fin d) :
      proj d s j k * proj d t k j =
        (d:ℂ)⁻¹ * (d:ℂ)⁻¹ * (conj (phase d ((t-s)*j.val)) * phase d ((t-s)*k.val)) := by
    rw [entry, entry, mul_mul_mul_comm, ← add,
        show s * ((j.val:ℝ)-k.val) + t * ((k.val:ℝ)-j.val) =
          -((t-s)*j.val) + (t-s)*k.val by ring, add, neg]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, h, ← Finset.mul_sum,
    ← Finset.sum_mul, ← map_sum, S]
  ring

theorem overlap (d : ℕ) (s t : ℝ) :
    born (proj d t) (proj d s) = (‖S d (t-s)‖ / d)^2 := by
  rw [born, product_trace, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  ring

#print axioms projective
#print axioms overlap
#print axioms unitary
#print axioms input
#print axioms measurement
#print axioms output
#print axioms dephasing

end CycleWitness.Fourier
