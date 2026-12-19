module

public import Advantage
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-! Discrete Fourier sums. The phases are periodic in the real label t
    with period d. This also handles the outcome 0 on the closing edge. -/
noncomputable section
open Real
open scoped ComplexConjugate
namespace CycleWitness.Fourier

def phase (d : ℕ) (t : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * (2 * (π : ℂ) * Complex.I / d))

def S (d : ℕ) (t : ℝ) := ∑ j : Fin d, phase d (t * (j.val:ℝ))

variable {d : ℕ}

lemma zero (d : ℕ) : phase d 0 = 1 := by simp [phase]

lemma add (d : ℕ) (s t : ℝ) : phase d (s + t) = phase d s * phase d t := by
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma neg (d : ℕ) (t : ℝ) : phase d (-t) = conj (phase d t) := by
  simp [phase, ← Complex.exp_conj, map_ofNat, neg_div]

lemma sub (d : ℕ) (s t : ℝ) : phase d (s - t) = phase d s * conj (phase d t) := by
  rw [sub_eq_add_neg, add, neg]

lemma cancel (d : ℕ) (t : ℝ) : phase d t * conj (phase d t) = 1 := by
  rw [← sub, sub_self, zero]

lemma period (hd : 0 < d) (t : ℝ) : phase d (t + d) = phase d t := by
  have z : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h : phase d d = 1 := by
    unfold phase
    rw [Complex.ofReal_natCast, mul_div_cancel₀ _ z, Complex.exp_two_pi_mul_I]
  rw [add, h, mul_one]

lemma pow (d : ℕ) (t : ℝ) (a : ℕ) : phase d (t * a) = phase d t ^ a := by
  unfold phase
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, ← Complex.exp_nat_mul]
  congr 1
  ring

lemma geometric (d : ℕ) (t : ℝ) : S d t = ∑ j ∈ Finset.range d, phase d t ^ j := by
  unfold S
  simp_rw [pow]
  exact Fin.sum_univ_eq_sum_range (fun j => phase d t ^ j) d

lemma S_period (hd : 0 < d) (t : ℝ) : S d (t+d) = S d t := by
  rw [geometric, period hd, ← geometric]

lemma S_neg (d : ℕ) (t : ℝ) : S d (-t) = conj (S d t) := by
  simp [geometric, neg]

lemma orthogonal (j k : Fin d) (hne : j ≠ k) : S d ((j.val : ℝ)-k.val) = 0 := by
  have hd := Nat.zero_lt_of_lt j.isLt
  let z := Complex.exp (2 * (π : ℂ) * Complex.I / d)
  have prim : IsPrimitiveRoot z d := Complex.isPrimitiveRoot_exp d hd.ne'
  have root (a : ℕ) : phase d a = z ^ a := by
    unfold phase z
    rw [Complex.ofReal_natCast, Complex.exp_nat_mul]
  let q := phase d ((j.val : ℝ)-k.val)
  have nq : q ≠ 1 := by
    intro he
    unfold q at he
    have h : phase d j.val = phase d k.val := by
      rw [← sub_add_cancel (j.val:ℝ) (k.val:ℝ), add, he, one_mul]
    rw [root, root] at h
    exact hne (Fin.ext (prim.pow_inj j.isLt k.isLt h))
  have qd : q ^ d = 1 := by
    unfold q
    rw [sub, root, root, mul_pow, ← map_pow, pow_right_comm z j.val d,
      pow_right_comm z k.val d, prim.pow_eq_one]
    simp
  rw [geometric]
  apply (mul_eq_zero.mp ((geom_sum_mul q d).trans (sub_eq_zero.mpr qd))).resolve_right
  exact sub_ne_zero.mpr nq

lemma chord (x : ℝ) :
    ‖Complex.exp (2 * (x:ℂ) * Complex.I) - 1‖ = 2 * |sin x| := by
  let u := (x:ℂ) * Complex.I
  have h : Complex.exp (2 * (x:ℂ) * Complex.I) - 1 =
      Complex.exp u * (Complex.exp u - Complex.exp (-u)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    unfold u
    ring_nf
  have hs : |sin x| = ‖Complex.exp (-u) - Complex.exp u‖ / 2 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sin, Complex.sin,
        norm_div, norm_mul, Complex.norm_I, mul_one, neg_mul]
    simp [u]
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hs, norm_sub_rev]
  ring

lemma chord_phase (d : ℕ) (t : ℝ) :
    ‖phase d t - 1‖ = 2 * |sin (π*t / d)| := by
  rw [← chord]
  unfold phase
  push_cast
  congr 3
  ring

lemma amplitude (hd : 0 < d) {m : ℝ} (hm : 2 ≤ m) :
    (‖S d (1 / (2*m))‖ / d)^2 = ratio d m := by
  have dr : 0 < (d:ℝ) := by exact_mod_cast hd
  have dm : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have mm : 0 < m := by linarith
  let t := 1 / (2*m)
  let x := π/(2*m)
  have et : π*t = x := by unfold t x; ring
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < π := by
    unfold x; rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx hx'
  have hy : 0 < sin (x/d) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (lt_of_le_of_lt (div_le_self hx.le dm) hx')
  have h := congrArg norm (geom_sum_mul (phase d t) d)
  rw [norm_mul, ← geometric, ← pow, chord_phase d, chord_phase d, et, ← mul_assoc π t, et,
      mul_div_cancel_right₀ _ dr.ne', abs_of_pos hs, abs_of_pos hy] at h
  change (‖S d t‖ / d)^2 = (sin x / (d * sin (x/d)))^2
  congr 1
  field_simp
  linarith

#print axioms amplitude
#print axioms orthogonal
end CycleWitness.Fourier
