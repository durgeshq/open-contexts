module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Strict score separation, including the dependence of the number of
    settings on the dimension. -/
noncomputable section
namespace CycleWitness
open Real

def settings (d : ℕ) := max 2 ((d+1)/2)

theorem settings_spec (d : ℕ) : 2 ≤ settings d ∧ d ≤ 2 * settings d := by
  unfold settings
  omega

def ratio (d m : ℝ) := (sin (π/(2*m)) / (d * sin ((π/(2*m))/d)))^2

lemma pi_sq : π^2 < 12 := by
  nlinarith [Real.pi_pos, Real.pi_lt_d2]

lemma sinc_lower (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1) :
    1 - x^2/3 ≤ (sin x / x)^2 := by
  have a : 1-x^2/6 ≤ sin x/x := by
    rw [le_div_iff₀ hx]
    nlinarith [Real.sin_ge_sub_cube hx.le]
  have b : 0 ≤ 1-x^2/6 := by nlinarith
  calc
    1 - x^2/3 ≤ (1-x^2/6)^2 := by nlinarith [sq_nonneg (x^2)]
    _ ≤ _ := pow_le_pow_left₀ b a 2

theorem gap (d m : ℝ) (hd : 1 ≤ d) (hm : 2 ≤ m) :
    1 - 1/(2*m) < ratio d m := by
  let x := π/(2*m)
  have dm : 0 < d := by linarith
  have mm : 0 < m := by linarith
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ 1 := by
    unfold x; rw [div_le_iff₀ (by positivity)]; linarith [Real.pi_lt_d2]
  have hxpi : x < π := by linarith [Real.pi_gt_three]
  have hy : 0 < x/d := by positivity
  have hypi : x/d < π := lt_of_le_of_lt (div_le_self hx.le hd) hxpi
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx hxpi
  have hsd : 0 < sin (x/d) := sin_pos_of_pos_of_lt_pi hy hypi
  have hden : d * sin (x/d) ≤ x := by
    calc
      d * sin (x/d) ≤ d * (x/d) := mul_le_mul_of_nonneg_left (sin_le hy.le) dm.le
      _ = x := by field_simp
  have he : x^2/3 < 1/(2*m) := by
    unfold x
    field_simp
    nlinarith [pi_sq]
  calc
    1 - 1/(2*m) < 1 - x^2/3 := by linarith
    _ ≤ (sin x / x)^2 := sinc_lower x hx hx'
    _ ≤ (sin x / (d * sin (x/d)))^2 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hs.le
        (mul_pos dm hsd) hden) 2

theorem lower_dim {k d m : ℕ} (hkd : k < d) (hm : d ≤ 2*m) :
    (k:ℝ)/d ≤ 1 - 1/(2*m) := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h1 : (k:ℝ)+1 ≤ d := by exact_mod_cast hkd
  have h2 : (d:ℝ) ≤ 2*m := by exact_mod_cast hm
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h1 hm'.le]

theorem threshold (d : ℕ) (hd : 2 ≤ d) :
    (∀ k : ℕ, k < d → (k:ℝ) / d ≤ 1 - 1 / (2 * (settings d:ℝ))) ∧
      1 - 1 / (2 * (settings d:ℝ)) < ratio d (settings d) := by
  obtain ⟨a,b⟩ := settings_spec d
  exact ⟨fun _ h => lower_dim h b, gap _ _
    (by exact_mod_cast (show 1 ≤ d by omega)) (by exact_mod_cast a)⟩

#print axioms threshold
end CycleWitness
