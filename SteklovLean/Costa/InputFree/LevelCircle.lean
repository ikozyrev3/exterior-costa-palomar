module

public import Mathlib.Tactic

@[expose] public section

/-!
# The Gauss map on a level circle of the height

In the coordinate
`q = (℘-e₁)/(℘+e₁)` the height is a multiple of `log |q|` and `℘'²` is a positive multiple of
`q(1+q)/(1-q)³`, hence of `q(1+q)(1-q̄)³` by a positive factor.
On a circle `|q| = r < 1` its imaginary part changes sign at most once in the half circle.
-/

noncomputable section
namespace SteklovLean.Costa.InputFree
open Complex

theorem cubic_in_q {e p q : ℂ} (hq : q ≠ 1) (hp : p = e * (1 + q) / (1 - q)) :
    4 * p^3 - 4 * e^2 * p = 16 * e^3 * (q * (1 + q) / (1 - q)^3) := by
  have h : (1 - q) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  subst hp
  field_simp
  ring

theorem levelCircle_im (r θ : ℝ) :
    ((r * exp (θ * I)) * (1 + r * exp (θ * I)) * (1 - r * exp (-θ * I))^3).im =
      r * Real.sin θ * (1 - 6*r^2 + r^4 + 2*r*(1 + r^2) * Real.cos θ) := by
  have h1 : exp (θ * I) = Real.cos θ + Real.sin θ * I := by
    rw [exp_mul_I, ofReal_cos, ofReal_sin]
  have h2 : exp (-θ * I) = Real.cos θ - Real.sin θ * I := by
    rw [exp_mul_I, Complex.cos_neg, Complex.sin_neg, ofReal_cos, ofReal_sin]; ring
  rw [h1, h2]
  have hs := Real.sin_sq_add_cos_sq θ
  generalize Real.cos θ = c at *
  generalize Real.sin θ = s at *
  have hs' : s^2 = 1 - c^2 := by linarith
  simp only [pow_succ, pow_zero, one_mul, mul_im, mul_re, add_im, add_re, sub_im, sub_re,
    ofReal_re, ofReal_im, one_re, one_im, I_re, I_im]
  ring_nf
  have h3 : s^3 = s * (1 - c^2) := by rw [← hs']; ring
  have h5 : s^5 = s * (1 - c^2)^2 := by rw [← hs']; ring
  simp only [h3, h5]
  ring

/-- **One sign change**: once the imaginary part is not positive, it stays negative. -/
theorem levelCircle_im_neg {r θ θ' : ℝ} (hr : 0 < r) (h0 : 0 < θ) (h : θ < θ') (hπ : θ' < Real.pi)
    (hn : ((r * exp (θ * I)) * (1 + r * exp (θ * I)) * (1 - r * exp (-θ * I))^3).im ≤ 0) :
    ((r * exp (θ' * I)) * (1 + r * exp (θ' * I)) * (1 - r * exp (-θ' * I))^3).im < 0 := by
  rw [levelCircle_im] at hn ⊢
  have hs := mul_pos hr (Real.sin_pos_of_pos_of_lt_pi h0 (h.trans hπ))
  have hs' := mul_pos hr (Real.sin_pos_of_pos_of_lt_pi (h0.trans h) hπ)
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le hπ.le h
  have h1 := nonpos_of_mul_nonpos_right hn hs
  refine mul_neg_of_pos_of_neg hs' (lt_of_lt_of_le ?_ h1)
  have : 0 < 2 * r * (1 + r^2) := by positivity
  nlinarith [mul_lt_mul_of_pos_left hc this]

end SteklovLean.Costa.InputFree
