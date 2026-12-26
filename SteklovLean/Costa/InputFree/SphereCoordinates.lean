module

public import SteklovLean.Costa.InputFree.TriangleSquare

@[expose] public section

/-!
# Sphere coordinates on the fundamental triangle

For `-1 < t < 1` and an angle `x` the point `costaSphereInv (t, x)` of the triangle is the
one where `℘'²` equals `a² (1+t)/(1-t) e^{2ix}`. Here `t` is the third component of the
Gauss map and `x` its longitude.
-/

noncomputable section
namespace SteklovLean.Costa
open Complex Set Metric Filter Topology

theorem hasDerivAt_costaSquare {z : ℂ} (hz : z ∉ squareLattice) :
    HasDerivAt costaSquare (2 * wpPrime z * (6 * wp z ^ 2 - 2 * e₁ ^ 2)) z := by
  have h := (hasDerivAt_wpPrime_regular hz).pow 2
  refine h.congr_deriv ?_
  norm_num

theorem costaSquare_deriv_ne_zero {z : ℂ} (hz : z ∈ costaTriangle) :
    2 * wpPrime z * (6 * wp z ^ 2 - 2 * e₁ ^ 2) ≠ 0 := by
  have h1 : wpPrime z ≠ 0 := fun h => costaSquare_ne_zero hz (by rw [costaSquare, h]; simp)
  refine mul_ne_zero (mul_ne_zero two_ne_zero h1) fun h => ?_
  obtain ⟨h2, h3⟩ := wp_quadrant hz
  rw [e₁_eq_ofReal] at h
  have := congrArg im h
  simp [pow_two] at this
  nlinarith [mul_pos h2 (neg_pos.mpr h3)]

/-- The inverse of `℘'²` on the triangle. -/
def costaSquareInv : ℂ → ℂ := Function.invFunOn costaSquare costaTriangle

theorem costaSquareInv_mem {σ : ℂ} (h : σ ∈ costaSquare '' costaTriangle) :
    costaSquareInv σ ∈ costaTriangle := Function.invFunOn_mem h

theorem costaSquare_inv {σ : ℂ} (h : σ ∈ costaSquare '' costaTriangle) :
    costaSquare (costaSquareInv σ) = σ := Function.invFunOn_eq h

theorem costaSquareInv_apply {z : ℂ} (h : z ∈ costaTriangle) :
    costaSquareInv (costaSquare z) = z :=
  costaSquare_injOn (costaSquareInv_mem ⟨z, h, rfl⟩) h (costaSquare_inv ⟨z, h, rfl⟩)

theorem hasDerivAt_costaSquareInv {σ : ℂ} (h : σ ∈ costaSquare '' costaTriangle) :
    HasDerivAt costaSquareInv (2 * wpPrime (costaSquareInv σ) *
      (6 * wp (costaSquareInv σ) ^ 2 - 2 * e₁ ^ 2))⁻¹ σ := by
  have hz := costaSquareInv_mem h
  have hr := costaTriangle_regular hz
  have hs : HasStrictDerivAt costaSquare _ (costaSquareInv σ) :=
    ((analyticOnNhd_costaSquare _ hr).contDiffAt (n := 1)).hasStrictDerivAt'
      (hasDerivAt_costaSquare hr) (by norm_num)
  have hl := hs.to_localInverse (costaSquare_deriv_ne_zero hz)
  rw [costaSquare_inv h] at hl
  refine hl.hasDerivAt.congr_of_eventuallyEq ?_
  have h1 := hs.eventually_right_inverse (costaSquare_deriv_ne_zero hz)
  have h2 := hl.hasDerivAt.continuousAt.tendsto
  have h3 : hs.localInverse costaSquare _ _ (costaSquare_deriv_ne_zero hz) σ = costaSquareInv σ := by
    have := (hs.hasStrictFDerivAt_equiv (costaSquare_deriv_ne_zero hz)).localInverse_apply_image
    rw [costaSquare_inv h] at this
    exact this
  rw [h3] at h2
  rw [costaSquare_inv h] at h1
  filter_upwards [h1, h2 (isOpen_costaTriangle.mem_nhds hz)] with τ h4 h5
  have h6 := costaSquareInv_apply h5
  rwa [h4] at h6

/-- The value of `℘'²` at the point with coordinates `(t, x)`. -/
def costaSphereValue (p : ℝ × ℝ) : ℂ :=
  ((costaA.re ^ 2 * ((1 + p.1) / (1 - p.1)) : ℝ) : ℂ) * exp (2 * p.2 * I)

def costaSphereInv (p : ℝ × ℝ) : ℂ := costaSquareInv (costaSphereValue p)

/-- The coordinate domain: two rectangles. -/
def costaRectangleA : Set (ℝ × ℝ) := Ioo (-1) 1 ×ˢ Ioo (Real.pi/2) Real.pi
def costaRectangleB : Set (ℝ × ℝ) := Ioo (-1) 1 ×ˢ Ioo (Real.pi/4) (Real.pi/2)

theorem sphere_factor_pos {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) :
    0 < costaA.re ^ 2 * ((1 + t) / (1 - t)) :=
  mul_pos (pow_pos costaA_re_pos 2) (div_pos (by linarith [ht.1]) (by linarith [ht.2]))

theorem costaSphereValue_re_im (p : ℝ × ℝ) :
    (costaSphereValue p).re = costaA.re ^ 2 * ((1 + p.1) / (1 - p.1)) * Real.cos (2 * p.2) ∧
    (costaSphereValue p).im = costaA.re ^ 2 * ((1 + p.1) / (1 - p.1)) * Real.sin (2 * p.2) := by
  have h : exp (2 * p.2 * I) = Real.cos (2*p.2) + Real.sin (2*p.2) * I := by
    rw [exp_mul_I, ofReal_cos, ofReal_sin]; push_cast; rfl
  rw [costaSphereValue, h]
  constructor
  · rw [re_ofReal_mul, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
  · rw [im_ofReal_mul, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]

theorem costaSphereValue_A {p : ℝ × ℝ} (hp : p ∈ costaRectangleA) : (costaSphereValue p).im < 0 := by
  rw [(costaSphereValue_re_im p).2]
  refine mul_neg_of_pos_of_neg (sphere_factor_pos hp.1) ?_
  have := Real.sin_pos_of_pos_of_lt_pi (x := 2*p.2 - Real.pi) (by linarith [hp.2.1]) (by linarith [hp.2.2])
  rw [Real.sin_sub_pi] at this
  linarith

theorem costaSphereValue_B {p : ℝ × ℝ} (hp : p ∈ costaRectangleB) :
    0 < (costaSphereValue p).im ∧ (costaSphereValue p).re < 0 := by
  rw [(costaSphereValue_re_im p).2, (costaSphereValue_re_im p).1]
  have hπ := Real.pi_pos
  exact ⟨mul_pos (sphere_factor_pos hp.1)
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hp.2.1]) (by linarith [hp.2.2])),
    mul_neg_of_pos_of_neg (sphere_factor_pos hp.1)
      (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hp.2.1]) (by linarith [hp.2.2]))⟩

theorem costaSphereValue_mem {p : ℝ × ℝ} (hp : p ∈ costaRectangleA ∪ costaRectangleB) :
    costaSphereValue p ∈ costaSquare '' costaTriangle := by
  rcases hp with hp | hp
  · exact costaSquare_surj_lower (costaSphereValue_A hp)
  · exact costaSquare_surj_second (costaSphereValue_B hp).1 (costaSphereValue_B hp).2

theorem costaSphereInv_mem {p : ℝ × ℝ} (hp : p ∈ costaRectangleA ∪ costaRectangleB) :
    costaSphereInv p ∈ costaTriangle := costaSquareInv_mem (costaSphereValue_mem hp)

theorem costaSquare_sphereInv {p : ℝ × ℝ} (hp : p ∈ costaRectangleA ∪ costaRectangleB) :
    costaSquare (costaSphereInv p) = costaSphereValue p := costaSquare_inv (costaSphereValue_mem hp)

/-- The factor `2S/S'`, with `S = ℘'²`. -/
def costaSphereScale (z : ℂ) : ℂ := wpPrime z / (6 * wp z ^ 2 - 2 * e₁ ^ 2)

theorem hasDerivAt_sphereValue_fst {p : ℝ × ℝ} (hp : p.1 ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (fun t : ℝ => costaSphereValue (t, p.2))
      (costaSphereValue p * ((2 / (1 - p.1^2) : ℝ) : ℂ)) p.1 := by
  have h1 : (1:ℝ) - p.1 ≠ 0 := by linarith [hp.2]
  have h2 : (1:ℝ) + p.1 ≠ 0 := by linarith [hp.1]
  have h3 : (1:ℝ) - p.1^2 ≠ 0 := by
    rw [show (1:ℝ) - p.1^2 = (1 - p.1) * (1 + p.1) by ring]; exact mul_ne_zero h1 h2
  have hd : HasDerivAt (fun t : ℝ => costaA.re ^ 2 * ((1 + t) / (1 - t)))
      (costaA.re ^ 2 * ((1 + p.1) / (1 - p.1)) * (2 / (1 - p.1^2))) p.1 := by
    have := ((((hasDerivAt_id p.1).const_add 1).div ((hasDerivAt_id p.1).const_sub 1) h1).const_mul
      (costaA.re ^ 2))
    refine this.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have := hd.ofReal_comp.mul_const (exp (2 * p.2 * I))
  refine this.congr_deriv ?_
  rw [costaSphereValue]; push_cast; ring

theorem hasDerivAt_sphereValue_snd (p : ℝ × ℝ) :
    HasDerivAt (fun x : ℝ => costaSphereValue (p.1, x)) (costaSphereValue p * (2 * I)) p.2 := by
  have h1 : HasDerivAt (fun x : ℝ => (2 * (x : ℂ) * I)) (2 * I) p.2 := by
    have := ((hasDerivAt_id p.2).ofReal_comp.const_mul (2:ℂ)).mul_const I
    simpa using this
  refine (h1.cexp.const_mul
    (((costaA.re ^ 2 * ((1 + p.1) / (1 - p.1)) : ℝ) : ℂ))).congr_deriv ?_
  rw [costaSphereValue]; ring

theorem sphereInv_scale {p : ℝ × ℝ} (hp : p ∈ costaRectangleA ∪ costaRectangleB) (c : ℂ) :
    (2 * wpPrime (costaSphereInv p) * (6 * wp (costaSphereInv p) ^ 2 - 2 * e₁ ^ 2))⁻¹ *
      (costaSphereValue p * (2 * c)) = c * costaSphereScale (costaSphereInv p) := by
  have h := costaSquare_deriv_ne_zero (costaSphereInv_mem hp)
  have h1 := left_ne_zero_of_mul h
  have h2 := right_ne_zero_of_mul h
  have h3 := right_ne_zero_of_mul h1
  rw [← costaSquare_sphereInv hp, costaSquare, costaSphereScale]
  field_simp

theorem hasDerivAt_sphereInv_fst {p : ℝ × ℝ} (hp : p ∈ costaRectangleA ∪ costaRectangleB) :
    HasDerivAt (fun t : ℝ => costaSphereInv (t, p.2))
      (((1 / (1 - p.1^2) : ℝ) : ℂ) * costaSphereScale (costaSphereInv p)) p.1 := by
  have hp1 : p.1 ∈ Ioo (-1:ℝ) 1 := by rcases hp with h | h <;> exact h.1
  have h := (hasDerivAt_costaSquareInv (costaSphereValue_mem hp)).comp p.1
    (hasDerivAt_sphereValue_fst hp1)
  refine h.congr_deriv ?_
  rw [← sphereInv_scale hp]
  congr 2
  push_cast; ring

theorem hasDerivAt_sphereInv_snd {p : ℝ × ℝ} (hp : p ∈ costaRectangleA ∪ costaRectangleB) :
    HasDerivAt (fun x : ℝ => costaSphereInv (p.1, x)) (I * costaSphereScale (costaSphereInv p)) p.2 := by
  have h := (hasDerivAt_costaSquareInv (costaSphereValue_mem hp)).comp p.2
    (hasDerivAt_sphereValue_snd p)
  exact h.congr_deriv (sphereInv_scale hp I)

end SteklovLean.Costa
