module

public import SteklovLean.Costa.EndInversionDifferential
public import SteklovLean.Costa.EndInversionMinimalJet

@[expose] public section

/-! Exact component adapters for the first jet of the actual inverted-end graph.
The scalar polynomial jet package uses real coordinates; here those entries are
obtained from the actual Fréchet derivative of the article's source height. -/

noncomputable section
namespace SteklovLean.Costa

theorem inversionGradientOfFDeriv_re (L : ℂ →L[ℝ] ℝ) :
    (inversionGradientOfFDeriv L).re = L 1 := by
  have h := congrArg (fun d : ℂ →L[ℝ] ℝ => d 1)
    (innerSL_inversionGradientOfFDeriv L)
  simpa [innerSL_apply_apply] using h

theorem inversionGradientOfFDeriv_im (L : ℂ →L[ℝ] ℝ) :
    (inversionGradientOfFDeriv L).im = L Complex.I := by
  have h := congrArg (fun d : ℂ →L[ℝ] ℝ => d Complex.I)
    (innerSL_inversionGradientOfFDeriv L)
  simpa [innerSL_apply_apply] using h

theorem endInversionSourceGradient_re (a : ℝ) (y grad : ℂ) :
    (a • y + endInversionTangent y grad).re =
      a * y.re + (y.im ^ 2 - y.re ^ 2) * grad.re -
        2 * y.re * y.im * grad.im := by
  have hy : ‖y‖ ^ 2 = y.re ^ 2 + y.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  simp [endInversionTangent, hy, Complex.add_re, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, ← Complex.ofReal_pow]
  ring

theorem endInversionSourceGradient_im (a : ℝ) (y grad : ℂ) :
    (a • y + endInversionTangent y grad).im =
      a * y.im - 2 * y.re * y.im * grad.re +
        (y.re ^ 2 - y.im ^ 2) * grad.im := by
  have hy : ‖y‖ ^ 2 = y.re ^ 2 + y.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  simp [endInversionTangent, hy, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, ← Complex.ofReal_pow]
  ring

/-- The real coordinate derivative of the actual source height is the first
component of the article's transformed gradient. The source point is nonzero,
and regularity of `h` is required at its actual inverted point. -/
theorem endInversionGraphHeight_fderiv_re_eq_grad₁ {x : ℂ} (hx : x ≠ 0)
    (a b : ℝ) (h : ℂ → ℝ)
    (hh : ContDiffAt ℝ 1 h (endInversion x)) :
    fderiv ℝ (endInversionGraphHeight a b h) x 1 =
      EndInversionMinimalJet.grad₁ a (endInversion x).re (endInversion x).im
        (fderiv ℝ h (endInversion x) 1)
        (fderiv ℝ h (endInversion x) Complex.I) := by
  let L : ℂ →L[ℝ] ℝ := fderiv ℝ h (endInversion x)
  let grad : ℂ := inversionGradientOfFDeriv L
  have hsource := hasFDerivAt_endInversionGraphHeight_of_contDiffAt
    (E := ℂ) hx a b h hh
  have hfd := congrArg (fun d : ℂ →L[ℝ] ℝ => d 1) hsource.fderiv
  change fderiv ℝ (endInversionGraphHeight a b h) x 1 =
    inner ℝ (a • endInversion x +
      endInversionTangent (endInversion x) (inversionGradientOfFDeriv L)) 1 at hfd
  rw [hfd]
  rw [show inner ℝ
    (a • endInversion x + endInversionTangent (endInversion x) grad) 1 =
      (a • endInversion x + endInversionTangent (endInversion x) grad).re by simp]
  rw [endInversionSourceGradient_re, inversionGradientOfFDeriv_re,
    inversionGradientOfFDeriv_im]
  simp only [EndInversionMinimalJet.grad₁, EndInversionMinimalJet.p00,
    EndInversionMinimalJet.p01]
  ring

/-- The imaginary coordinate derivative of the actual source height is the
second component of the article's transformed gradient, under the same source
and regularity hypotheses. -/
theorem endInversionGraphHeight_fderiv_im_eq_grad₂ {x : ℂ} (hx : x ≠ 0)
    (a b : ℝ) (h : ℂ → ℝ)
    (hh : ContDiffAt ℝ 1 h (endInversion x)) :
    fderiv ℝ (endInversionGraphHeight a b h) x Complex.I =
      EndInversionMinimalJet.grad₂ a (endInversion x).re (endInversion x).im
        (fderiv ℝ h (endInversion x) 1)
        (fderiv ℝ h (endInversion x) Complex.I) := by
  let L : ℂ →L[ℝ] ℝ := fderiv ℝ h (endInversion x)
  let grad : ℂ := inversionGradientOfFDeriv L
  have hsource := hasFDerivAt_endInversionGraphHeight_of_contDiffAt
    (E := ℂ) hx a b h hh
  have hfd := congrArg (fun d : ℂ →L[ℝ] ℝ => d Complex.I) hsource.fderiv
  change fderiv ℝ (endInversionGraphHeight a b h) x Complex.I =
    inner ℝ (a • endInversion x +
      endInversionTangent (endInversion x) (inversionGradientOfFDeriv L)) Complex.I at hfd
  rw [hfd]
  rw [show inner ℝ
    (a • endInversion x + endInversionTangent (endInversion x) grad) Complex.I =
      (a • endInversion x + endInversionTangent (endInversion x) grad).im by
        simp
        ring]
  rw [endInversionSourceGradient_im, inversionGradientOfFDeriv_re,
    inversionGradientOfFDeriv_im]
  simp only [EndInversionMinimalJet.grad₂, EndInversionMinimalJet.p01,
    EndInversionMinimalJet.p11]
  ring

end SteklovLean.Costa
