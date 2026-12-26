module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import SteklovLean.Costa.EndInversionLinearAlgebra

@[expose] public section

/-! The exact differential of Euclidean inversion away from its pole. -/

noncomputable section
namespace SteklovLean.Costa

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Riesz representative of a continuous linear functional, used to read
the derivative of the end height as a geometric gradient. -/
def inversionGradientOfFDeriv [CompleteSpace E] (L : E →L[ℝ] ℝ) : E :=
  (InnerProductSpace.toDual ℝ E).symm L

theorem innerSL_inversionGradientOfFDeriv [CompleteSpace E] (L : E →L[ℝ] ℝ) :
    innerSL ℝ (inversionGradientOfFDeriv L) = L := by
  ext u
  exact InnerProductSpace.toDual_symm_apply

/-- Euclidean inversion, written using scalar multiplication. -/
def endInversion (x : E) : E := (‖x‖ ^ 2)⁻¹ • x

/-- The graph height in inversion coordinates, expressed through the source
point `x` before setting `y = endInversion x`. -/
def endInversionGraphHeight (a b : ℝ) (h : E → ℝ) (x : E) : ℝ :=
  b + (((a / 2) • (fun z : E => Real.log (‖z‖ ^ 2)) +
    h ∘ endInversion) x)

/-- The same end written in the compactified coordinate `y`. -/
def endInversionCoordinateHeight (a b : ℝ) (h : E → ℝ) (y : E) : ℝ :=
  b + ((-(a / 2) * Real.log (‖y‖ ^ 2)) + h y)


theorem endInversionGraphHeight_eq_article (a b : ℝ) (h : E → ℝ) (x : E) :
    endInversionGraphHeight a b h x =
      a * Real.log ‖x‖ + b + h (endInversion x) := by
  change b + ((a / 2) * Real.log (‖x‖ ^ 2) + h (endInversion x)) = _
  rw [Real.log_pow]
  ring

omit [InnerProductSpace ℝ E] in
theorem endInversionCoordinateHeight_eq_article (a b : ℝ) (h : E → ℝ) (y : E) :
    endInversionCoordinateHeight a b h y =
      -a * Real.log ‖y‖ + b + h y := by
  change b + (-(a / 2) * Real.log (‖y‖ ^ 2) + h y) = _
  rw [Real.log_pow]
  ring

theorem endInversion_norm_sq {x : E} (hx : x ≠ 0) :
    ‖endInversion x‖ ^ 2 = (‖x‖ ^ 2)⁻¹ := by
  have hs : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  simp only [endInversion, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (‖x‖ : ℝ)))]
  field_simp [hs]

theorem endInversion_involutive {x : E} (hx : x ≠ 0) :
    endInversion (endInversion x) = x := by
  have hs : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  rw [endInversion, endInversion_norm_sq hx, endInversion]
  simp [smul_smul, inv_inv, mul_inv_cancel₀ hs]

theorem Real.log_norm_endInversion {x : E} (hx : x ≠ 0) :
    Real.log ‖endInversion x‖ = -Real.log ‖x‖ := by
  have hs : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hj := Real.log_pow ‖endInversion x‖ 2
  rw [endInversion_norm_sq hx, Real.log_inv] at hj
  norm_num at hj
  linarith

theorem endInversionCoordinateHeight_eq_sourceHeight {y : E} (hy : y ≠ 0)
    (a b : ℝ) (h : E → ℝ) :
    endInversionCoordinateHeight a b h y =
      endInversionGraphHeight a b h (endInversion y) := by
  rw [endInversionCoordinateHeight_eq_article,
    endInversionGraphHeight_eq_article, Real.log_norm_endInversion hy,
    endInversion_involutive hy]
  ring

/-- The explicit derivative of inversion at a nonzero point. -/
def endInversionFDeriv (x : E) : E →L[ℝ] E :=
  (‖x‖ ^ 2)⁻¹ • (1 : E →L[ℝ] E) -
    (2 * (‖x‖ ^ 2)⁻¹ ^ 2) • (innerSL ℝ x).smulRight x

theorem endInversionFDeriv_apply (x u : E) :
    endInversionFDeriv x u = (‖x‖ ^ 2)⁻¹ ^ 2 • endInversionTangent x u := by
  simp [endInversionFDeriv, endInversionTangent, smul_sub,
    smul_smul, innerSL_apply_apply]
  by_cases hx : x = 0
  · simp [hx]
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    field_simp [hn]

theorem inner_endInversion_left (x u : E) :
    inner ℝ (endInversion x) u = (‖x‖ ^ 2)⁻¹ * inner ℝ x u := by
  simp [endInversion, inner_smul_left]

theorem hasFDerivAt_endInversion {x : E} (hx : x ≠ 0) :
    HasFDerivAt endInversion (endInversionFDeriv x) x := by
  have hnorm : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hsquare : HasFDerivAt (fun z : E => ‖z‖ ^ 2)
      (2 • innerSL ℝ x) x := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-((‖x‖ ^ 2) ^ 2)⁻¹) (‖x‖ ^ 2) :=
    hasDerivAt_inv hnorm
  have hscalar : HasFDerivAt (fun z : E => (‖z‖ ^ 2)⁻¹)
      ((-((‖x‖ ^ 2) ^ 2)⁻¹) • (2 • innerSL ℝ x)) x :=
    hinv.comp_hasFDerivAt x hsquare
  have hmul := hscalar.smul (hasFDerivAt_id x)
  change HasFDerivAt (fun z : E => (‖z‖ ^ 2)⁻¹ • z)
    (endInversionFDeriv x) x
  convert hmul using 1
  · rfl
  · ext u
    simp [endInversionFDeriv, innerSL_apply_apply]
    module

/-- In the source coordinate `x`, the derivative of inversion is precisely
`P = |y|² I - 2yyᵀ` at the inverted coordinate `y = endInversion x`. -/
theorem endInversionFDeriv_eq_tangent_inverted {x : E} (hx : x ≠ 0) (u : E) :
    endInversionFDeriv x u = endInversionTangent (endInversion x) u := by
  rw [endInversionFDeriv_apply]
  simp only [endInversionTangent]
  rw [endInversion_norm_sq hx, inner_endInversion_left]
  simp only [endInversion]
  have hs : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have h1 : ((‖x‖ ^ 2)⁻¹) ^ 2 * ‖x‖ ^ 2 = (‖x‖ ^ 2)⁻¹ := by
    field_simp [hs]
  have h2 : ((‖x‖ ^ 2)⁻¹) ^ 2 * (2 * inner ℝ x u) =
      (2 * (‖x‖ ^ 2)⁻¹ * inner ℝ x u) * (‖x‖ ^ 2)⁻¹ := by
    field_simp [hs]
  simp only [smul_sub, smul_smul]
  rw [h1, h2]
  module

theorem endInversionFDeriv_selfAdjoint (x u v : E) :
    inner ℝ (endInversionFDeriv x u) v =
      inner ℝ u (endInversionFDeriv x v) := by
  rw [endInversionFDeriv_apply, endInversionFDeriv_apply]
  simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
  exact congrArg (fun r : ℝ => (‖x‖ ^ 2)⁻¹ ^ 2 * r)
    (endInversionTangent_selfAdjoint x u v)


theorem hasFDerivAt_endInversionGraphHeight {x : E} (hx : x ≠ 0)
    (a b : ℝ) (h : E → ℝ) (grad : E)
    (hh : HasFDerivAt h (innerSL ℝ grad) (endInversion x)) :
    HasFDerivAt (endInversionGraphHeight a b h)
      (innerSL ℝ (a • endInversion x + endInversionFDeriv x grad)) x := by
  have hs : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hnorm : HasFDerivAt (fun z : E => ‖z‖ ^ 2)
      (2 • innerSL ℝ x) x := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hlog : HasFDerivAt (fun z : E => Real.log (‖z‖ ^ 2))
      ((‖x‖ ^ 2)⁻¹ • (2 • innerSL ℝ x)) x := hnorm.log hs
  have hlogA := hlog.const_smul (a / 2)
  have hcomp := hh.comp x (hasFDerivAt_endInversion hx)
  have hsum := hlogA.add hcomp
  change HasFDerivAt (fun z : E => b +
    (((a / 2) • (fun w : E => Real.log (‖w‖ ^ 2)) +
      h ∘ endInversion) z))
    (innerSL ℝ (a • endInversion x + endInversionFDeriv x grad)) x
  have hderiv :
      (a / 2) • ((‖x‖ ^ 2)⁻¹ • (2 • innerSL ℝ x)) +
        (innerSL ℝ grad).comp (endInversionFDeriv x) =
      innerSL ℝ (a • endInversion x + endInversionFDeriv x grad) := by
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply]
    rw [inner_add_left, inner_smul_left,
      endInversionFDeriv_selfAdjoint x grad v, inner_endInversion_left]
    simp only [starRingEnd_apply, star_trivial]
    ring
  exact (hsum.const_add b).congr_fderiv hderiv

/-- Source-coordinate gradient formula from clause (i) of `lem:ends`. The
scalar derivative of `h` is represented explicitly by `grad`; the resulting
gradient is `a y + P grad` for `y = endInversion x`. -/
theorem hasFDerivAt_endInversionGraphHeight_articleGradient {x : E} (hx : x ≠ 0)
    (a b : ℝ) (h : E → ℝ) (grad : E)
    (hh : HasFDerivAt h (innerSL ℝ grad) (endInversion x)) :
    HasFDerivAt (endInversionGraphHeight a b h)
      (innerSL ℝ (a • endInversion x +
        endInversionTangent (endInversion x) grad)) x := by
  apply (hasFDerivAt_endInversionGraphHeight hx a b h grad hh).congr_fderiv
  congr 1
  rw [endInversionFDeriv_eq_tangent_inverted hx grad]

theorem hasFDerivAt_endInversionGraphHeight_of_hasFDerivAt
    [CompleteSpace E] {x : E} (hx : x ≠ 0) (a b : ℝ) (h : E → ℝ)
    (L : E →L[ℝ] ℝ)
    (hh : HasFDerivAt h L (endInversion x)) :
    HasFDerivAt (endInversionGraphHeight a b h)
      (innerSL ℝ (a • endInversion x + endInversionTangent (endInversion x)
        (inversionGradientOfFDeriv L))) x := by
  have hrep := innerSL_inversionGradientOfFDeriv L
  have hgrad : HasFDerivAt h
      (innerSL ℝ (inversionGradientOfFDeriv L)) (endInversion x) := by
    rw [hrep]
    exact hh
  exact hasFDerivAt_endInversionGraphHeight_articleGradient hx a b h
    (inversionGradientOfFDeriv L) hgrad

theorem hasFDerivAt_endInversionGraphHeight_of_contDiffAt
    [CompleteSpace E] {x : E} (hx : x ≠ 0) (a b : ℝ) (h : E → ℝ)
    (hh : ContDiffAt ℝ 1 h (endInversion x)) :
    HasFDerivAt (endInversionGraphHeight a b h)
      (innerSL ℝ (a • endInversion x + endInversionTangent (endInversion x)
        (inversionGradientOfFDeriv (fderiv ℝ h (endInversion x))))) x := by
  have hh' : HasFDerivAt h (fderiv ℝ h (endInversion x)) (endInversion x) :=
    (hh.differentiableAt (by norm_num)).hasFDerivAt
  exact hasFDerivAt_endInversionGraphHeight_of_hasFDerivAt hx a b h
    (fderiv ℝ h (endInversion x)) hh'


end SteklovLean.Costa
