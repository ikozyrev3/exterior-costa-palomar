module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import SteklovLean.WeakDeriv

@[expose] public section

/-!
# Mollification using only local weak identities

The reflected kernel is an admissible weak test whenever its support stays in
the original open domain. This gives genuine classical derivatives of the smooth
convolution without postulating a weak extension across a physical boundary.
-/

noncomputable section

open MeasureTheory Set Filter Function ContinuousLinearMap
open scoped Topology ContDiff Convolution

namespace SteklovLean.LocalWeakConvolution

open WeakDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The local weak identity can be tested against the reflected kernel
when that particular test is supported in the weak domain. -/
theorem convolution_comm_weakDeriv_on {f g : E → ℝ} {v : E} {U : Set E}
    (H : HasWeakLineDerivAtOn μ f g v U)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (x : E)
    (hs : tsupport (fun y ↦ φ (x - y)) ⊆ U) :
    ∫ y, f y * fderiv ℝ φ (x - y) v ∂μ = ∫ y, g y * φ (x - y) ∂μ := by
  have ht := H (fun y ↦ φ (x - y)) (contDiff_reflect x hφ) (hasCompactSupport_reflect x hφc) hs
  have he : (∫ y, f y * fderiv ℝ (fun z ↦ φ (x - z)) y v ∂μ) =
      -∫ y, f y * fderiv ℝ φ (x - y) v ∂μ := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact .of_forall fun y ↦ by dsimp only; rw [fderiv_reflect x hφ y v]; ring
  rw [he] at ht
  exact neg_injective ht

/-- Pointwise differentiation of a convolution uses the local weak
derivative whenever the reflected test kernel stays inside its domain. -/
theorem fderiv_convolution_eq_weakDeriv_on
    {f g : E → ℝ} (hf : LocallyIntegrable f μ) {v : E} {U : Set E}
    (H : HasWeakLineDerivAtOn μ f g v U)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (x : E)
    (hs : tsupport (fun y ↦ φ (x - y)) ⊆ U) :
    fderiv ℝ (f ⋆[lsmul ℝ ℝ, μ] φ) x v = (g ⋆[lsmul ℝ ℝ, μ] φ) x := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hd := hφc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hf hφ1 x
  rw [hd.fderiv, convolution_precompR_apply (L := lsmul ℝ ℝ) hf (hφc.fderiv ℝ)
    (hφ1.continuous_fderiv one_ne_zero) x v]
  exact convolution_comm_weakDeriv_on H hφ hφc x hs


end SteklovLean.LocalWeakConvolution
