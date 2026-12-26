module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries
public import SteklovLean.Costa.GaussNormal
public import SteklovLean.ImmersionNormalFieldDerivative

@[expose] public section

/-! Actual Costa unit-normal differentiation and the pointwise Weingarten identity. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Manifold Bundle Filter
open scoped Manifold Bundle ContDiff RealInnerProductSpace
open SteklovLean.ImmersionInducedMetric SteklovLean.ImmersionNormalProjection
open SteklovLean.ImmersionPointwiseSecondFundamentalForm

lemma costaUnitNormal_mem_normal (q : costaRegularTorusOpen) :
    costaUnitNormal q ∈ (tangentImage costaTorusC2Immersion q)ᗮ := by
  apply ((tangentImage costaTorusC2Immersion q).mem_orthogonal _).mpr
  rintro y ⟨v, rfl⟩
  rw [real_inner_comm]
  exact costaTorusGaussNormal_orthogonal q v

set_option backward.isDefEq.respectTransparency false in
lemma costaUnitNormal_weingarten (q : costaRegularTorusOpen)
    (v w : TangentSpace 𝓘(ℝ, ℂ) q) :
    inner ℝ (mvfderiv 𝓘(ℝ, ℂ) costaUnitNormal q w)
      (ambientDifferential costaTorusC2Immersion q v) =
      -inner ℝ (costaUnitNormal q)
        (pointwiseSecondFundamentalForm costaTorusC2Immersion q v w : CostaAmbient) := by
  have h := SteklovLean.ImmersionNormalFieldDerivative.inner_normalDerivative_pushforward
    costaTorusC2Immersion costaUnitNormal costaUnitNormal_mem_normal (tangentExtension q v) q
    (contMDiff_costaUnitNormal.mdifferentiableAt (by simp))
    (tangentExtension_mdifferentiableAt q v) w
  simpa only [tangentExtension_apply_self, pointwiseSecondFundamentalForm_apply,
    pointwiseSecondFundamentalFormNormalRaw_coe, pointwiseSecondFundamentalFormRaw] using h

lemma costaGaussNormal_derivative_orthogonal {z : ℂ} (hz : z ∈ costaRegularParameters) (v : ℂ) :
    inner ℝ (fderiv ℝ costaGaussNormal z v) (costaGaussNormal z) = 0 := by
  have hN := (contDiffAt_costaGaussNormal hz).differentiableAt (by simp)
  have h := hN.hasFDerivAt.inner ℝ hN.hasFDerivAt
  have he : (fun w : ℂ ↦ inner ℝ (costaGaussNormal w) (costaGaussNormal w)) = fun _ ↦ (1 : ℝ) := by
    funext w
    rw [real_inner_self_eq_norm_sq, costaGaussNormal_norm, one_pow]
  rw [he] at h
  have hv := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) h.fderiv
  have hc : fderiv ℝ (fun _ : ℂ ↦ (1 : ℝ)) z = 0 := (hasFDerivAt_const (1 : ℝ) z).fderiv
  rw [hc] at hv
  simp only [zero_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply] at hv
  simp only [real_inner_comm (fderiv ℝ costaGaussNormal z v)] at hv
  linarith

lemma costaGaussNormal_cover_weingarten {z : ℂ} (hz : z ∈ costaRegularParameters) (v w : ℂ) :
    inner ℝ (fderiv ℝ costaGaussNormal z w) (fderiv ℝ costaEuclideanCover z v) =
      -inner ℝ (costaGaussNormal z)
        (fderiv ℝ (fun y ↦ fderiv ℝ costaEuclideanCover y v) z w) := by
  have hN := (contDiffAt_costaGaussNormal hz).differentiableAt (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ costaEuclideanCover) z :=
    ((contDiffAt_costaEuclideanCover hz).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hvD := hD.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
  have h := hN.hasFDerivAt.inner ℝ hvD
  have he : (fun y : ℂ ↦ inner ℝ (costaGaussNormal y) (fderiv ℝ costaEuclideanCover y v))
      =ᶠ[nhds z] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [isOpen_costaRegularParameters.mem_nhds hz] with y hy
    rw [fderiv_costaEuclideanCover hy]
    exact costaGaussNormal_orthogonal hy v
  have hc : fderiv ℝ (fun _ : ℂ ↦ (0 : ℝ)) z = 0 := (hasFDerivAt_const (0 : ℝ) z).fderiv
  have heval := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L w) h.fderiv
  rw [he.fderiv_eq, hc] at heval
  simp only [zero_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply] at heval
  have hsecond := hvD.fderiv
  have hread := congrArg (fun L : ℂ →L[ℝ] CostaAmbient ↦ L w) hsecond
  rw [← hread] at heval
  linarith

end SteklovLean.Costa
