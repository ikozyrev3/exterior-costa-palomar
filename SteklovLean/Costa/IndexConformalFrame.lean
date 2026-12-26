module

public import SteklovLean.ContGrad
public import SteklovLean.Costa.IndexCostaShape
public import SteklovLean.Costa.NormalLineGeometry
public import SteklovLean.Costa.SecondFundamentalPotential

@[expose] public section

/-! A concrete induced orthonormal frame on the regular Costa carrier. -/
noncomputable section
namespace SteklovLean.Costa
open Manifold Bundle
open scoped Manifold RealInnerProductSpace
open SteklovLean.ImmersionMinimalCoordinates
open SteklovLean.ImmersionPointwiseSecondFundamentalForm

def costaIndexFrameVector (q : costaRegularTorusOpen) (i : Fin 2) :
    TangentSpace 𝓘(ℝ, ℂ) q :=
  (Real.sqrt (costaConformalMetricFactor q))⁻¹ •
    (show TangentSpace 𝓘(ℝ, ℂ) q from ![(1 : ℂ), Complex.I] i)

set_option backward.isDefEq.respectTransparency false in
theorem costaIndexFrameVector_orthonormal (q : costaRegularTorusOpen) :
    letI := costaIntrinsicRiemannianBundle
    Orthonormal ℝ (costaIndexFrameVector q) := by
  let := costaIntrinsicRiemannianBundle
  apply orthonormal_iff_ite.mpr
  intro i j
  have hm (v w : TangentSpace 𝓘(ℝ, ℂ) q) :
      inner ℝ v w = costaConformalMetricFactor q *
        ((show ℂ from v).re * (show ℂ from w).re +
         (show ℂ from v).im * (show ℂ from w).im) :=
    pullbackInner_costaTorus q v w
  have hs := Real.sq_sqrt (le_of_lt (costaConformalMetricFactor_pos q))
  have hn := (Real.sqrt_pos.mpr (costaConformalMetricFactor_pos q)).ne'
  simp only [costaIndexFrameVector, real_inner_smul_left, real_inner_smul_right]
  fin_cases i <;> fin_cases j <;>
    rw [hm] <;> simp <;> field_simp <;> nlinarith

set_option backward.isDefEq.respectTransparency false in
def costaIndexConformalBasis (q : costaRegularTorusOpen) :
    letI := costaIntrinsicRiemannianBundle
    OrthonormalBasis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) q) := by
  let := costaIntrinsicRiemannianBundle
  let v := costaIndexFrameVector q
  have hv : Orthonormal ℝ v := costaIndexFrameVector_orthonormal q
  have hfin : Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℂ) q) = 2 := by
    change Module.finrank ℝ ℂ = 2
    exact Complex.finrank_real_complex
  exact OrthonormalBasis.mk hv
    (le_of_eq (hv.linearIndependent.span_eq_top_of_card_eq_finrank
      (by simp [hfin])).symm)

theorem costaIndexConformalBasis_apply (q : costaRegularTorusOpen) (i : Fin 2) :
    (letI := costaIntrinsicRiemannianBundle; costaIndexConformalBasis q i) =
      costaIndexFrameVector q i := by
  let := costaIntrinsicRiemannianBundle
  unfold costaIndexConformalBasis
  dsimp only
  simp only [OrthonormalBasis.coe_mk]

/-- The scalar shape in the concrete conformal orthonormal frame. -/
def costaIndexConformalShape (q : costaRegularTorusOpen) (i j : Fin 2) : ℝ :=
  costaIndexScalarShape q (costaIndexFrameVector q i) (costaIndexFrameVector q j)

theorem costaIndexConformalShape_symm (q : costaRegularTorusOpen) :
    costaIndexConformalShape q 1 0 = costaIndexConformalShape q 0 1 := by
  let := costaIntrinsicRiemannianBundle
  exact costaIndex_scalarShape_symm q _ _

theorem costaIndexConformalShape_norm (q : costaRegularTorusOpen) :
    (∑ i : Fin 2, ∑ j : Fin 2, (costaIndexConformalShape q i j)^2) =
      costaSquaredSecondFundamentalForm q := by
  let := costaIntrinsicRiemannianBundle
  have h := costaSquaredSecondFundamentalForm_eq_orthonormal_sum q (costaIndexConformalBasis q)
  simp only [costaIndexConformalBasis_apply] at h
  rw [← h]
  simp only [costaIndexConformalShape, costaIndexScalarShape,
    ambientPointwiseSecondFundamentalForm_apply, costaSecondFundamentalForm_norm_sq]

theorem costaIndexConformalShape_trace (q : costaRegularTorusOpen) :
    costaIndexConformalShape q 1 1 = -costaIndexConformalShape q 0 0 := by
  let := costaIntrinsicRiemannianBundle
  let b := costaIndexConformalBasis q
  let b₀ := SteklovLean.SecondOrderPre.pointwiseOrthonormalBasisFin2
    𝓘(ℝ, ℂ) Complex.finrank_real_complex q
  let B := ambientPointwiseSecondFundamentalForm costaTorusC2Immersion q
  let L := innerSL ℝ (costaUnitNormal q)
  let S := ((ContinuousLinearMap.compL ℝ (TangentSpace 𝓘(ℝ, ℂ) q)
    CostaAmbient ℝ) L).comp B
  have h0 : (∑ i : Fin 2, S (b₀ i) (b₀ i)) = 0 := by
    have h := congrArg (fun v : CostaAmbient ↦ inner ℝ (costaUnitNormal q) v)
      (costaIndex_shape_trace q)
    simpa only [Fin.sum_univ_two, S, B, L, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, innerSL_apply_apply, inner_add_right,
      inner_zero_right] using h
  have h : (∑ i : Fin 2, S (b i) (b i)) = 0 := by
    rw [costa_pullback_bilinear_trace q b S, ← costa_pullback_bilinear_trace q b₀ S]
    exact h0
  simp only [Fin.sum_univ_two, b, costaIndexConformalBasis_apply, S, B, L,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    innerSL_apply_apply] at h
  exact eq_neg_of_add_eq_zero_right h

def costaIndexConformalGradient (u : costaRegularTorusOpen → ℝ)
    (q : costaRegularTorusOpen) (i : Fin 2) : ℝ :=
  letI := costaIntrinsicRiemannianBundle
  inner ℝ (SteklovLean.ContGrad.grad 𝓘(ℝ, ℂ) u q) (costaIndexFrameVector q i)

/-- The cover-coordinate scalar second form in the specified directions. -/
def costaIndexCoverShape (z v w : ℂ) : ℝ :=
  inner ℝ (costaGaussNormal z)
    (fderiv ℝ (fun y ↦ fderiv ℝ costaEuclideanCover y v) z w)


set_option backward.isDefEq.respectTransparency false in
theorem costaIndexScalarShape_cover (q : costaRegularTorusOpen) (v w : ℂ) :
    costaIndexScalarShape q v w =
      costaIndexCoverShape (Quotient.out (q : CostaParameterTorus)) v w := by
  let := costaIntrinsicRiemannianBundle
  unfold costaIndexScalarShape
  rw [ambientPointwiseSecondFundamentalForm_apply]
  have hscalar := costaSecondFundamentalForm_scalar_in_chart q v w
  change inner ℝ (costaUnitNormal q)
    (pointwiseSecondFundamentalForm costaTorusC2Immersion q v w : CostaAmbient) = _ at hscalar
  rw [hscalar]
  unfold costaIndexCoverShape
  have hn : costaUnitNormal q = costaGaussNormal (Quotient.out (q : CostaParameterTorus)) := by
    change costaTorusGaussNormal (q : CostaParameterTorus) = _
    conv_lhs => rw [← Quotient.out_eq (q : CostaParameterTorus)]
    exact costaTorusGaussNormal_coe _
  rw [hn]
  have he := costa_immersionInChart_eventuallyEq q
  have hd : (fun z : ℂ ↦ fderiv ℝ
      (SteklovLean.ImmersionSecondFundamentalFormSymmetry.immersionInChart
        costaTorusC2Immersion q) z v) =ᶠ[nhds (Quotient.out (q : CostaParameterTorus))]
      (fun z ↦ fderiv ℝ costaEuclideanCover z v) := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with z hz
    rw [hz]
  rw [hd.fderiv_eq]


end SteklovLean.Costa


