module

public import SteklovLean.Costa.IndexCostaNormalPatch

@[expose] public section

/-! Local Hausdorff-area control in the Costa covering coordinates. -/
noncomputable section
namespace SteklovLean.Costa
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal ContDiff RealInnerProductSpace


/-- The norm determinant in a two-dimensional orthonormal domain frame
is the square root of the Gram determinant. -/
theorem indexNormDet_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℂ →L[ℝ] E) (b : OrthonormalBasis (Fin 2) ℝ ℂ) :
    (L.toLinearMap.normDet : ℝ) = Real.sqrt
      (inner ℝ (L (b 0)) (L (b 0)) * inner ℝ (L (b 1)) (L (b 1)) -
        (inner ℝ (L (b 0)) (L (b 1)))^2) := by
  have hh := L.toLinearMap.normDet_sq_eq_det_gram b
  simp only [Matrix.det_fin_two, Matrix.gram_apply, ContinuousLinearMap.coe_coe] at hh
  rw [real_inner_comm (L (b 0)) (L (b 1))] at hh
  have he : (L.toLinearMap.normDet : ℝ)^2 =
      inner ℝ (L (b 0)) (L (b 0)) * inner ℝ (L (b 1)) (L (b 1)) -
        (inner ℝ (L (b 0)) (L (b 1)))^2 := by
    change (↑(L.toLinearMap.normDet ^ 2) : ℝ) = _ at hh
    simpa only [NNReal.coe_pow, pow_two] using hh
  rw [← he, Real.sqrt_sq L.toLinearMap.normDet_nonneg]


/-- Spatial derivative in the normalized Costa coordinate frame. -/
def costaIndexNormalizedPatchDeriv (q : costaRegularTorusOpen) (u : ℂ → ℝ) (s : ℝ) :
    ℂ →L[ℝ] CostaAmbient :=
  (Real.sqrt (costaConformalMetricFactor q))⁻¹ •
    fderiv ℝ (indexNormalPatch costaEuclideanCover costaGaussNormal u s)
      (Quotient.out (q : CostaParameterTorus))

theorem costaIndexNormalizedPatchDeriv_apply (q : costaRegularTorusOpen)
    (u : ℂ → ℝ) (s : ℝ) (i : Fin 2) :
    costaIndexNormalizedPatchDeriv q u s (Complex.orthonormalBasisOneI i) =
      fderiv ℝ (indexNormalPatch costaEuclideanCover costaGaussNormal u s)
        (Quotient.out (q : CostaParameterTorus)) (costaIndexCoverDirection q i) := by
  simp only [costaIndexNormalizedPatchDeriv, costaIndexCoverDirection,
    smul_apply, map_smul]

theorem costaIndexNormalPatch_normDet_hessian (q : costaRegularTorusOpen)
    (u : ℂ → ℝ) (hu : DifferentiableAt ℝ u (Quotient.out (q : CostaParameterTorus))) :
    deriv (deriv (fun s : ℝ ↦
      ((costaIndexNormalizedPatchDeriv q u s).toLinearMap.normDet : ℝ))) 0 =
      (fderiv ℝ u (Quotient.out (q : CostaParameterTorus)) (costaIndexCoverDirection q 0))^2 +
      (fderiv ℝ u (Quotient.out (q : CostaParameterTorus)) (costaIndexCoverDirection q 1))^2 -
      costaSquaredSecondFundamentalForm q * (u (Quotient.out (q : CostaParameterTorus)))^2 := by
  simp_rw [indexNormDet_gram _ Complex.orthonormalBasisOneI,
    costaIndexNormalizedPatchDeriv_apply]
  exact costaIndexCover_normalPatch_hessian q u hu


end SteklovLean.Costa
