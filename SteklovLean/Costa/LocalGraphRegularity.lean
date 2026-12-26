module

public import SteklovLean.Costa.SaddleQuartic

@[expose] public section

/-!
# Real analyticity of the actual local saddle graph

The primitive, horizontal inverse and graph height are the previously
constructed maps. All assertions concern their germs at ω or zero;
no global period or geometric regularity conclusion is assumed.
-/
noncomputable section
namespace SteklovLean.Costa
open Complex Metric

lemma analyticAt_saddleParametrization_real :
    AnalyticAt ℝ saddleParametrization omega := by
  apply AnalyticAt.pi
  intro j
  have hp : AnalyticAt ℝ (fun z ↦ saddlePrimitive z j) omega :=
    (analyticAt_saddlePrimitive_coord j).restrictScalars
  exact Complex.reCLM.analyticAt _ |>.comp hp

lemma analyticAt_saddleHorizontalCoordinate_real :
    AnalyticAt ℝ saddleHorizontalCoordinate omega :=
  (horizontalProjection.analyticAt _).comp analyticAt_saddleParametrization_real

lemma analyticAt_saddleHorizontalInverse_real :
    AnalyticAt ℝ (saddleHorizontalChart.symm : ℂ → ℂ) 0 := by
  apply saddleHorizontalChart.analyticAt_symm (i := saddleHorizontalLinearEquiv)
    zero_mem_saddleHorizontalChart_target
  · simpa only [saddleHorizontalChart_symm_zero, saddleHorizontalChart_coe] using
      analyticAt_saddleHorizontalCoordinate_real
  · simpa only [saddleHorizontalChart_symm_zero, saddleHorizontalChart_coe] using
      hasFDerivAt_saddleHorizontalCoordinate.fderiv

lemma analyticAt_saddleGraphHeight : AnalyticAt ℝ saddleGraphHeight 0 := by
  have hz : AnalyticAt ℝ (fun z ↦ saddleParametrization z 2) omega :=
    ((ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).analyticAt _).comp
      analyticAt_saddleParametrization_real
  rw [← saddleHorizontalChart_symm_zero] at hz
  exact hz.comp analyticAt_saddleHorizontalInverse_real

lemma contDiffAt_saddleGraphHeight (n : ℕ) : ContDiffAt ℝ n saddleGraphHeight 0 :=
  analyticAt_saddleGraphHeight.contDiffAt

lemma hasFDerivAt_saddleGraphHeight_zero :
    HasFDerivAt saddleGraphHeight (0 : ℂ →L[ℝ] ℝ) 0 := by
  have hx := (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp omega
    (hasFDerivAt_saddleParametrization (mem_ball_self saddlePrimitiveRadius_pos))
  have hi := hasStrictFDerivAt_saddleHorizontalInverse.hasFDerivAt
  have hx' : HasFDerivAt (fun z ↦ saddleParametrization z 2)
      ((ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).comp (saddleRealDifferential omega))
      (saddleHorizontalChart.symm 0) := by
    rw [saddleHorizontalChart_symm_zero]
    convert! hx using 1
  have hc := hx'.comp 0 hi
  convert! hc using 1
  ext w
  simp [saddleRealDifferential_omega_apply]

lemma fderiv_saddleGraphHeight_zero : fderiv ℝ saddleGraphHeight 0 = 0 :=
  hasFDerivAt_saddleGraphHeight_zero.fderiv

end SteklovLean.Costa
