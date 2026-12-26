module

public import SteklovLean.Costa.LocalGraphRegularity
public import SteklovLean.Costa.OpenGraphImmersion
public import SteklovLean.Costa.SaddleGraphHessianTransport

@[expose] public section

/-! # Actual derivative transport from the primitive to its graph -/
noncomputable section
namespace SteklovLean.Costa
open Filter
open scoped Topology

lemma saddleGraphHeight_derivative_transport :
    ∀ᶠ z in 𝓝 omega, ∀ v : ℂ,
      fderiv ℝ saddleGraphHeight (saddleHorizontalCoordinate z)
        (fderiv ℝ saddleHorizontalCoordinate z v) = saddleRealDifferential z v 2 := by
  have hc : Tendsto saddleHorizontalCoordinate (𝓝 omega) (𝓝 (0 : ℂ)) := by
    simpa only [saddleHorizontalCoordinate_omega] using
      analyticAt_saddleHorizontalCoordinate_real.continuousAt.tendsto
  have hh := hc.eventually (analyticAt_saddleGraphHeight.eventually_analyticAt.mono
    (fun _ h ↦ h.differentiableAt))
  have he := saddleGraphHeight_comp_horizontal_eventuallyEq.fderiv (𝕜 := ℝ)
  filter_upwards [hh, he, Metric.ball_mem_nhds omega saddlePrimitiveRadius_pos] with z hf he hz
  have hx := hasFDerivAt_saddleParametrization hz
  have hH := horizontalProjection.hasFDerivAt.comp z hx
  have hv := (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp z hx
  rw [fderiv_comp z hf hH.differentiableAt] at he
  intro v
  have h := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) he
  have hvd : fderiv ℝ (fun y ↦ saddleParametrization y 2) z =
      (ContinuousLinearMap.proj 2).comp (saddleRealDifferential z) := hv.fderiv
  rw [hvd] at h
  exact h

lemma saddleHorizontalCoordinate_derivative_transport :
    ∀ᶠ z in 𝓝 omega, ∀ v : ℂ,
      fderiv ℝ saddleHorizontalCoordinate z v =
        horizontalProjection (saddleRealDifferential z v) := by
  filter_upwards [Metric.ball_mem_nhds omega saddlePrimitiveRadius_pos] with z hz v
  exact congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L v)
    (horizontalProjection.hasFDerivAt.comp z (hasFDerivAt_saddleParametrization hz)).fderiv

lemma saddleGraph_tangent_transport :
    ∀ᶠ z in 𝓝 omega, ∀ v : ℂ,
      graphAmbientEquiv (fderiv ℝ saddleHorizontalCoordinate z v,
        fderiv ℝ saddleGraphHeight (saddleHorizontalCoordinate z)
          (fderiv ℝ saddleHorizontalCoordinate z v)) =
        WithLp.toLp 2 (saddleRealDifferential z v) := by
  filter_upwards [saddleGraphHeight_derivative_transport,
    saddleHorizontalCoordinate_derivative_transport] with z hh hH v
  rw [hh, hH]
  ext j
  fin_cases j <;> simp [graphAmbientEquiv, graphLinearEquiv, horizontalProjection]


end SteklovLean.Costa
