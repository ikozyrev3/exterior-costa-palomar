module

public import SteklovLean.Costa.LocalImmersion

@[expose] public section

/-! # Second derivatives of the actual primitive at the saddle -/
noncomputable section
namespace SteklovLean.Costa
open Filter
open scoped Topology


lemma saddleParametrization_coord_derivative_eventuallyEq (j : Fin 3) (v : ℂ) :
    (fun z ↦ fderiv ℝ (fun y ↦ saddleParametrization y j) z v) =ᶠ[𝓝 omega]
      (fun z ↦ (saddleDifferential z j * v).re) := by
  filter_upwards [Metric.ball_mem_nhds omega saddlePrimitiveRadius_pos] with z hz
  have h := (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp z
    (hasFDerivAt_saddleParametrization hz)
  have hd : fderiv ℝ (fun y ↦ saddleParametrization y j) z =
      (ContinuousLinearMap.proj j).comp (saddleRealDifferential z) := h.fderiv
  rw [hd]
  rfl

lemma saddleParametrization_coord_hessian_omega (j : Fin 3) (v w : ℂ) :
    fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ saddleParametrization y j) z v) omega w =
      (![0, 0, costaA / 2] j * v * w).re := by
  have he := (saddleParametrization_coord_derivative_eventuallyEq j v).fderiv_eq (𝕜 := ℝ)
  have hd := Complex.reCLM.hasFDerivAt.comp omega
    ((hasDerivAt_saddleDifferential j).mul_const v).complexToReal_fderiv
  change HasFDerivAt (fun z ↦ (saddleDifferential z j * v).re) _ omega at hd
  rw [he, hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
  rfl

end SteklovLean.Costa
