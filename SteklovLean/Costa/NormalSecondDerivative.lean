module

public import SteklovLean.Costa.NormalDerivativeEnergy

@[expose] public section

/-! The normal component of the actual Gauss-normal Jacobi residual. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Manifold Filter InnerProductSpace Laplacian
open scoped Topology Manifold ContDiff RealInnerProductSpace

lemma costaGaussNormal_second_normal_pairing {z : ℂ} (hz : z ∈ costaRegularParameters) (v : ℂ) :
    inner ℝ (fderiv ℝ (fun y ↦ fderiv ℝ costaGaussNormal y v) z v) (costaGaussNormal z) =
      -‖fderiv ℝ costaGaussNormal z v‖ ^ 2 := by
  have hN := (contDiffAt_costaGaussNormal hz).differentiableAt (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ costaGaussNormal) z :=
    ((contDiffAt_costaGaussNormal hz).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hDv := hD.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
  have h := hDv.inner ℝ hN.hasFDerivAt
  have he : (fun y : ℂ ↦ inner ℝ (fderiv ℝ costaGaussNormal y v) (costaGaussNormal y))
      =ᶠ[𝓝 z] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [isOpen_costaRegularParameters.mem_nhds hz] with y hy
    exact costaGaussNormal_derivative_orthogonal hy v
  have hc : fderiv ℝ (fun _ : ℂ ↦ (0 : ℝ)) z = 0 := (hasFDerivAt_const (0 : ℝ) z).fderiv
  have hv := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) h.fderiv
  rw [he.fderiv_eq, hc] at hv
  simp only [zero_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, real_inner_self_eq_norm_sq] at hv
  have hread := congrArg (fun L : ℂ →L[ℝ] CostaAmbient ↦ L v) hDv.fderiv
  rw [← hread] at hv
  linarith

lemma costaGaussNormal_second_direction {z : ℂ} (hz : z ∈ costaRegularParameters) (v : ℂ) :
    fderiv ℝ (fun y ↦ fderiv ℝ costaGaussNormal y v) z v =
      fderiv ℝ (fderiv ℝ costaGaussNormal) z v v := by
  have hD : DifferentiableAt ℝ (fderiv ℝ costaGaussNormal) z :=
    ((contDiffAt_costaGaussNormal hz).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply hD (differentiableAt_const v)]
  simp

lemma costaGaussNormal_laplacian_normal_pairing {z : ℂ} (hz : z ∈ costaRegularParameters) :
    inner ℝ (laplacian costaGaussNormal z) (costaGaussNormal z) =
      -(‖fderiv ℝ costaGaussNormal z (1 : ℂ)‖ ^ 2 + ‖fderiv ℝ costaGaussNormal z I‖ ^ 2) := by
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply]
  change inner ℝ (fderiv ℝ (fderiv ℝ costaGaussNormal) z 1 1 +
    fderiv ℝ (fderiv ℝ costaGaussNormal) z I I) (costaGaussNormal z) = _
  rw [← costaGaussNormal_second_direction hz 1, ← costaGaussNormal_second_direction hz I,
    inner_add_left, costaGaussNormal_second_normal_pairing hz 1, costaGaussNormal_second_normal_pairing hz I]
  ring

lemma costaGaussNormal_jacobi_residual_normal_pairing (q : costaRegularTorusOpen) :
    let z := Quotient.out (q : CostaParameterTorus)
    inner ℝ (laplacian costaGaussNormal z +
      (costaConformalMetricFactor q * costaSquaredSecondFundamentalForm q) • costaGaussNormal z)
      (costaGaussNormal z) = 0 := by
  dsimp only
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, costaGaussNormal_norm,
    one_pow, mul_one, costaGaussNormal_laplacian_normal_pairing (costa_chart_center_regular q),
    costaGaussNormal_cover_energy]
  ring

lemma costaGaussNormal_jacobi_residual_mem_tangent (q : costaRegularTorusOpen) :
    let z := Quotient.out (q : CostaParameterTorus)
    laplacian costaGaussNormal z +
      (costaConformalMetricFactor q * costaSquaredSecondFundamentalForm q) • costaGaussNormal z ∈
      SteklovLean.ImmersionNormalProjection.tangentImage costaTorusC2Immersion q := by
  dsimp only
  have h : laplacian costaGaussNormal (Quotient.out (q : CostaParameterTorus)) +
      (costaConformalMetricFactor q * costaSquaredSecondFundamentalForm q) •
        costaGaussNormal (Quotient.out (q : CostaParameterTorus)) ∈
      (Submodule.span ℝ {costaUnitNormal q})ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
    have he : costaUnitNormal q = costaGaussNormal (Quotient.out (q : CostaParameterTorus)) :=
      costaTorusGaussNormal_eq_out q
    rw [he]
    exact costaGaussNormal_jacobi_residual_normal_pairing q
  rw [← costaNormalSpace_eq_span q, Submodule.orthogonal_orthogonal] at h
  exact h

end SteklovLean.Costa
