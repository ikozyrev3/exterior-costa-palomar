module

public import SteklovLean.Costa.ConformalTangentPairing
public import SteklovLean.Costa.NormalSecondDerivative

@[expose] public section

/-! Harmonic coordinate derivatives and differentiated normal orthogonality. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Manifold Filter InnerProductSpace Laplacian
open SteklovLean.ImmersionPullbackMetric
open scoped Topology ContDiff RealInnerProductSpace

lemma harmonicAt_costaEuclideanCover_direction {z : ℂ} (hz : z ∈ costaRegularParameters)
    (w : ℂ) : HarmonicAt (fun y ↦ fderiv ℝ costaEuclideanCover y w) z := by
  have ha (j : Fin 3) : HarmonicAt (fun y ↦ (saddleDifferential y j * w).re) z :=
    ((analyticOnNhd_costaDifferential j z hz).mul analyticAt_const).harmonicAt_re
  have hp : HarmonicAt (fun y ↦ fun j : Fin 3 ↦ (saddleDifferential y j * w).re) z :=
    harmonicAt_pi_three ha
  have he : (fun y ↦ fderiv ℝ costaEuclideanCover y w) =ᶠ[𝓝 z]
      (fun y ↦ costaAmbientCoordinates (fun j : Fin 3 ↦ (saddleDifferential y j * w).re)) := by
    filter_upwards [isOpen_costaRegularParameters.mem_nhds hz] with y hy
    rw [fderiv_costaEuclideanCover hy]
    rfl
  exact (harmonicAt_congr_nhds he).mpr (hp.comp_CLM costaAmbientCoordinates.toContinuousLinearMap)

lemma costaEuclideanCover_direction_second_trace_zero {z : ℂ}
    (hz : z ∈ costaRegularParameters) (w : ℂ) :
    let Y := fun y ↦ fderiv ℝ costaEuclideanCover y w
    fderiv ℝ (fun y ↦ fderiv ℝ Y y (1 : ℂ)) z 1 +
      fderiv ℝ (fun y ↦ fderiv ℝ Y y I) z I = 0 := by
  let Y := fun y ↦ fderiv ℝ costaEuclideanCover y w
  have hY := harmonicAt_costaEuclideanCover_direction hz w
  have hd : DifferentiableAt ℝ (fderiv ℝ Y) z :=
    (hY.1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hr (v : ℂ) : fderiv ℝ (fun y ↦ fderiv ℝ Y y v) z v =
      fderiv ℝ (fderiv ℝ Y) z v v := by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  change fderiv ℝ (fun y ↦ fderiv ℝ Y y 1) z 1 +
    fderiv ℝ (fun y ↦ fderiv ℝ Y y I) z I = 0
  rw [hr, hr]
  simpa [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply, Y]
    using hY.2.eq_of_nhds

set_option backward.isDefEq.respectTransparency false in
lemma costaGaussNormal_second_tangent_pairing {z : ℂ} (hz : z ∈ costaRegularParameters)
    (v w : ℂ) :
    let Y := fun y ↦ fderiv ℝ costaEuclideanCover y w
    inner ℝ (fderiv ℝ (fun y ↦ fderiv ℝ costaGaussNormal y v) z v) (Y z) +
      2 * inner ℝ (fderiv ℝ costaGaussNormal z v) (fderiv ℝ Y z v) +
      inner ℝ (costaGaussNormal z) (fderiv ℝ (fun y ↦ fderiv ℝ Y y v) z v) = 0 := by
  let Y := fun y ↦ fderiv ℝ costaEuclideanCover y w
  have hN := (contDiffAt_costaGaussNormal hz).differentiableAt (by simp)
  have hDN : DifferentiableAt ℝ (fderiv ℝ costaGaussNormal) z :=
    ((contDiffAt_costaGaussNormal hz).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hNv := hDN.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
  have hY := (harmonicAt_costaEuclideanCover_direction hz w).1.differentiableAt (by norm_num)
  have hDY : DifferentiableAt ℝ (fderiv ℝ Y) z :=
    ((harmonicAt_costaEuclideanCover_direction hz w).1.fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have hYv := hDY.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
  have hp := (hNv.inner ℝ hY.hasFDerivAt).add (hN.hasFDerivAt.inner ℝ hYv)
  have he : (fun y ↦ inner ℝ (fderiv ℝ costaGaussNormal y v) (Y y) +
      inner ℝ (costaGaussNormal y) (fderiv ℝ Y y v)) =ᶠ[𝓝 z] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [isOpen_costaRegularParameters.mem_nhds hz] with y hy
    dsimp only [Y]
    rw [costaGaussNormal_cover_weingarten hy w v]
    exact neg_add_cancel _
  have hc : fderiv ℝ (fun _ : ℂ ↦ (0 : ℝ)) z = 0 := (hasFDerivAt_const (0 : ℝ) z).fderiv
  have hv := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) hp.fderiv
  change (fderiv ℝ (fun y ↦ inner ℝ (fderiv ℝ costaGaussNormal y v) (Y y) +
    inner ℝ (costaGaussNormal y) (fderiv ℝ Y y v)) z) v = _ at hv
  rw [he.fderiv_eq, hc] at hv
  simp only [zero_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply] at hv
  have hreadN := congrArg (fun L : ℂ →L[ℝ] CostaAmbient ↦ L v) hNv.fderiv
  have hreadY := congrArg (fun L : ℂ →L[ℝ] CostaAmbient ↦ L v) hYv.fderiv
  simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add,
    ContinuousLinearMap.flip_apply] at hreadN hreadY hv
  rw [← hreadN, ← hreadY] at hv
  change inner ℝ (fderiv ℝ (fun y ↦ fderiv ℝ costaGaussNormal y v) z v) (Y z) +
    2 * inner ℝ (fderiv ℝ costaGaussNormal z v) (fderiv ℝ Y z v) +
    inner ℝ (costaGaussNormal z) (fderiv ℝ (fun y ↦ fderiv ℝ Y y v) z v) = 0
  linarith

set_option backward.isDefEq.respectTransparency false in
lemma costaGaussNormal_laplacian_tangent_pairing (q : costaRegularTorusOpen) (w : ℂ) :
    let z := Quotient.out (q : CostaParameterTorus)
    inner ℝ (laplacian costaGaussNormal z) (fderiv ℝ costaEuclideanCover z w) = 0 := by
  let z := Quotient.out (q : CostaParameterTorus)
  let Y := fun y ↦ fderiv ℝ costaEuclideanCover y w
  have hz := costa_chart_center_regular q
  have h0 := costaGaussNormal_second_tangent_pairing hz (1 : ℂ) w
  have hI := costaGaussNormal_second_tangent_pairing hz I w
  have ht := congrArg (fun Z ↦ inner ℝ (costaGaussNormal z) Z)
    (costaEuclideanCover_direction_second_trace_zero hz w)
  simp only [inner_add_right, inner_zero_right] at ht
  have hm := costaGaussNormal_weingarten_trace_cancellation_all q Complex.orthonormalBasisOneI w
  simp only [Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one] at hm
  have hD : DifferentiableAt ℝ (fderiv ℝ costaEuclideanCover) z :=
    ((contDiffAt_costaEuclideanCover hz).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hr (v : ℂ) : fderiv ℝ Y z v = fderiv ℝ (fderiv ℝ costaEuclideanCover) z v w := by
    dsimp only [Y]
    rw [fderiv_clm_apply hD (differentiableAt_const w)]
    simp
  dsimp only at h0 hI ht hm ⊢
  change inner ℝ (laplacian costaGaussNormal z) (Y z) = 0
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change inner ℝ (fderiv ℝ (fderiv ℝ costaGaussNormal) z 1 1 +
    fderiv ℝ (fderiv ℝ costaGaussNormal) z I I) (Y z) = 0
  rw [← costaGaussNormal_second_direction hz 1, ← costaGaussNormal_second_direction hz I,
    inner_add_left]
  rw [← hr 1, ← hr I] at hm
  linarith

set_option backward.isDefEq.respectTransparency false in
lemma costaGaussNormal_cover_jacobi (q : costaRegularTorusOpen) :
    let z := Quotient.out (q : CostaParameterTorus)
    laplacian costaGaussNormal z +
      (costaConformalMetricFactor q * costaSquaredSecondFundamentalForm q) • costaGaussNormal z = 0 := by
  let z := Quotient.out (q : CostaParameterTorus)
  let R := laplacian costaGaussNormal z +
    (costaConformalMetricFactor q * costaSquaredSecondFundamentalForm q) • costaGaussNormal z
  have hz := costa_chart_center_regular q
  have hR := costaGaussNormal_jacobi_residual_mem_tangent q
  change R ∈ LinearMap.range
    (SteklovLean.ImmersionInducedMetric.ambientDifferential costaTorusC2Immersion q).toLinearMap at hR
  rw [ambientDifferential_costaTorus, ← fderiv_costaEuclideanCover hz] at hR
  obtain ⟨w, hw⟩ := hR
  have hn : inner ℝ (costaGaussNormal z) (fderiv ℝ costaEuclideanCover z w) = 0 := by
    rw [fderiv_costaEuclideanCover hz]
    exact costaGaussNormal_orthogonal hz w
  have hp : inner ℝ R (fderiv ℝ costaEuclideanCover z w) = 0 := by
    dsimp only [R]
    rw [inner_add_left, real_inner_smul_left, hn, mul_zero, add_zero]
    exact costaGaussNormal_laplacian_tangent_pairing q w
  change fderiv ℝ costaEuclideanCover z w = R at hw
  rw [hw] at hp
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp hp

end SteklovLean.Costa
