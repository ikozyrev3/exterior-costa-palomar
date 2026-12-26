module

public import SteklovLean.Costa.JacobiOperator
public import SteklovLean.Costa.NormalTangentialLaplacian

@[expose] public section

/-! The genuine bounded translation components solve the geometric Jacobi equation. -/
noncomputable section
namespace SteklovLean.Costa
open Manifold Filter InnerProductSpace Laplacian
open scoped Topology RealInnerProductSpace

lemma costaTranslationNormalComponent_cover (a : CostaAmbient) {z : ℂ}
    (hz : z ∈ costaRegularParameters) :
    costaScalarCoverReadout (costaTranslationNormalComponent a) z =
      inner ℝ (costaGaussNormal z) a := by
  simp only [costaScalarCoverReadout, dite_eq_left hz, costaTranslationNormalComponent,
    costaUnitNormal]
  change inner ℝ (costaTorusGaussNormal (z : CostaParameterTorus)) a = _
  rw [costaTorusGaussNormal_coe]

lemma costaTranslationNormalComponent_cover_laplacian (a : CostaAmbient)
    {z : ℂ} (hz : z ∈ costaRegularParameters) :
    laplacian (costaScalarCoverReadout (costaTranslationNormalComponent a)) z =
      inner ℝ (laplacian costaGaussNormal z) a := by
  have he : costaScalarCoverReadout (costaTranslationNormalComponent a) =ᶠ[𝓝 z]
      (fun y ↦ (innerSL ℝ a) (costaGaussNormal y)) := by
    filter_upwards [isOpen_costaRegularParameters.mem_nhds hz] with y hy
    rw [costaTranslationNormalComponent_cover a hy, innerSL_apply_apply, real_inner_comm]
  rw [(laplacian_congr_nhds he).eq_of_nhds]
  have hN : ContDiffAt ℝ 2 costaGaussNormal z := (contDiffAt_costaGaussNormal hz).of_le (by simp)
  have h := hN.laplacian_CLM_comp_left (l := innerSL ℝ a)
  simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using h

lemma costaTranslationNormalComponent_jacobi_conformal (a : CostaAmbient)
    (q : costaRegularTorusOpen) :
    costaCoverScalarLaplacian ⟨costaTranslationNormalComponent a,
      costaTranslationNormalComponent_mem_boundedC2 a⟩ q +
      costaConformalMetricFactor q * costaSquaredSecondFundamentalForm q *
        costaTranslationNormalComponent a q = 0 := by
  have h := congrArg (fun Z ↦ inner ℝ Z a) (costaGaussNormal_cover_jacobi q)
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at h
  change laplacian (costaScalarCoverReadout (costaTranslationNormalComponent a)) _ + _ = 0
  rw [costaTranslationNormalComponent_cover_laplacian a (costa_chart_center_regular q)]
  have hn : costaTranslationNormalComponent a q =
      inner ℝ (costaGaussNormal (Quotient.out (q : CostaParameterTorus))) a := by
    unfold costaTranslationNormalComponent costaUnitNormal
    rw [costaTorusGaussNormal_eq_out]
  rw [hn]
  exact h

lemma costaTranslationNormalComponent_jacobi (a : CostaAmbient) (q : costaRegularTorusOpen) :
    costaJacobiOperator ⟨costaTranslationNormalComponent a,
      costaTranslationNormalComponent_mem_boundedC2 a⟩ q = 0 := by
  have h := costaJacobiOperator_conformal
    ⟨costaTranslationNormalComponent a, costaTranslationNormalComponent_mem_boundedC2 a⟩ q
  rw [costaTranslationNormalComponent_jacobi_conformal a q] at h
  exact (mul_eq_zero.mp h).resolve_left (ne_of_gt (costaConformalMetricFactor_pos q))

lemma costaTranslationNormalComponent_mem_boundedJacobi (a : CostaAmbient) :
    costaTranslationNormalComponent a ∈ costaBoundedJacobiFields := by
  exact (mem_costaBoundedJacobiFields_iff _).mpr
    ⟨costaTranslationNormalComponent_mem_boundedC2 a, costaTranslationNormalComponent_jacobi a⟩


end SteklovLean.Costa
