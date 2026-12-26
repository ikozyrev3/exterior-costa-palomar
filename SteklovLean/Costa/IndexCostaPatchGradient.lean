module

public import SteklovLean.Costa.IndexCostaAreaBounds
public import SteklovLean.Costa.IndexMetricConvergence

@[expose] public section

/-! Identification of the normal-patch speed derivatives with the
intrinsic Costa test gradient. -/
noncomputable section
namespace SteklovLean.Costa
open Manifold Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A test expressed in the covering coordinates centered at its point. -/
def costaIndexPatchTest (u : costaRegularTorusOpen → ℝ) (q : costaRegularTorusOpen) :
    ℂ → ℝ := u ∘ (chartAt ℂ q).symm

theorem costaIndexPatchTest_differentiable (u : costaRegularTorusOpen → ℝ)
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 u) (q : costaRegularTorusOpen) :
    DifferentiableAt ℝ (costaIndexPatchTest u q) (Quotient.out (q : CostaParameterTorus)) := by
  rw [← costa_source_chart_center q]
  have ht := (chartAt ℂ q).map_source (mem_chart_source ℂ q)
  have hi : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ((chartAt ℂ q).symm) ((chartAt ℂ q) q) :=
    (((contMDiffOn_costa_source_chart_symm q).contMDiffAt
      ((chartAt ℂ q).open_target.mem_nhds ht)).of_le (by norm_num))
  exact ((hu.contMDiffAt.comp _ hi).contDiffAt).differentiableAt (by norm_num)

theorem costaIndexPatchTest_deriv (u : costaRegularTorusOpen → ℝ)
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 u) (q : costaRegularTorusOpen) (i : Fin 2) :
    fderiv ℝ (costaIndexPatchTest u q) (Quotient.out (q : CostaParameterTorus))
      (costaIndexCoverDirection q i) = costaIndexConformalGradient u q i := by
  rw [costaIndexConformalGradient_eq, costaIndexGradientFixed_eq]
  rw [costaIndexCoverDirection]
  rw [map_smul]
  simp only [smul_eq_mul]
  have hh := costaIndex_chart_derivative u hu q q (mem_chart_source ℂ q)
    (![(1 : ℂ), Complex.I] i)
  rw [costa_source_chart_center] at hh
  change _ = _ * _
  rw [hh]
  have hv : (Complex.orthonormalBasisOneI i : ℂ) = ![(1 : ℂ), Complex.I] i := by
    fin_cases i <;> simp [Complex.orthonormalBasisOneI]
  rw [hv]
  rfl

theorem costaIndexPatchTest_normDet_hessian (u : costaRegularTorusOpen → ℝ)
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 u) (q : costaRegularTorusOpen) :
    deriv (deriv (fun s : ℝ ↦
      ((costaIndexNormalizedPatchDeriv q (costaIndexPatchTest u q) s).toLinearMap.normDet : ℝ))) 0 =
      costaSecondVariationDensity u q := by
  rw [costaIndexNormalPatch_normDet_hessian _ _
    (costaIndexPatchTest_differentiable u hu q), costaIndexPatchTest_deriv u hu,
    costaIndexPatchTest_deriv u hu]
  have he : costaIndexPatchTest u q (Quotient.out (q : CostaParameterTorus)) = u q := by
    rw [← costa_source_chart_center q]
    exact congrArg u ((chartAt ℂ q).left_inv (mem_chart_source ℂ q))
  rw [he]
  simpa only [indexMetricJacobi_base] using costaIndexMetricJacobi_base u q

end SteklovLean.Costa
