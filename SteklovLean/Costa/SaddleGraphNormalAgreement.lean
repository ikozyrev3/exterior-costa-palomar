module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries
public import SteklovLean.Costa.GaussNormal
public import SteklovLean.Costa.OpenGraphNormal
public import SteklovLean.Costa.SaddleGraphTangentTransport

@[expose] public section

/-! The oriented graph normal agrees locally with the actual Costa Gauss normal. -/
noncomputable section
namespace SteklovLean.Costa

open Filter Manifold Bundle
open scoped Topology Manifold RealInnerProductSpace
open SteklovLean.ImmersionInducedMetric
open SteklovLean.ImmersionNormalProjection

lemma graphUnitNormal_vertical_pos (d : ℂ →L[ℝ] ℝ) :
    0 < graphUnitNormal d 2 := by
  have hs : 0 < Real.sqrt (graphNormalSquare d) :=
    Real.sqrt_pos.mpr (graphNormalSquare_pos d)
  have hcoord : graphUnitNormal d 2 = (Real.sqrt (graphNormalSquare d))⁻¹ := by
    simp [graphUnitNormal, graphRawNormal, graphAmbientEquiv, graphLinearEquiv]
  rw [hcoord]
  exact inv_pos.mpr hs

lemma costaGaussNormal_vertical_pos_eventually :
    ∀ᶠ z in 𝓝 omega, 0 < costaGaussNormal z 2 := by
  have hc : ContinuousAt (fun z : ℂ ↦ costaGaussNormal z 2) omega := by
    have hp : ContinuousAt (fun x : CostaAmbient ↦ x 2) (costaGaussNormal omega) := by
      fun_prop
    exact hp.comp (contDiffAt_costaGaussNormal omega_mem_costaRegularParameters).continuousAt
  have h0 : costaGaussNormal omega 2 = 1 := by
    rw [costaGaussNormal_omega]
    simp
  exact hc.eventually (isOpen_Ioi.mem_nhds (by simp [h0]))

lemma costaEuclideanDifferential_periodic (l : squareLattice) (z : ℂ) :
    costaEuclideanDifferential (z + l) = costaEuclideanDifferential z := by
  have hd : saddleRealDifferential (z + l) = saddleRealDifferential z := by
    ext v j
    simp [saddleRealDifferential, saddleDifferential_add_period]
  rw [costaEuclideanDifferential, costaEuclideanDifferential, hd]

lemma costaTorusGaussNormal_lift (z : ℂ) :
    costaTorusGaussNormal (costaTorusProjection z) = costaGaussNormal z := by
  simpa only [costaTorusProjection] using costaTorusGaussNormal_coe z

lemma costaCoverNormalSpace_finrank {z : ℂ} (hz : z ∈ costaRegularParameters) :
    Module.finrank ℝ (LinearMap.range (costaEuclideanDifferential z).toLinearMap)ᗮ = 1 := by
  have hrange : Module.finrank ℝ
      (LinearMap.range (costaEuclideanDifferential z).toLinearMap) = 2 := by
    rw [LinearMap.finrank_range_of_inj (f := (costaEuclideanDifferential z).toLinearMap)
      (costaEuclideanDifferential_injective hz)]
    exact Complex.finrank_real_complex
  have hsum := (LinearMap.range (costaEuclideanDifferential z).toLinearMap).finrank_add_finrank_orthogonal
  have ha : Module.finrank ℝ CostaAmbient = 3 := by simp [CostaAmbient]
  rw [hrange, ha] at hsum
  omega

lemma costaCoverNormalSpace_eq_span {z : ℂ} (hz : z ∈ costaRegularParameters) :
    (LinearMap.range (costaEuclideanDifferential z).toLinearMap)ᗮ =
      Submodule.span ℝ {costaGaussNormal z} := by
  have hle : Submodule.span ℝ {costaGaussNormal z} ≤
      (LinearMap.range (costaEuclideanDifferential z).toLinearMap)ᗮ := by
    apply Submodule.span_le.mpr
    intro v hv
    rcases Set.mem_singleton_iff.mp hv with rfl
    apply (LinearMap.range (costaEuclideanDifferential z).toLinearMap).mem_orthogonal _ |>.mpr
    intro w hw
    rcases hw with ⟨v, rfl⟩
    rw [real_inner_comm]
    exact costaGaussNormal_orthogonal hz v
  apply (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [finrank_span_singleton]
  · exact (costaCoverNormalSpace_finrank hz).symm
  · intro hzero
    have hnorm := costaGaussNormal_norm z
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm

lemma costaCoverNormalVector_eq_inner_smul {z : ℂ} (hz : z ∈ costaRegularParameters)
    (v : CostaAmbient)
    (hv : v ∈ (LinearMap.range (costaEuclideanDifferential z).toLinearMap)ᗮ) :
    v = inner ℝ (costaGaussNormal z) v • costaGaussNormal z := by
  rw [costaCoverNormalSpace_eq_span hz] at hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  simp [real_inner_smul_right, costaGaussNormal_norm]

lemma costaGraphUnitNormal_eq_GaussNormal_eventually :
    ∀ᶠ z in 𝓝 omega,
      graphUnitNormal (fderiv ℝ saddleGraphHeight (saddleHorizontalCoordinate z)) =
        costaGaussNormal z := by
  filter_upwards [saddleGraph_tangent_transport,
    isOpen_costaRegularParameters.mem_nhds omega_mem_costaRegularParameters,
    costaGaussNormal_vertical_pos_eventually] with z ht hz hvertical
  let n : CostaAmbient :=
    graphUnitNormal (fderiv ℝ saddleGraphHeight (saddleHorizontalCoordinate z))
  have hnormal : n ∈
      (LinearMap.range (costaEuclideanDifferential z).toLinearMap)ᗮ := by
    apply (LinearMap.range (costaEuclideanDifferential z).toLinearMap).mem_orthogonal n |>.mpr
    intro y hy
    rcases hy with ⟨v, rfl⟩
    have htangent := ht v
    have hgraph : graphAmbientEquiv
        (fderiv ℝ saddleHorizontalCoordinate z v,
          fderiv ℝ saddleGraphHeight (saddleHorizontalCoordinate z)
            (fderiv ℝ saddleHorizontalCoordinate z v)) = costaEuclideanDifferential z v := by
      rw [htangent]
      rfl
    rw [real_inner_comm]
    change inner ℝ (graphUnitNormal (fderiv ℝ saddleGraphHeight
      (saddleHorizontalCoordinate z))) (costaEuclideanDifferential z v) = 0
    rw [← hgraph]
    rw [graphUnitNormal]
    simp only [real_inner_smul_left, graphRawNormal_inner_tangent, mul_zero]
  let c : ℝ := inner ℝ (costaGaussNormal z) n
  have hspace : n = c • costaGaussNormal z := by
    simpa [c] using costaCoverNormalVector_eq_inner_smul hz n hnormal
  have hscalar : c = 1 := by
    have hv := congrArg (fun x : CostaAmbient ↦ x 2) hspace
    have hv' : n 2 = c * (costaGaussNormal z) 2 := by
      simpa using hv
    have hposN : 0 < n 2 := graphUnitNormal_vertical_pos _
    have hposA : 0 < (costaGaussNormal z) 2 := hvertical
    have hprod : 0 < c * (costaGaussNormal z) 2 := by
      rw [← hv']
      exact hposN
    have hcpos : 0 < c :=
      (mul_pos_iff_of_pos_right hposA).mp hprod
    have hnSq : ‖n‖ ^ 2 = 1 := by
      simpa [n, real_inner_self_eq_norm_sq] using graphUnitNormal_inner_self _
    have hn : ‖n‖ = 1 := by nlinarith [norm_nonneg n, hnSq]
    have habs : |c| = 1 := by
      have heq := congrArg norm hspace
      simpa [hn, norm_smul, costaGaussNormal_norm, Real.norm_eq_abs] using heq.symm
    rw [abs_of_pos hcpos] at habs
    exact habs
  have hrepresentation := hspace
  rw [hscalar, one_smul] at hrepresentation
  simpa only [n] using hrepresentation

end SteklovLean.Costa
