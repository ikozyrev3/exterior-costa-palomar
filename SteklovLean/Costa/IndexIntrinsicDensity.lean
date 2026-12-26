module

public import SteklovLean.Costa.ConformalMetricDerivatives
public import SteklovLean.Costa.IndexArticleSmoothLimit
public import SteklovLean.Costa.IndexFrameContinuity
public import SteklovLean.Costa.PhysicalHoleRobinCovariance
public import SteklovLean.Costa.SaddleGraphNormalAgreement

@[expose] public section

/-! The canonical Costa cover's exact curvature density is the intrinsic
second-fundamental-form potential times the conformal area factor. -/
noncomputable section

namespace SteklovLean.Costa

open scoped RealInnerProductSpace

/-- Exact area-weighted curvature density of the canonical Weierstrass
cover, using its actual Gauss normal and actual second Fréchet derivative. -/
def costaIndexLiftDensity (z : ℂ) : ℝ :=
  costaIndexAreaWeightedSecondFormNormSqExact
    (inner ℝ (fderiv ℝ costaEuclideanCover z 1) (fderiv ℝ costaEuclideanCover z 1))
    (inner ℝ (fderiv ℝ costaEuclideanCover z 1) (fderiv ℝ costaEuclideanCover z Complex.I))
    (inner ℝ (fderiv ℝ costaEuclideanCover z Complex.I)
      (fderiv ℝ costaEuclideanCover z Complex.I))
    (inner ℝ (costaGaussNormal z) (iteratedFDeriv ℝ 2 costaEuclideanCover z ![1, 1]))
    (inner ℝ (costaGaussNormal z)
      (iteratedFDeriv ℝ 2 costaEuclideanCover z ![1, Complex.I]))
    (inner ℝ (costaGaussNormal z)
      (iteratedFDeriv ℝ 2 costaEuclideanCover z ![Complex.I, Complex.I]))


theorem costaIndexLiftDensity_eq_intrinsic (z : ℂ) (hz : z ∈ costaRegularParameters)
    (q : costaRegularTorusOpen) (hrepr : costaTorusProjection z = q.val) :
    costaIndexLiftDensity z =
      costaConformalMetricFactor q * costaSquaredSecondFundamentalForm q := by
  let := costaIntrinsicRiemannianBundle
  let metricScale := costaConformalMetricFactor q
  let basisDir : Fin 2 → ℂ := ![(1 : ℂ), Complex.I]
  have hq : (⟨costaTorusProjection z,
      (mem_costaRegularTorusDomain z).mpr hz⟩ : costaRegularTorusOpen) = q :=
    Subtype.ext hrepr
  have hScale : dotProduct (saddleRealDifferential z 1)
      (saddleRealDifferential z 1) = metricScale := by
    rw [← costaConformalMetricFactor_lift z hz]
    exact congrArg costaConformalMetricFactor hq
  have hmetric00 : inner ℝ (fderiv ℝ costaEuclideanCover z 1)
      (fderiv ℝ costaEuclideanCover z 1) = metricScale := by
    rw [costaEuclideanCover_conformal_metric hz, hScale]
    simp
  have hmetric01 : inner ℝ (fderiv ℝ costaEuclideanCover z 1)
      (fderiv ℝ costaEuclideanCover z Complex.I) = 0 := by
    rw [costaEuclideanCover_conformal_metric hz]
    simp
  have hmetric11 : inner ℝ (fderiv ℝ costaEuclideanCover z Complex.I)
      (fderiv ℝ costaEuclideanCover z Complex.I) = metricScale := by
    rw [costaEuclideanCover_conformal_metric hz, hScale]
    simp
  have hcoord (i j : Fin 2) :
      inner ℝ (costaGaussNormal z)
        (iteratedFDeriv ℝ 2 costaEuclideanCover z
          ![(![(1 : ℂ), Complex.I] i), (![(1 : ℂ), Complex.I] j)]) =
        costaIndexScalarShape q (![(1 : ℂ), Complex.I] i)
          (![(1 : ℂ), Complex.I] j) := by
    let v := ![(1 : ℂ), Complex.I] i
    let w := ![(1 : ℂ), Complex.I] j
    have hF : ContDiffAt ℝ 2 costaEuclideanCover z :=
      (contDiffAt_costaEuclideanCover hz).of_le (by norm_num)
    have hsym := costaIndex_scalarSecondFormCoefficient_symmetric
      costaEuclideanCover (costaGaussNormal z) z v w hF
    change inner ℝ (costaGaussNormal z) (iteratedFDeriv ℝ 2 costaEuclideanCover z ![v,w]) =
      costaIndexScalarShape q v w
    calc
      _ = inner ℝ (costaGaussNormal z)
          (iteratedFDeriv ℝ 2 costaEuclideanCover z ![w,v]) := hsym
      _ = inner ℝ (costaGaussNormal z)
          (fderiv ℝ (fun y ↦ fderiv ℝ costaEuclideanCover y v) z w) := by
        rw [hessian_slice_eq_iteratedFDeriv_two hF w v]
      _ = costaIndexCoverShape z v w := rfl
      _ = costaIndexCoverShape (Quotient.out (q : CostaParameterTorus)) v w :=
        (costaIndexCoverShape_out_lift hz v w).symm.trans (by
          rw [hrepr])
      _ = costaIndexScalarShape q v w := (costaIndexScalarShape_cover q v w).symm
  have hScalePos : 0 < metricScale := costaConformalMetricFactor_pos q
  have hshape00 : costaIndexScalarShape q (basisDir 0) (basisDir 0) =
      metricScale * costaIndexConformalShape q 0 0 := by
    have hs := costaIndexConformalShape_eq q 0 0
    change costaIndexConformalShape q 0 0 =
      metricScale⁻¹ * costaIndexScalarShape q (basisDir 0) (basisDir 0) at hs
    rw [hs]
    field_simp [ne_of_gt hScalePos]
  have hshape01 : costaIndexScalarShape q (basisDir 0) (basisDir 1) =
      metricScale * costaIndexConformalShape q 0 1 := by
    have hs := costaIndexConformalShape_eq q 0 1
    change costaIndexConformalShape q 0 1 =
      metricScale⁻¹ * costaIndexScalarShape q (basisDir 0) (basisDir 1) at hs
    rw [hs]
    field_simp [ne_of_gt hScalePos]
  have hshape11 : costaIndexScalarShape q (basisDir 1) (basisDir 1) =
      metricScale * costaIndexConformalShape q 1 1 := by
    have hs := costaIndexConformalShape_eq q 1 1
    change costaIndexConformalShape q 1 1 =
      metricScale⁻¹ * costaIndexScalarShape q (basisDir 1) (basisDir 1) at hs
    rw [hs]
    field_simp [ne_of_gt hScalePos]
  have hdet : indexMetricDet metricScale 0 metricScale = metricScale ^ 2 := by
    simp [indexMetricDet]
    ring
  have hnum (a b c : ℝ) :
      indexSecondFormNumerator metricScale 0 metricScale
        (metricScale*a) (metricScale*b) (metricScale*c) =
        metricScale^4 * (a^2 + 2*b^2 + c^2) := by
    unfold indexSecondFormNumerator
    ring
  have halgebra (a b c : ℝ) :
      costaIndexAreaWeightedSecondFormNormSqExact metricScale 0 metricScale
        (metricScale*a) (metricScale*b) (metricScale*c) =
        metricScale * (a^2 + 2*b^2 + c^2) := by
    rw [costaIndexAreaWeightedSecondFormNormSqExact,
      costaIndexSecondFormNormSqExact, hdet, hnum]
    rw [abs_of_pos (sq_pos_of_pos hScalePos), Real.sqrt_sq hScalePos.le]
    simp only [metricScale]
    field_simp
  have hcoeff00 :
      inner ℝ (costaGaussNormal z) (iteratedFDeriv ℝ 2 costaEuclideanCover z ![1, 1]) =
        metricScale * costaIndexConformalShape q 0 0 := by
    simpa using (hcoord 0 0).trans hshape00
  have hcoeff01 :
      inner ℝ (costaGaussNormal z)
        (iteratedFDeriv ℝ 2 costaEuclideanCover z ![1, Complex.I]) =
        metricScale * costaIndexConformalShape q 0 1 := by
    simpa using (hcoord 0 1).trans hshape01
  have hcoeff11 :
      inner ℝ (costaGaussNormal z)
        (iteratedFDeriv ℝ 2 costaEuclideanCover z ![Complex.I, Complex.I]) =
        metricScale * costaIndexConformalShape q 1 1 := by
    simpa using (hcoord 1 1).trans hshape11
  rw [costaIndexLiftDensity,
    hmetric00, hmetric01, hmetric11, hcoeff00, hcoeff01, hcoeff11]
  rw [halgebra]
  have hbase := costaIndexSecondFormNormSq_base q
  rw [indexSecondFormNormSq_base] at hbase
  nlinarith [hbase]


open scoped Topology

theorem costaBackgroundPositionDensity_eq_intrinsic
    (D : CostaChallenge.CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (z : ℂ) (hz : z ∈ costaRegularParameters)
    (hs : CostaChallenge.costaSquareProjection z ≠ CostaChallenge.costaSaddle)
    (q : costaRegularTorusOpen) (hq : costaTorusProjection z = q.val) :
    costaBackgroundPositionAreaWeightedCurvatureDensity D z =
      costaConformalMetricFactor q * costaSquaredSecondFundamentalForm q := by
  have he : costaBackgroundPositionCoverMap D =ᶠ[𝓝 z] costaEuclideanCover := by
    filter_upwards [isOpen_costaRegularParameters.mem_nhds hz] with y hy
    unfold costaBackgroundPositionCoverMap
    rw [ha.1]
    exact costaChallenge_position_lift hy
  have hd := he.fderiv_eq (𝕜 := ℝ)
  have hdd := (he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  have hr : CostaChallenge.costaSquareProjection z ∈ CostaChallenge.costaRegular := by
    rw [costaChallenge_regular]
    exact (mem_costaRegularTorusDomain z).mpr hz
  let n := costaBackgroundPositionUnitNormal D z
  let L := fderiv ℝ (costaBackgroundPositionCoverMap D) z
  obtain ⟨hu,hx,hy⟩ : ‖n‖ = 1 ∧ inner ℝ n (L 1) = 0 ∧ inner ℝ n (L Complex.I) = 0 :=
    costaIndex_normalizedCross_isUnitNormal _ _
      (costaIndexPositionTangentCross_ne_zero D ha z hr hs)
  have hn : n ∈ (LinearMap.range (costaEuclideanDifferential z).toLinearMap)ᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨v,rfl⟩
    change inner ℝ (costaEuclideanDifferential z v) n = 0
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
    rw [real_inner_comm, ← fderiv_costaEuclideanCover hz, ← hd]
    change inner ℝ n (L v) = 0
    rw [hv, map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, hx, hy]
    simp
  have H := costaCoverNormalVector_eq_inner_smul hz n hn
  have Habs := congrArg norm H
  rw [hu, norm_smul, costaGaussNormal_norm, mul_one, Real.norm_eq_abs] at Habs
  have sign : costaBackgroundPositionUnitNormal D z = costaGaussNormal z ∨
      costaBackgroundPositionUnitNormal D z = -costaGaussNormal z := by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp Habs.symm with hp | hp
    · left
      rwa [hp, one_smul] at H
    · right
      rwa [hp, neg_one_smul] at H
  rw [← costaIndexLiftDensity_eq_intrinsic z hz q hq]
  unfold costaBackgroundPositionAreaWeightedCurvatureDensity
    costaBackgroundPositionSecondFormCoefficient costaIndexLiftDensity
  simp only [iteratedFDeriv_two_apply, hd, hdd]
  rcases sign with hp | hp
  · rw [hp]
  · rw [hp]
    simp only [inner_neg_left, costaIndexAreaWeightedSecondFormNormSqExact,
      costaIndexSecondFormNormSqExact, indexSecondFormNumerator]
    ring

open Filter MeasureTheory


end SteklovLean.Costa
