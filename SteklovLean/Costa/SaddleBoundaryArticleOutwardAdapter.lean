module

public import SteklovLean.Costa.SaddleBoundaryArticleOriginalLift
public import SteklovLean.Costa.SaddleBoundaryGradientMagnitude

@[expose] public section

/-! Identify the parameter-oriented normal of the actual rescaled boundary
with the flat outward conormal of the genuine Costa hole. -/
noncomputable section
namespace SteklovLean.Costa

open Set
open scoped NNReal ContDiff RealInnerProductSpace Topology

set_option maxHeartbeats 4000000

lemma inner_complex_I_mul_self_zero (v : ℂ) :
    inner ℝ (Complex.I * v) v = 0 := by
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
  simp [Complex.mul_re, Complex.mul_im]
  ring

lemma complexCovectorRotated_norm_eq (B : ℂ →L[ℝ] ℝ) :
    ‖complexCovectorRotated B‖ = ‖B‖ := by
  rw [complexCovectorRotated_eq_I_mul_gradient, norm_mul, Complex.norm_I,
    one_mul]
  have hB : B = innerSL ℝ (complexCovectorGradientVector B) := by
    ext z
    simpa only [innerSL_apply_apply] using
      (complexCovectorGradientVector_apply B z)
  calc
    ‖complexCovectorGradientVector B‖ =
        ‖innerSL ℝ (complexCovectorGradientVector B)‖ := by
          rw [innerSL_apply_norm]
    _ = ‖B‖ := congrArg norm hB.symm

/-- The unit normal chosen by the increasing article parameter is the actual
flat outward conormal on the corresponding physical Costa boundary point.
The lift, level set, and geometric normal are all the actual Costa objects;
the physical-level derivative along this unit normal is uniformly below
`-Real.pi / 2` on the localized article boundary. Only localization uses the
Hoffman--Meeks embeddedness premise. -/
theorem costaPhysicalHoleBoundary_article_unit_normal_eq_flat_outward
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ rGrad : ℝ, 0 < rGrad ∧
      (∀ t : ℝ, 0 < t → t < rGrad → ∀ y : ℂ, ‖y‖ = 1 →
        Real.pi / 2 < ‖fderiv ℝ (fun z : ℂ => ‖costaEuclideanCover z‖)
          (omega + t • y)‖) ∧
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ, ‖y‖ = 1 →
      ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
        (∀ t : ℝ, radius (t + 2 * Real.pi) = radius t) ∧
        (∀ t : ℝ,
          radius t ∈ Ioo (1 / 2) (3 / 2) ∧
            ε • (radius t • saddleUnitCircleDirection y t) ∈
              saddleHorizontalChart.target ∧
            ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
              saddleGraphHeight
                (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2) ∧
        ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
        (∀ t : ℝ,
          (1 / 2 : ℝ) ≤
            ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖) ∧
        (∀ t : ℝ,
          omega + ((ε / Real.pi : ℝ) : ℂ) *
              saddleRescaledBoundaryArticleCoordinate ε radius y t ∈
            Metric.ball omega rGrad) ∧
        (∀ t : ℝ, ∃ q : CostaPhysicalHoleBoundary ε,
          q.val = costaTorusProjection
              (omega + ((ε / Real.pi : ℝ) : ℂ) *
                saddleRescaledBoundaryArticleCoordinate ε radius y t) ∧
          saddleRescaledBoundaryArticleUnitNormal ε radius y t =
            costaBoundaryFlatOutwardNormal ε q ∧
          fderiv ℝ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
              (omega + ((ε / Real.pi : ℝ) : ℂ) *
                saddleRescaledBoundaryArticleCoordinate ε radius y t)
              (saddleRescaledBoundaryArticleUnitNormal ε radius y t) <
            -Real.pi / 2) := by
  obtain ⟨εarticle, hεarticle, harticle⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_normal_with_original_lift
      (1 : NNReal) (by norm_num)
  obtain ⟨rGrad, hrGrad, hgrad⟩ :=
    costaPositionNormLevelGradient_uniform_lower_saddle_sphere
  obtain ⟨t₀, ht₀, hnormalUniform⟩ :=
    costaPositionNormOutwardNormal_uniform_saddle_sphere
      (1 / 2) (by norm_num)
  have hgood : ∀ᶠ z : ℂ in 𝓝 omega,
      z ∈ costaRegularParameters ∧
        z ∈ saddleHorizontalChart.source ∧
        costaGlobalParametrization z = saddleParametrization z := by
    filter_upwards [
      isOpen_costaRegularParameters.mem_nhds omega_mem_costaRegularParameters,
      saddleHorizontalChart.open_source.mem_nhds omega_mem_saddleHorizontalChart_source,
      costaGlobalParametrization_eq_saddle] with z hzreg hzsource hglobal
    exact ⟨hzreg, hzsource, hglobal⟩
  obtain ⟨ρ, hρ, hρgood⟩ := Metric.eventually_nhds_iff.mp hgood
  let rlocal : ℝ := min ρ (min t₀ rGrad)
  have hrlocal : 0 < rlocal := lt_min hρ (lt_min ht₀ hrGrad)
  have hinverseContinuous : ContinuousAt
      (saddleHorizontalChart.symm : ℂ → ℂ) 0 :=
    saddleHorizontalChart.continuousAt_symm zero_mem_saddleHorizontalChart_target
  have htargetBall : Metric.ball omega rlocal ∈
      𝓝 ((saddleHorizontalChart.symm : ℂ → ℂ) 0) := by
    rw [saddleHorizontalChart_symm_zero]
    exact Metric.ball_mem_nhds omega hrlocal
  have hinverseNear : ∀ᶠ q : ℂ in 𝓝 (0 : ℂ),
      saddleHorizontalChart.symm q ∈ Metric.ball omega rlocal :=
    hinverseContinuous.eventually htargetBall
  obtain ⟨δ, hδ, hδinverse⟩ := Metric.eventually_nhds_iff.mp hinverseNear
  let ε₀ : ℝ := min εarticle
    (min (costaPhysicalHoleFrontierRadius hHM)
      (min (costaBoundaryAtlasRadius hHM)
        (min (costaBoundaryNormalRadius hHM) (δ / 2))))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hεarticle
      (lt_min (costaPhysicalHoleFrontierRadius_pos hHM)
        (lt_min (costaBoundaryAtlasRadius_pos hHM)
          (lt_min (costaBoundaryNormalRadius_pos hHM) (by positivity))))
  refine ⟨rGrad, hrGrad, hgrad, ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  have hεarticle' : ε < εarticle :=
    lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεfront : ε < costaPhysicalHoleFrontierRadius hHM :=
    lt_of_lt_of_le hεsmall
      (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεatlas : ε < costaBoundaryAtlasRadius hHM :=
    lt_of_lt_of_le hεsmall
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hεnormal : ε < costaBoundaryNormalRadius hHM :=
    lt_of_lt_of_le hεsmall
      (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hεδ : ε < δ / 2 :=
    lt_of_lt_of_le hεsmall
      (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  obtain ⟨radius, hradius, hperiod, hspec, harticleCurve, harticlePeriod,
      harticleSpeed, hunitNormal, hradial, hlift⟩ :=
    harticle ε hε hεarticle' y hy
  let article : ℝ → ℂ := saddleRescaledBoundaryArticleCoordinate ε radius y
  let zcurve : ℝ → ℂ := fun s ↦ omega +
      ((ε / Real.pi : ℝ) : ℂ) * article s
  let F : ℂ → ℝ := fun z ↦ ‖costaEuclideanCover z‖
  let c : ℝ := ε / Real.pi
  have hc : 0 < c := div_pos hε Real.pi_pos
  have hlocal (s : ℝ) :
      zcurve s ∈ Metric.ball omega rlocal ∧
        zcurve s ∈ costaRegularParameters ∧
        zcurve s ∈ saddleHorizontalChart.source ∧
        costaGlobalParametrization (zcurve s) = saddleParametrization (zcurve s) ∧
        F (zcurve s) = ε := by
    have hargNorm :
        ‖ε • (radius s • saddleUnitCircleDirection y s)‖ = ε * radius s := by
      have hrpos : 0 < radius s := lt_trans (by norm_num) (hspec s).1.1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε,
        norm_smul, Real.norm_eq_abs, abs_of_pos hrpos,
        saddleUnitCircleDirection_norm hy]
      ring
    have hargSmall :
        ‖ε • (radius s • saddleUnitCircleDirection y s)‖ < δ := by
      rw [hargNorm]
      have hrpos : 0 < radius s := lt_trans (by norm_num) (hspec s).1.1
      have hrupper : radius s < 3 / 2 := (hspec s).1.2
      calc
        ε * radius s < (δ / 2) * radius s := mul_lt_mul_of_pos_right hεδ hrpos
        _ < (δ / 2) * (3 / 2) := mul_lt_mul_of_pos_left hrupper (by positivity)
        _ < δ := by nlinarith [hδ]
    have hzinverse := hδinverse
      (y := ε • (radius s • saddleUnitCircleDirection y s))
      (by simpa [Metric.mem_ball, dist_zero_right] using hargSmall)
    have hzEq := (hlift s).1
    have hzEq' : zcurve s =
        saddleHorizontalChart.symm
          (ε • (radius s • saddleUnitCircleDirection y s)) := by
      simpa [zcurve, article] using hzEq
    have hzball : zcurve s ∈ Metric.ball omega rlocal := by
      rw [hzEq']
      exact hzinverse
    have hzρ : zcurve s ∈ Metric.ball omega ρ :=
      Metric.ball_subset_ball (min_le_left _ _) hzball
    obtain ⟨hzreg, hzsource, hzglobal⟩ := hρgood hzρ
    have hcoverGraph : costaEuclideanCover (zcurve s) =
        WithLp.toLp 2 (saddleParametrization (zcurve s)) := by
      change costaAmbientCoordinates (costaGlobalParametrization (zcurve s)) = _
      rw [hzglobal]
      rfl
    have hcoverSq : ‖costaEuclideanCover (zcurve s)‖ ^ 2 = ε ^ 2 := by
      rw [hcoverGraph]
      simpa [zcurve, article] using (hlift s).2
    have hcoverNorm : ‖costaEuclideanCover (zcurve s)‖ = ε := by
      nlinarith [norm_nonneg (costaEuclideanCover (zcurve s))]
    exact ⟨hzball, hzreg, hzsource, hzglobal, hcoverNorm⟩
  refine ⟨radius, hradius, hperiod, ?_, harticleCurve, harticleSpeed, ?_, ?_⟩
  · intro s
    exact (hspec s)
  · intro s
    exact Metric.ball_subset_ball
      (le_trans (min_le_right _ _) (min_le_right _ _)) (hlocal s).1
  · intro t
    let z : ℂ := zcurve t
    let qval : CostaParameterTorus := costaTorusProjection z
    have hzdata := hlocal t
    rcases hzdata with ⟨hzball, hzreg, hzsource, hzglobal, hcoverNorm⟩
    have hqreg : qval ∈ costaRegularTorusDomain :=
      (mem_costaRegularTorusDomain z).mpr hzreg
    have hqnorm : costaTorusPositionNorm qval = ε := by
      calc
        costaTorusPositionNorm qval = ‖costaEuclideanCover z‖ :=
          costaTorusPositionNorm_coe hzreg
        _ = ε := hcoverNorm
    have hfront : qval ∈ frontier (costaPhysicalHoleDomain ε) := by
      rw [costaPhysicalHoleDomain_frontier_eq_sphere hHM ε hε hεfront]
      exact ⟨hqreg, hqnorm⟩
    let q : CostaPhysicalHoleBoundary ε := ⟨qval, hfront⟩
    have hpositionNormal := costaPhysicalBoundary_flatOutwardNormal_eq_positionNorm
      hHM ε hε hεatlas q z rfl
    have hflatUnit : ‖costaBoundaryFlatOutwardNormal ε q‖ = 1 :=
      costaBoundaryFlatOutwardNormal_norm hHM ε hε hεnormal q
    have harticleUnit := hunitNormal t
    let normal := costaBoundaryFlatOutwardNormal ε q
    let B : ℂ →L[ℝ] ℝ := fderiv ℝ F z
    let curve : ℝ → ℂ := zcurve
    have hcoverNormZ : ‖costaEuclideanCover z‖ = ε := by
      simpa [F, z] using hcoverNorm
    have harticleAt : ContDiffAt ℝ 1 article t :=
      ((contDiff_iff_contDiffAt.mp harticleCurve t).of_le (by norm_num))
    have harticleDiff : DifferentiableAt ℝ article t :=
      harticleAt.differentiableAt (by norm_num)
    have harticleDeriv : HasDerivAt article (deriv article t) t :=
      harticleDiff.hasDerivAt
    have hcurveDeriv : HasDerivAt curve (c • deriv article t) t := by
      simpa [curve, zcurve, article, c, Complex.real_smul] using
        (harticleDeriv.const_smul c).const_add omega
    have hzcoverNe : costaEuclideanCover z ≠ 0 := by
      intro hzero
      rw [hzero] at hcoverNormZ
      simp at hcoverNormZ
      linarith
    have hcoverDeriv := hasFDerivAt_costaEuclideanCover hzreg
    have hFderiv : HasFDerivAt F
        ((‖costaEuclideanCover z‖)⁻¹ •
          (innerSL ℝ (costaEuclideanCover z)).comp
            (costaEuclideanDifferential z)) z := by
      exact hasFDerivAt_norm_comp hcoverDeriv hzcoverNe
    have hFlevel (s : ℝ) : F (curve s) = ε := by
      simpa [curve] using (hlocal s).2.2.2.2
    have hlevelFun : (F ∘ curve) = fun _ : ℝ ↦ ε := by
      funext s
      exact hFlevel s
    have hchain := hFderiv.comp_hasDerivAt t hcurveDeriv
    have hchain' := hchain.deriv
    rw [hlevelFun] at hchain'
    simp at hchain'
    have hinnerChain :
        inner ℝ (costaEuclideanCover z)
          (costaEuclideanDifferential z (c • deriv article t)) = 0 := by
      rcases hchain' with hzero | hinner
      · exact (hzcoverNe hzero).elim
      · exact hinner
    have hinnerArticle :
        inner ℝ (costaEuclideanCover z)
          (costaEuclideanDifferential z (deriv article t)) = 0 := by
      have hdiffSmul : costaEuclideanDifferential z (c • deriv article t) =
          c • costaEuclideanDifferential z (deriv article t) :=
        map_smul (costaEuclideanDifferential z) c (deriv article t)
      have hscaled : c * inner ℝ (costaEuclideanCover z)
          (costaEuclideanDifferential z (deriv article t)) = 0 := by
        rw [hdiffSmul, real_inner_smul_right] at hinnerChain
        exact hinnerChain
      exact (mul_eq_zero.mp hscaled).resolve_left hc.ne'
    have hBarticle : B (deriv article t) = 0 := by
      have hB : fderiv ℝ F z =
          ((‖costaEuclideanCover z‖)⁻¹ •
            (innerSL ℝ (costaEuclideanCover z)).comp
              (costaEuclideanDifferential z)) := hFderiv.fderiv
      change (fderiv ℝ F z) (deriv article t) = 0
      rw [hB]
      simp [ContinuousLinearMap.comp_apply, innerSL_apply_apply, hinnerArticle]
    have hactualTangent : inner ℝ normal (deriv article t) = 0 := by
      simpa [normal, hpositionNormal] using
        complexCovectorUnitOutward_orthogonal B (deriv article t) hBarticle
    have harticleTangent :
        inner ℝ (saddleRescaledBoundaryArticleUnitNormal ε radius y t)
          (deriv article t) = 0 := by
      change inner ℝ
        ((‖deriv article t‖⁻¹ : ℝ) •
          (Complex.I * deriv article t)) (deriv article t) = 0
      rw [real_inner_smul_left, inner_complex_I_mul_self_zero, mul_zero]
    have hposition : curve t - omega = c • article t := by
      simp [curve, zcurve, article, c, Complex.real_smul]
    have harticleNe : article t ≠ 0 := by
      intro hzero
      have hsign := hradial t
      have hfalse : ¬ inner ℝ (article t)
          (saddleRescaledBoundaryArticleUnitNormal ε radius y t) < 0 := by
        simp [article, hzero]
      exact hfalse hsign
    have hpositionNe : curve t - omega ≠ 0 := by
      rw [hposition]
      exact smul_ne_zero hc.ne' harticleNe
    let T : ℝ := ‖curve t - omega‖
    have hT : 0 < T := by
      dsimp [T]
      exact norm_pos_iff.mpr hpositionNe
    have hTsmall : T < t₀ := by
      have hzball := hzball
      rw [Metric.mem_ball, dist_eq_norm] at hzball
      simpa [T] using lt_of_lt_of_le hzball
        (le_trans (min_le_right _ _) (min_le_left _ _))
    let direction : ℂ := T⁻¹ • (curve t - omega)
    have hdirectionNorm : ‖direction‖ = 1 := by
      calc
        ‖direction‖ = ‖T⁻¹ • (curve t - omega)‖ := rfl
        _ = |T⁻¹| * ‖curve t - omega‖ := norm_smul _ _
        _ = T⁻¹ * T := by rw [abs_of_pos (inv_pos.mpr hT)]
        _ = 1 := inv_mul_cancel₀ hT.ne'
    have hdirectionLine : omega + T • direction = curve t := by
      have hmul : T * T⁻¹ = 1 := mul_inv_cancel₀ hT.ne'
      have hx : T • direction = curve t - omega := by
        calc
          T • direction = T • (T⁻¹ • (curve t - omega)) := rfl
          _ = (T * T⁻¹) • (curve t - omega) := smul_smul _ _ _
          _ = curve t - omega := by rw [hmul, one_smul]
      calc
        omega + T • direction = omega + (curve t - omega) := by rw [hx]
        _ = curve t := by abel
    have hnormalClose := hnormalUniform T hT hTsmall direction hdirectionNorm
    have hnormalClose' : ‖normal + direction‖ < 1 / 2 := by
      change ‖costaBoundaryFlatOutwardNormal ε q + direction‖ < 1 / 2
      rw [hpositionNormal]
      change ‖complexCovectorUnitOutward (fderiv ℝ F z) + direction‖ < 1 / 2
      rw [← show omega + T • direction = z by simpa [curve, z] using hdirectionLine]
      simpa [F] using hnormalClose
    have hpairUpper : inner ℝ direction (normal + direction) < 1 / 2 := by
      have hbound := abs_real_inner_le_norm direction (normal + direction)
      calc
        inner ℝ direction (normal + direction) ≤
            |inner ℝ direction (normal + direction)| := le_abs_self _
        _ ≤ ‖direction‖ * ‖normal + direction‖ := hbound
        _ < 1 / 2 := by rw [hdirectionNorm]; nlinarith [hnormalClose']
    have hdirectionSelf : inner ℝ direction direction = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hdirectionNorm]
      norm_num
    have hdirectionNormalNegative : inner ℝ direction normal < 0 := by
      rw [inner_add_right, hdirectionSelf] at hpairUpper
      linarith
    have hpositionNormalNegative : inner ℝ (curve t - omega) normal < 0 := by
      have hline : curve t - omega = T • direction := by
        calc
          curve t - omega = (omega + T • direction) - omega := by rw [hdirectionLine]
          _ = T • direction := by simp
      rw [hline, real_inner_smul_left]
      exact mul_neg_of_pos_of_neg hT hdirectionNormalNegative
    have harticleNormalNegative :
        inner ℝ (article t) normal < 0 := by
      rw [hposition] at hpositionNormalNegative
      rw [real_inner_smul_left] at hpositionNormalNegative
      exact (smul_neg_iff_of_pos_left hc).mp hpositionNormalNegative
    have hnEq := complex_unit_normals_eq_of_negative_radial_pairings
      (saddleRescaledBoundaryArticleUnitNormal ε radius y t) normal
      (deriv article t) (article t) (harticleUnit) hflatUnit
      (by
        intro hzero
        have hspeed' := harticleSpeed t
        rw [hzero, norm_zero] at hspeed'
        norm_num at hspeed')
      harticleTangent hactualTangent (hradial t) harticleNormalNegative
    have hTsmallGrad : T < rGrad := by
      have hzball' := hzball
      rw [Metric.mem_ball, dist_eq_norm] at hzball'
      simpa [T] using lt_of_lt_of_le hzball'
        (le_trans (min_le_right _ _) (min_le_right _ _))
    have hgradPoint := hgrad T hT hTsmallGrad direction hdirectionNorm
    have hpoint : omega + T • direction = z := by
      calc
        omega + T • direction = curve t := hdirectionLine
        _ = z := rfl
    rw [hpoint] at hgradPoint
    have hBnorm : Real.pi / 2 < ‖B‖ := by
      simpa [B, F] using hgradPoint
    have hBne : B ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt
      (lt_trans (by positivity : 0 < Real.pi / 2) hBnorm))
    have hBquant : B (complexCovectorUnitOutward B) < -Real.pi / 2 := by
      rw [complexCovectorUnitOutward_evaluation B hBne,
        complexCovectorRotated_norm_eq]
      linarith
    have hpositionNormal' : normal = complexCovectorUnitOutward B := by
      simpa [normal, B, F] using hpositionNormal
    have harticleNormalPosition :
        saddleRescaledBoundaryArticleUnitNormal ε radius y t =
          complexCovectorUnitOutward B := by
      rw [hnEq]
      exact hpositionNormal'
    have hcov := costaBoundaryFlatLevelCovector_eq_lift_derivative ε hε q z rfl
    have hcovB : costaBoundaryFlatLevelCovector ε q = B := by
      rw [costaBoundaryFlatLevelCovector_eq_lift_derivative ε hε q z rfl]
      simpa [B, F] using
        (costaBoundary_scale_lift_position_germ hHM ε hεatlas q z rfl).fderiv_eq
    have hquant :
        fderiv ℝ (costaInvariantTorusSaddleScale ∘ costaTorusProjection) z
          (saddleRescaledBoundaryArticleUnitNormal ε radius y t) <
            -Real.pi / 2 := by
      calc
        _ = (costaBoundaryFlatLevelCovector ε q)
            (saddleRescaledBoundaryArticleUnitNormal ε radius y t) := by
              rw [← hcov]
        _ = B (saddleRescaledBoundaryArticleUnitNormal ε radius y t) := by
              rw [hcovB]
        _ = B (complexCovectorUnitOutward B) := by
              rw [harticleNormalPosition]
        _ < -Real.pi / 2 := hBquant
    refine ⟨q, ?_, hnEq, hquant⟩
    rfl

/-- Along every point of the actual article boundary, the derivative of the
physical Costa level is strictly negative in the article's chosen unit-normal
direction. Its stronger quantitative bound is available from
`costaPhysicalHoleBoundary_article_unit_normal_eq_flat_outward`; persistence
through a full two-dimensional collar is separate. -/
theorem costaPhysicalHoleBoundary_article_level_derivative_negative
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ, ‖y‖ = 1 →
      ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
        (∀ t : ℝ, radius (t + 2 * Real.pi) = radius t) ∧
        (∀ t : ℝ,
          radius t ∈ Ioo (1 / 2) (3 / 2) ∧
            ε • (radius t • saddleUnitCircleDirection y t) ∈
              saddleHorizontalChart.target ∧
            ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
              saddleGraphHeight
                (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2) ∧
        ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
        (∀ t : ℝ,
          (1 / 2 : ℝ) ≤
            ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖) ∧
        ∀ t : ℝ, ∃ q : CostaPhysicalHoleBoundary ε,
          q.val = costaTorusProjection
              (omega + ((ε / Real.pi : ℝ) : ℂ) *
                saddleRescaledBoundaryArticleCoordinate ε radius y t) ∧
          saddleRescaledBoundaryArticleUnitNormal ε radius y t =
            costaBoundaryFlatOutwardNormal ε q ∧
          fderiv ℝ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
              (omega + ((ε / Real.pi : ℝ) : ℂ) *
                saddleRescaledBoundaryArticleCoordinate ε radius y t)
              (saddleRescaledBoundaryArticleUnitNormal ε radius y t) <
            -Real.pi / 2 := by
  obtain ⟨_rGrad, _hrGrad, _hgrad, εout, hεout, hout⟩ :=
    costaPhysicalHoleBoundary_article_unit_normal_eq_flat_outward hHM
  let ε₀ := min εout (costaBoundaryNormalRadius hHM)
  have hε₀ : 0 < ε₀ := lt_min hεout (costaBoundaryNormalRadius_pos hHM)
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hsmall y hy
  have hsmallOut : ε < εout := lt_of_lt_of_le hsmall (min_le_left _ _)
  obtain ⟨radius, hradius, hperiod, hspec, hcurve, hspeed,
      _hgradientBall, hnormal⟩ :=
    hout ε hε hsmallOut y hy
  refine ⟨radius, hradius, hperiod, hspec, hcurve, hspeed, ?_⟩
  intro t
  obtain ⟨q, hq, hn, hquant⟩ := hnormal t
  refine ⟨q, hq, hn, ?_⟩
  exact hquant

end SteklovLean.Costa


