module

public import SteklovLean.Costa.ArticleEndSourceTrace
public import SteklovLean.Costa.OpenGraphSecondFundamental
public import SteklovLean.Costa.PhysicalHoleInteriorWeightBalls
public import SteklovLean.Costa.PlanarEndCorrectedSource
public import SteklovLean.Costa.SaddleGraphNormalAgreement

@[expose] public section

/-! The normal-to-vertical coefficient on the actual planar Costa end is the
reciprocal of the slope factor used by the compactified corrected profile. -/
noncomputable section
namespace SteklovLean.Costa

open Filter Bornology
open scoped Topology ContDiff RealInnerProductSpace NNReal
open SteklovLean.ImmersionInducedMetric
set_option maxHeartbeats 1200000

lemma fderiv_eventuallyEq_cobounded {F G : ℂ → CostaAmbient}
    (h : F =ᶠ[cobounded ℂ] G) :
    ∀ᶠ w in cobounded ℂ, fderiv ℝ F w = fderiv ℝ G w := by
  obtain ⟨R, _, htail⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).mem_iff.mp h
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) (R + 1)] with w hw
  have hwR : R < ‖w‖ := by linarith
  let δ : ℝ := (‖w‖ - R) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have heq : F =ᶠ[𝓝 w] G := by
    filter_upwards [Metric.ball_mem_nhds w hδ] with z hz
    have hzw : ‖z - w‖ < δ := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hz
    have hzR : R ≤ ‖z‖ := by
      have htriangle : ‖w‖ ≤ ‖z‖ + ‖z - w‖ := by
        calc
          ‖w‖ = ‖(w - z) + z‖ := by congr 1; abel
          _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
          _ = ‖z - w‖ + ‖z‖ := by rw [norm_sub_rev]
          _ = ‖z‖ + ‖z - w‖ := by ring
      dsimp [δ] at hzw
      linarith
    exact htail hzR
  exact heq.fderiv_eq

lemma costaPlanarGraphParameter_eventually_contDiffAt_one :
    ∀ᶠ w in cobounded ℂ, ContDiffAt ℝ 1 costaPlanarGraphParameter w := by
  have hsymm : ∀ᶠ q in 𝓝 (0 : ℂ),
      ContDiffAt ℝ 1 (costaPlanarInversionChart.symm : ℂ → ℂ) q :=
    (contDiffAt_costaPlanarInversionChart_symm.of_le (by norm_num) :
      ContDiffAt ℝ 1 (costaPlanarInversionChart.symm : ℂ → ℂ) 0).eventually
      (by norm_num)
  filter_upwards [tendsto_costaHorizontalInversion.eventually hsymm,
    eventually_cobounded_le_norm (E := ℂ) 1] with w hsymm hw
  have hw0 : w ≠ 0 := by
    intro h
    norm_num [h] at hw
  exact hsymm.comp w
    ((contDiffAt_costaHorizontalInversion hw0).of_le (by norm_num))

lemma costaPlanarGraph_reading_maps_eventually_equal :
    (costaEuclideanCover ∘ costaPlanarGraphParameter) =ᶠ[cobounded ℂ]
      (fun w => graphAmbientEquiv (w, costaPlanarGraphHeight w)) := by
  filter_upwards [costaPlanarGraph_eventually_position] with w hw
  simpa [graphAmbientEquiv, graphLinearEquiv] using hw

lemma costaPlanarGraph_reading_derivatives_eventually_equal :
    ∀ᶠ w in cobounded ℂ,
      fderiv ℝ (costaEuclideanCover ∘ costaPlanarGraphParameter) w =
        fderiv ℝ (fun x => graphAmbientEquiv (x, costaPlanarGraphHeight x)) w :=
  fderiv_eventuallyEq_cobounded costaPlanarGraph_reading_maps_eventually_equal

lemma costaGaussNormal_planarEnd_vertical_negative :
    ∀ᶠ w in cobounded ℂ,
      costaGaussNormal (costaPlanarGraphParameter w) 2 < 0 := by
  have hlimit := tendsto_costaGaussNormal_planarEnd.comp tendsto_costaPlanarGraphParameter
  have hcoord : ContinuousAt (fun n : CostaAmbient => n 2)
      (-costaVerticalUnitDirection) := by fun_prop
  have hscalar := hcoord.tendsto.comp hlimit
  have hneg : Set.Iio (0 : ℝ) ∈ 𝓝 (-1 : ℝ) :=
    isOpen_Iio.mem_nhds (by norm_num)
  have htail := hscalar.eventually hneg
  have hcoord0 : (-costaVerticalUnitDirection) 2 = -1 := by
    simp [costaVerticalUnitDirection, costaAmbientCoordinates]
  change ∀ᶠ w in cobounded ℂ,
    (fun n : CostaAmbient => n 2) (costaGaussNormal
      (costaPlanarGraphParameter w)) < 0 at htail
  filter_upwards [htail] with w hw
  simpa only [hcoord0] using hw

/-- Along the actual planar graph, the article's oriented Gauss normal is the
negative of the upward normal determined by the actual graph derivative. This
uses the actual Costa immersion differential and its normal line; the sign is
fixed by the computed downward planar-end limit. -/
theorem costaGraphUnitNormal_eq_neg_costaGaussNormal_planarEnd :
    ∀ᶠ w in cobounded ℂ,
      graphUnitNormal (fderiv ℝ costaPlanarGraphHeight w) =
        -costaGaussNormal (costaPlanarGraphParameter w) := by
  have hregular := costaPlanarGraphParameter_eventually_regular
  have hparam := costaPlanarGraphParameter_eventually_contDiffAt_one
  have hheight := costaPlanarGraphHeight_eventually_contDiffAt
  have hderivative := costaPlanarGraph_reading_derivatives_eventually_equal
  have hnegative := costaGaussNormal_planarEnd_vertical_negative
  filter_upwards [hregular, hparam, hheight, hderivative, hnegative]
    with w hz hparam hheight hderivative hnegative
  let z := costaPlanarGraphParameter w
  let d := fderiv ℝ costaPlanarGraphHeight w
  let n : CostaAmbient := graphUnitNormal d
  have hparamHas : HasFDerivAt costaPlanarGraphParameter
      (fderiv ℝ costaPlanarGraphParameter w) w :=
    (hparam.differentiableAt (by norm_num)).hasFDerivAt
  have hcoverHas := (hasFDerivAt_costaEuclideanCover hz).comp w hparamHas
  have hcoverFDeriv :
      fderiv ℝ (costaEuclideanCover ∘ costaPlanarGraphParameter) w =
        (costaEuclideanDifferential z).comp
          (fderiv ℝ costaPlanarGraphParameter w) := by
    simpa only [fderiv_costaEuclideanCover hz] using hcoverHas.fderiv
  have hheightDiff : DifferentiableAt ℝ costaPlanarGraphHeight w :=
    hheight.differentiableAt (by norm_num)
  have hgraphHas := hasFDerivAt_openGraphReading hheightDiff
  have hgraphFDeriv :
      fderiv ℝ (fun x => graphAmbientEquiv (x, costaPlanarGraphHeight x)) w =
        openGraphDifferential d := hgraphHas.fderiv
  have htangent (v : ℂ) :
      costaEuclideanDifferential z (fderiv ℝ costaPlanarGraphParameter w v) =
        graphAmbientEquiv (v, d v) := by
    have hv := congrArg (fun L : ℂ →L[ℝ] CostaAmbient => L v) hderivative
    rw [hcoverFDeriv, hgraphFDeriv] at hv
    simpa [openGraphDifferential, ContinuousLinearMap.comp_apply] using hv
  have hparamInj : Function.Injective (fderiv ℝ costaPlanarGraphParameter w) := by
    have hker : ∀ v : ℂ, fderiv ℝ costaPlanarGraphParameter w v = 0 → v = 0 := by
      intro v hv
      have hzero := htangent v
      rw [hv] at hzero
      have hpair : (v, d v) = (0, 0) := by
        apply graphAmbientEquiv.injective
        simpa using hzero.symm
      exact congrArg Prod.fst hpair
    intro v₁ v₂ h
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, h]
    simp
  have hparamSurj : Function.Surjective (fderiv ℝ costaPlanarGraphParameter w) :=
    (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ costaPlanarGraphParameter w).toLinearMap)).mp hparamInj
  have hnormal : n ∈
      (LinearMap.range (costaEuclideanDifferential z).toLinearMap)ᗮ := by
    apply (LinearMap.range (costaEuclideanDifferential z).toLinearMap).mem_orthogonal n |>.mpr
    intro y hy
    obtain ⟨u, rfl⟩ := hy
    obtain ⟨v, hv⟩ := hparamSurj u
    rw [← hv]
    rw [real_inner_comm]
    change inner ℝ (graphUnitNormal d) (costaEuclideanDifferential z
      (fderiv ℝ costaPlanarGraphParameter w v)) = 0
    rw [htangent v, graphUnitNormal]
    simp only [real_inner_smul_left, graphRawNormal_inner_tangent, mul_zero]
  let c : ℝ := inner ℝ (costaGaussNormal z) n
  have hspace : n = c • costaGaussNormal z := by
    simpa [c] using costaCoverNormalVector_eq_inner_smul hz n hnormal
  have hcneg : c < 0 := by
    have hcoord := congrArg (fun x : CostaAmbient => x 2) hspace
    have hcoord' : n 2 = c * costaGaussNormal z 2 := by simpa using hcoord
    have hnpos : 0 < n 2 := graphUnitNormal_vertical_pos d
    rw [hcoord'] at hnpos
    nlinarith
  have hnSq : ‖n‖ ^ 2 = 1 := by
    simpa [real_inner_self_eq_norm_sq] using graphUnitNormal_inner_self d
  have hn : ‖n‖ = 1 := by nlinarith [norm_nonneg n, hnSq]
  have habs : |c| = 1 := by
    have heq := congrArg norm hspace
    simpa [hn, norm_smul, costaGaussNormal_norm, Real.norm_eq_abs] using heq.symm
  have hc : c = -1 := by
    rw [abs_of_neg hcneg] at habs
    linarith
  have hresult : n = -costaGaussNormal z := by
    rw [hspace, hc]
    simp
  simpa [n, z] using hresult

/-- The article's planar normal speed is exactly the reciprocal of the actual
Euclidean graph slope factor on a common tail. -/
theorem costaArticlePlanarEndTheta_eq_inv_slopeFactor :
    ∀ᶠ w in cobounded ℂ,
      costaArticlePlanarEndTheta w =
        (costaPlanarEndSlopeFactor (costaHorizontalInversion w))⁻¹ := by
  have hnormal := costaGraphUnitNormal_eq_neg_costaGaussNormal_planarEnd
  have hinv : Tendsto costaHorizontalInversion (cobounded ℂ)
      (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact tendsto_costaHorizontalInversion
    · filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with w hw
      exact costaHorizontalInversion_ne_zero (by
        intro h
        norm_num [h] at hw)
  have hslope := hinv.eventually costaPlanarEndSlopeFactor_eq_article_eventually
  have hnonzero := eventually_cobounded_le_norm (E := ℂ) 1
  filter_upwards [hnormal, hslope, hnonzero] with w hnormal hslope hw
  let d := fderiv ℝ costaPlanarGraphHeight w
  have htheta : costaArticlePlanarEndTheta w = (graphUnitNormal d) 2 := by
    unfold costaArticlePlanarEndTheta
    rw [show costaGaussNormal (costaPlanarGraphParameter w) = -graphUnitNormal d by
      rw [hnormal, neg_neg]]
    rw [inner_neg_right, inner_neg_left]
    simp only [neg_neg]
    rw [real_inner_comm]
    rw [costaVerticalUnitDirection_inner]
  have hfactor : costaPlanarEndSlopeFactor (costaHorizontalInversion w) =
      Real.sqrt (graphSlopeSquare costaPlanarGraphHeight w) := by
    rw [costaHorizontalInversion_involutive w] at hslope
    exact hslope
  have hvertical : (graphUnitNormal d) 2 =
      (Real.sqrt (graphSlopeSquare costaPlanarGraphHeight w))⁻¹ := by
    have hcoord : (graphUnitNormal d) 2 =
        (Real.sqrt (graphNormalSquare d))⁻¹ := by
      simp [graphUnitNormal, graphRawNormal, graphNormalSquare, graphGradient,
        graphAmbientEquiv, graphLinearEquiv]
    simpa [graphNormalSquare, graphSlopeSquare, graphSlopeX, graphSlopeY, d]
      using hcoord
  rw [htheta, hvertical, hfactor]

theorem costaArticlePhysicalHoleSourceTrace_eq_planar_chart_reading_of_interior
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (w : ℂ)
    (hinterior : costaTorusProjection (costaPlanarGraphParameter w) ∈
      interior (costaPhysicalHoleDomain ε)) :
    costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaPlanarGraphParameter w =
      openLiftReading (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε)
        (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
        (costaPlanarGraphParameter w) := by
  let z : costaPhysicalHoleInteriorLift ε :=
    ⟨costaPlanarGraphParameter w, hinterior⟩
  have hcarrier : costaPhysicalHoleInteriorReading ε z =
      ⟨costaTorusProjection (costaPlanarGraphParameter w), interior_subset hinterior⟩ := by
    apply Subtype.ext
    rfl
  rw [costaArticlePhysicalHoleSourceTrace_of_mem hHM ε hε α u
    costaPlanarGraphParameter w (interior_subset hinterior)]
  have hread := openLiftReading_mem (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε)
    (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1) z
  have hread' : openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
      (costaPlanarGraphParameter w) =
        costaPhysicalHoleWeightedSourceValue hHM ε hε α u
          ⟨costaTorusProjection (costaPlanarGraphParameter w), interior_subset hinterior⟩ := by
    rw [← hcarrier, hread]
    rfl
  exact hread'.symm

/-- On a common physical tail, the actual source trace read by the flow equals
the weighted source's open-lift value in the compactified planar chart. -/
theorem exists_costaArticlePhysicalHoleSourceTrace_eq_planar_chart_reading
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    ∃ R : ℝ, 0 < R ∧ ∀ w : ℂ, R ≤ ‖w‖ →
      costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaPlanarGraphParameter w =
        openLiftReading (costaPhysicalHoleInteriorLift ε)
          (costaPhysicalHoleInteriorReading ε)
          (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
          (costaPlanarGraphParameter w) := by
  obtain ⟨T, hT, hends⟩ := exists_costaArticleEndGraph_theta_gt_three_quarters
  let R := max T (2 * costaArticleScaleRadius hHM)
  have hR : 0 < R := by
    dsimp [R]
    positivity [costaArticleScaleRadius_pos hHM]
  refine ⟨R, hR, ?_⟩
  intro w hw
  have hwT : T ≤ ‖w‖ := (le_max_left _ _).trans hw
  have hwScale : 2 * costaArticleScaleRadius hHM ≤ ‖w‖ :=
    (le_max_right _ _).trans hw
  obtain ⟨hz, hposition, _⟩ := hends w hwT
  let z := costaPlanarGraphParameter w
  let q : CostaParameterTorus := costaTorusProjection z
  have hhorizontal : costaArticleAmbientHorizontalPosition (costaEuclideanCover z) = w := by
    rw [hposition]
    apply Complex.ext <;> simp [costaArticleAmbientHorizontalPosition]
  have hnorm : 2 * costaArticleScaleRadius hHM ≤ ‖costaEuclideanCover z‖ := by
    calc
      2 * costaArticleScaleRadius hHM ≤ ‖w‖ := hwScale
      _ = ‖costaArticleAmbientHorizontalPosition (costaEuclideanCover z)‖ := by
        rw [hhorizontal]
      _ ≤ ‖costaEuclideanCover z‖ := costaArticleAmbientHorizontalPosition_norm_le _
  have hpositionNorm : 2 * costaArticleScaleRadius hHM ≤ costaTorusPositionNorm q := by
    rw [costaTorusPositionNorm_coe hz]
    exact hnorm
  have hnotU2 : q ∉ costaArticlePhysicalU2 hHM := by
    intro hU2
    exact (not_lt_of_ge hpositionNorm) hU2.2
  have hweight : ε < costaArticleSaddleWeight hHM q := by
    have hlarge := (costaArticleSaddleWeight_bounds_outside_U2 hHM q hnotU2).1
    linarith
  have hinterior : q ∈ interior (costaPhysicalHoleDomain ε) :=
    costaPhysicalHole_strict_weight_mem_interior hHM ε hεscale q hweight
  have hzInterior : costaTorusProjection z ∈ interior (costaPhysicalHoleDomain ε) :=
    hinterior
  simpa [z] using costaArticlePhysicalHoleSourceTrace_eq_planar_chart_reading_of_interior
    hHM ε hε α u w hzInterior

/-- The actual article's planar-end graph height after the time-scaled normal
flow is exactly the compactified corrected-source profile. -/
theorem exists_costaArticlePlanarFlowHeight_eq_correctedProfile
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    ∃ R : ℝ, 0 < R ∧ ∀ w : ℂ, R ≤ ‖w‖ →
      costaPlanarGraphHeight w -
          (costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaPlanarGraphParameter w /
            costaArticlePlanarEndTheta w) =
        costaPlanarEndCorrectedGraphHeight
          (fun q => openLiftReading (costaPhysicalHoleInteriorLift ε)
            (costaPhysicalHoleInteriorReading ε)
            (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
            (costaPlanarInversionChart.symm q))
          (costaHorizontalInversion w) := by
  obtain ⟨Rs, hRs, hsource⟩ :=
    exists_costaArticlePhysicalHoleSourceTrace_eq_planar_chart_reading
      hHM ε hε hεscale α u
  obtain ⟨Rt, _, hRt⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).mem_iff.mp
    costaArticlePlanarEndTheta_eq_inv_slopeFactor
  let R := max Rs Rt
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨R, hR, ?_⟩
  intro w hw
  have hws : Rs ≤ ‖w‖ := (le_max_left _ _).trans hw
  have hwt : Rt ≤ ‖w‖ := (le_max_right _ _).trans hw
  have htrace := hsource w hws
  have htheta := hRt hwt
  change costaArticlePlanarEndTheta w =
    (costaPlanarEndSlopeFactor (costaHorizontalInversion w))⁻¹ at htheta
  unfold costaPlanarEndCorrectedGraphHeight
  rw [htrace, htheta]
  simp [costaPlanarGraphParameter, costaPlanarGraphHeight, div_eq_mul_inv]

end SteklovLean.Costa
