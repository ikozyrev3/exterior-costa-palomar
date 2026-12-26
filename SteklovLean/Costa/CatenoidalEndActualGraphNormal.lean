module

public import SteklovLean.Costa.ArticleEndSourceTrace
public import SteklovLean.Costa.CatenoidalEndActualGraph
public import SteklovLean.Costa.CatenoidalEndCorrectedHeightHolder
public import SteklovLean.Costa.CatenoidalEndCorrectedSource
public import SteklovLean.Costa.EndInversionFirstJetAdapter
public import SteklovLean.Costa.EndInversionGraphOperator
public import SteklovLean.Costa.OpenGraphSecondFundamental
public import SteklovLean.Costa.PhysicalHoleInteriorWeightBalls
public import SteklovLean.Costa.SaddleGraphNormalAgreement

@[expose] public section

/-! The article's catenoidal end speed is the vertical component of the
actual graph normal, and its reciprocal agrees with the compactified slope
factor from the inverted logarithmic graph formula. -/

noncomputable section
namespace SteklovLean.Costa

open Filter Bornology
open scoped Topology ContDiff RealInnerProductSpace NNReal
open SteklovLean.ImmersionInducedMetric

lemma costaEnd_fderiv_eventuallyEq_cobounded
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F G : ℂ → E}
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

theorem tendsto_costaEndInversion_cobounded_nhdsWithin :
    Tendsto endInversion (cobounded ℂ) (𝓝[≠] (0 : ℂ)) := by
  have hinv : Tendsto (fun w : ℂ => ‖w‖⁻¹) (cobounded ℂ) (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_norm_cobounded_atTop (E := ℂ))
  have heq : (fun w : ℂ => ‖endInversion w‖) =ᶠ[cobounded ℂ]
      (fun w => ‖w‖⁻¹) := by
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with w hw
    have hw0 : w ≠ 0 := by
      intro h
      norm_num [h] at hw
    exact norm_endInversion hw0
  have hnorm : Tendsto (fun w : ℂ => ‖endInversion w‖)
      (cobounded ℂ) (𝓝 (0 : ℝ)) := by
    apply Tendsto.congr' heq.symm
    exact hinv
  have hzero : Tendsto endInversion (cobounded ℂ) (𝓝 (0 : ℂ)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_zero] using hnorm
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact hzero
  · filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with w hw
    have hw0 : w ≠ 0 := by
      intro h
      norm_num [h] at hw
    intro hzero
    have hback := endInversion_involutive hw0
    rw [hzero] at hback
    exact hw0 (by simpa [endInversion] using hback.symm)

theorem costaEndGraphUnitNormal_eq_GaussNormal_of_tail
    (γ : ℂ → ℂ) (height : ℂ → ℝ)
    (hregular : ∀ᶠ w in cobounded ℂ, γ w ∈ costaRegularParameters)
    (hposition : (costaEuclideanCover ∘ γ) =ᶠ[cobounded ℂ]
      (fun w => graphAmbientEquiv (w, height w)))
    (hγ : ∀ᶠ w in cobounded ℂ, ContDiffAt ℝ 1 γ w)
    (hheight : ∀ᶠ w in cobounded ℂ, ContDiffAt ℝ 1 height w)
    (hpositive : ∀ᶠ w in cobounded ℂ, 0 < costaGaussNormal (γ w) 2) :
    ∀ᶠ w in cobounded ℂ,
      graphUnitNormal (fderiv ℝ height w) = costaGaussNormal (γ w) := by
  have hderivative := costaEnd_fderiv_eventuallyEq_cobounded hposition
  filter_upwards [hregular, hderivative, hγ, hheight, hpositive]
    with w hz hderivative hγ hheight hpositive
  let z := γ w
  let d := fderiv ℝ height w
  let n : CostaAmbient := graphUnitNormal d
  have hγHas : HasFDerivAt γ (fderiv ℝ γ w) w :=
    (hγ.differentiableAt (by norm_num)).hasFDerivAt
  have hcoverHas := (hasFDerivAt_costaEuclideanCover hz).comp w hγHas
  have hcoverFDeriv :
      fderiv ℝ (costaEuclideanCover ∘ γ) w =
        (costaEuclideanDifferential z).comp (fderiv ℝ γ w) := by
    simpa only [fderiv_costaEuclideanCover hz] using hcoverHas.fderiv
  have hheightDiff : DifferentiableAt ℝ height w :=
    hheight.differentiableAt (by norm_num)
  have hgraphHas := hasFDerivAt_openGraphReading hheightDiff
  have hgraphFDeriv :
      fderiv ℝ (fun x => graphAmbientEquiv (x, height x)) w =
        openGraphDifferential d := hgraphHas.fderiv
  have htangent (v : ℂ) :
      costaEuclideanDifferential z (fderiv ℝ γ w v) =
        graphAmbientEquiv (v, d v) := by
    have hv := congrArg (fun L : ℂ →L[ℝ] CostaAmbient => L v) hderivative
    rw [hcoverFDeriv, hgraphFDeriv] at hv
    simpa [openGraphDifferential, ContinuousLinearMap.comp_apply] using hv
  have hγInj : Function.Injective (fderiv ℝ γ w) := by
    have hker : ∀ v : ℂ, fderiv ℝ γ w v = 0 → v = 0 := by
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
  have hγSurj : Function.Surjective (fderiv ℝ γ w) :=
    (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ γ w).toLinearMap)).mp hγInj
  have hnormal : n ∈
      (LinearMap.range (costaEuclideanDifferential z).toLinearMap)ᗮ := by
    apply (LinearMap.range (costaEuclideanDifferential z).toLinearMap).mem_orthogonal n |>.mpr
    intro y hy
    obtain ⟨u, rfl⟩ := hy
    obtain ⟨v, hv⟩ := hγSurj u
    rw [← hv]
    rw [real_inner_comm]
    change inner ℝ (graphUnitNormal d)
      (costaEuclideanDifferential z (fderiv ℝ γ w v)) = 0
    rw [htangent v, graphUnitNormal]
    simp only [real_inner_smul_left, graphRawNormal_inner_tangent, mul_zero]
  let c : ℝ := inner ℝ (costaGaussNormal z) n
  have hspace : n = c • costaGaussNormal z := by
    simpa [c] using costaCoverNormalVector_eq_inner_smul hz n hnormal
  have hcpos : 0 < c := by
    have hcoord := congrArg (fun x : CostaAmbient => x 2) hspace
    have hcoord' : n 2 = c * (costaGaussNormal z) 2 := by simpa using hcoord
    have hprod : 0 < c * (costaGaussNormal z) 2 := by
      rw [← hcoord']
      exact graphUnitNormal_vertical_pos d
    exact (mul_pos_iff_of_pos_right hpositive).mp hprod
  have hnSq : ‖n‖ ^ 2 = 1 := by
    simpa [real_inner_self_eq_norm_sq] using graphUnitNormal_inner_self d
  have hn : ‖n‖ = 1 := by nlinarith [norm_nonneg n, hnSq]
  have habs : |c| = 1 := by
    have heq := congrArg norm hspace
    simpa [hn, norm_smul, costaGaussNormal_norm, Real.norm_eq_abs] using heq.symm
  have hc : c = 1 := by
    rw [abs_of_pos hcpos] at habs
    exact habs
  have hresult : n = costaGaussNormal z := by
    rw [hspace, hc, one_smul]
  simpa [n, z] using hresult

lemma costaLowerCatenoidalGraph_position_eventually :
    (costaEuclideanCover ∘ (fun w => (1 / 2 : ℂ) + costaHalfGraphDisplacement w)) =ᶠ[
      cobounded ℂ] (fun w => graphAmbientEquiv (w, costaHalfGraphHeight w)) := by
  filter_upwards [costaHalfGraph_eventually_position] with w hw
  simpa [graphAmbientEquiv, graphLinearEquiv] using hw

lemma costaUpperCatenoidalGraph_position_eventually :
    (costaEuclideanCover ∘ costaUpperGraphParameter) =ᶠ[cobounded ℂ]
      (fun w => graphAmbientEquiv (w, costaUpperGraphHeight w)) := by
  filter_upwards [costaUpperGraph_eventually_position] with w hw
  simpa [graphAmbientEquiv, graphLinearEquiv] using hw

lemma costaLowerCatenoidalGraph_parameter_contDiffAt_eventually :
    ∀ᶠ w in cobounded ℂ,
      ContDiffAt ℝ 1 (fun w => (1 / 2 : ℂ) + costaHalfGraphDisplacement w) w := by
  filter_upwards [costaHalfGraphDisplacement_eventually_contDiffAt] with w hw
  exact contDiffAt_const.add (hw.of_le (by norm_num))

lemma costaUpperCatenoidalGraph_parameter_contDiffAt_eventually :
    ∀ᶠ w in cobounded ℂ, ContDiffAt ℝ 1 costaUpperGraphParameter w := by
  filter_upwards [tendsto_negative_quarter_turn_cobounded.eventually
    costaHalfGraphDisplacement_eventually_contDiffAt] with w hw
  have hrotate : ContDiffAt ℝ 1 (fun z : ℂ => -Complex.I * z) w := by fun_prop
  have hdisp : ContDiffAt ℝ 1 costaHalfGraphDisplacement (-Complex.I * w) :=
    hw.of_le (by norm_num)
  have hinner : ContDiffAt ℝ 1
      (fun z : ℂ => (1 / 2 : ℂ) + costaHalfGraphDisplacement (-Complex.I * z)) w := by
    exact contDiffAt_const.add (hdisp.comp w hrotate)
  change ContDiffAt ℝ 1 (fun z : ℂ => Complex.I *
    ((1 / 2 : ℂ) + costaHalfGraphDisplacement (-Complex.I * z))) w
  exact contDiffAt_const.mul hinner

lemma costaLowerCatenoidalGaussNormal_vertical_pos :
    ∀ᶠ w in cobounded ℂ,
      0 < costaGaussNormal ((1 / 2 : ℂ) + costaHalfGraphDisplacement w) 2 := by
  have hc : ContinuousAt (fun n : CostaAmbient => n 2) costaVerticalUnitDirection := by
    fun_prop
  have hlim := hc.tendsto.comp tendsto_costaGaussNormal_lowerEndGraph
  have hcoord : costaVerticalUnitDirection 2 = 1 := by
    simp [costaVerticalUnitDirection, costaAmbientCoordinates]
  have hlim' : Tendsto
      (fun w : ℂ => costaGaussNormal
        ((1 / 2 : ℂ) + costaHalfGraphDisplacement w) 2)
      (cobounded ℂ) (𝓝 (1 : ℝ)) := by
    convert hlim using 1 <;> ext w <;> simp [Function.comp_apply, hcoord]
  exact hlim'.eventually (isOpen_Ioi.mem_nhds (by norm_num))

lemma costaUpperCatenoidalGaussNormal_vertical_pos :
    ∀ᶠ w in cobounded ℂ, 0 < costaGaussNormal (costaUpperGraphParameter w) 2 := by
  have hc : ContinuousAt (fun n : CostaAmbient => n 2) costaVerticalUnitDirection := by
    fun_prop
  have hlim := hc.tendsto.comp tendsto_costaGaussNormal_upperEndGraph
  have hcoord : costaVerticalUnitDirection 2 = 1 := by
    simp [costaVerticalUnitDirection, costaAmbientCoordinates]
  have hlim' : Tendsto
      (fun w : ℂ => costaGaussNormal (costaUpperGraphParameter w) 2)
      (cobounded ℂ) (𝓝 (1 : ℝ)) := by
    convert hlim using 1 <;> ext w <;> simp [Function.comp_apply, hcoord]
  exact hlim'.eventually (isOpen_Ioi.mem_nhds (by norm_num))

theorem endInversionGraphHeight_sqrtSlope_eq_catenoidalFactor
    {x : ℂ} (hx : x ≠ 0) (a b : ℝ) (h : ℂ → ℝ)
    (hh : ContDiffAt ℝ 1 h (endInversion x)) :
    Real.sqrt (graphSlopeSquare (endInversionGraphHeight a b h) x) =
      costaCatenoidalEndSlopeFactor a h (endInversion x) := by
  let y := endInversion x
  have hgrad₁ := endInversionGraphHeight_fderiv_re_eq_grad₁ hx a b h hh
  have hgrad₂ := endInversionGraphHeight_fderiv_im_eq_grad₂ hx a b h hh
  have hgraph : graphSlopeSquare (endInversionGraphHeight a b h) x =
      1 + endInversionLogS y.re y.im *
        EndInversionMinimalJet.B a y.re y.im
          (fderiv ℝ h y 1) (fderiv ℝ h y Complex.I) := by
    rw [graphSlopeSquare, graphSlopeX, graphSlopeY, hgrad₁, hgrad₂]
    simpa [y, endInversionLogS, EndInversionMinimalJet.s] using
      EndInversionMinimalJet.sourceGradientNorm_eq a y.re y.im
        (fderiv ℝ h y 1) (fderiv ℝ h y Complex.I)
  rw [hgraph]
  simp [costaCatenoidalEndSlopeFactor, endInversionLogDenominatorRoot,
    endInversionLogGraphJet, endInversionLogS, y]

/-- On the actual lower catenoidal graph tail, article theta is the reciprocal
of the exact compactified normal-to-vertical multiplier. The equality uses
the Costa immersion differential and its oriented Gauss normal. -/
theorem costaArticleLowerEndTheta_eq_inv_catenoidalSlopeFactor :
    ∀ᶠ w in cobounded ℂ,
      costaArticleLowerEndTheta w =
        (costaCatenoidalEndSlopeFactor (-costaCatenoidLogCoefficient)
          costaHalfInvertedGraphCorrection (endInversion w))⁻¹ := by
  have hheight : ∀ᶠ w in cobounded ℂ,
      ContDiffAt ℝ 1 costaHalfGraphHeight w := by
    filter_upwards [costaHalfGraphHeight_eventually_contDiffAt] with w hw
    exact hw.of_le (by norm_num)
  have hnormal := costaEndGraphUnitNormal_eq_GaussNormal_of_tail
    (fun w => (1 / 2 : ℂ) + costaHalfGraphDisplacement w)
    costaHalfGraphHeight costaHalfGraphDisplacement_eventually_regular
    costaLowerCatenoidalGraph_position_eventually
    costaLowerCatenoidalGraph_parameter_contDiffAt_eventually
    hheight
    costaLowerCatenoidalGaussNormal_vertical_pos
  have hmodelD := costaEnd_fderiv_eventuallyEq_cobounded
    costaHalfGraphHeight_eventually_eq_endInversionGraphHeight
  have hregular : ∀ᶠ w in cobounded ℂ,
      ContDiffAt ℝ 1 costaHalfInvertedGraphCorrection (endInversion w) :=
    tendsto_costaEndInversion_cobounded_nhdsWithin.eventually
      ((contDiffAt_costaHalfInvertedGraphCorrection.of_le (by norm_num)).eventually
        (by norm_num) |>.filter_mono nhdsWithin_le_nhds)
  filter_upwards [hnormal, hmodelD, hregular,
    eventually_cobounded_le_norm (E := ℂ) 1] with w hnormal hmodelD hregular hw
  have hw0 : w ≠ 0 := by
    intro h
    norm_num [h] at hw
  let d := fderiv ℝ costaHalfGraphHeight w
  have hnormal' : costaGaussNormal
      ((1 / 2 : ℂ) + costaHalfGraphDisplacement w) = graphUnitNormal d := hnormal.symm
  have htheta : costaArticleLowerEndTheta w = (graphUnitNormal d) 2 := by
    change inner ℝ costaVerticalUnitDirection
      (costaGaussNormal ((1 / 2 : ℂ) + costaHalfGraphDisplacement w)) = _
    rw [hnormal']
    rw [real_inner_comm, costaVerticalUnitDirection_inner]
  have hmodel : fderiv ℝ costaHalfGraphHeight w =
      fderiv ℝ (endInversionGraphHeight (-costaCatenoidLogCoefficient) 0
        costaHalfInvertedGraphCorrection) w := hmodelD
  have hcoord : (graphUnitNormal d) 2 =
      (Real.sqrt (graphNormalSquare d))⁻¹ := by
    simp [graphUnitNormal, graphRawNormal, graphNormalSquare, graphGradient,
      graphAmbientEquiv, graphLinearEquiv]
  have hvertical : (graphUnitNormal d) 2 =
      (Real.sqrt (graphSlopeSquare costaHalfGraphHeight w))⁻¹ := by
    simpa [graphNormalSquare, graphSlopeSquare, graphSlopeX, graphSlopeY, d]
      using hcoord
  have hslope : graphSlopeSquare costaHalfGraphHeight w =
      graphSlopeSquare (endInversionGraphHeight (-costaCatenoidLogCoefficient) 0
        costaHalfInvertedGraphCorrection) w := by
    unfold graphSlopeSquare graphSlopeX graphSlopeY
    rw [hmodel]
  have hroot := endInversionGraphHeight_sqrtSlope_eq_catenoidalFactor
    (x := w) hw0
    (-costaCatenoidLogCoefficient) 0 costaHalfInvertedGraphCorrection hregular
  calc
    costaArticleLowerEndTheta w = (graphUnitNormal d) 2 := htheta
    _ = (Real.sqrt (graphSlopeSquare costaHalfGraphHeight w))⁻¹ := hvertical
    _ = (Real.sqrt (graphSlopeSquare
          (endInversionGraphHeight (-costaCatenoidLogCoefficient) 0
            costaHalfInvertedGraphCorrection) w))⁻¹ := by rw [hslope]
    _ = (costaCatenoidalEndSlopeFactor (-costaCatenoidLogCoefficient)
          costaHalfInvertedGraphCorrection (endInversion w))⁻¹ := by rw [hroot]

/-- On the actual upper catenoidal graph tail, the article speed has the same
inverse-slope interpretation with the upper signed logarithmic coefficient
and the actual upper compactified height correction. -/
theorem costaArticleUpperEndTheta_eq_inv_catenoidalSlopeFactor :
    ∀ᶠ w in cobounded ℂ,
      costaArticleUpperEndTheta w =
        (costaCatenoidalEndSlopeFactor costaCatenoidLogCoefficient
          costaUpperInvertedGraphCorrection (endInversion w))⁻¹ := by
  have hheight : ∀ᶠ w in cobounded ℂ,
      ContDiffAt ℝ 1 costaUpperGraphHeight w := by
    filter_upwards [costaUpperGraphHeight_eventually_contDiffAt] with w hw
    exact hw.of_le (by norm_num)
  have hnormal := costaEndGraphUnitNormal_eq_GaussNormal_of_tail
    costaUpperGraphParameter costaUpperGraphHeight
    costaUpperGraphParameter_eventually_regular
    costaUpperCatenoidalGraph_position_eventually
    costaUpperCatenoidalGraph_parameter_contDiffAt_eventually
    hheight costaUpperCatenoidalGaussNormal_vertical_pos
  have hmodelD := costaEnd_fderiv_eventuallyEq_cobounded
    costaUpperGraphHeight_eventually_eq_endInversionGraphHeight
  have hregular : ∀ᶠ w in cobounded ℂ,
      ContDiffAt ℝ 1 costaUpperInvertedGraphCorrection (endInversion w) :=
    tendsto_costaEndInversion_cobounded_nhdsWithin.eventually
      ((contDiffAt_costaUpperInvertedGraphCorrection.of_le (by norm_num)).eventually
        (by norm_num) |>.filter_mono nhdsWithin_le_nhds)
  filter_upwards [hnormal, hmodelD, hregular,
    eventually_cobounded_le_norm (E := ℂ) 1] with w hnormal hmodelD hregular hw
  have hw0 : w ≠ 0 := by
    intro h
    norm_num [h] at hw
  let d := fderiv ℝ costaUpperGraphHeight w
  have hnormal' : costaGaussNormal (costaUpperGraphParameter w) = graphUnitNormal d :=
    hnormal.symm
  have htheta : costaArticleUpperEndTheta w = (graphUnitNormal d) 2 := by
    change inner ℝ costaVerticalUnitDirection
      (costaGaussNormal (costaUpperGraphParameter w)) = _
    rw [hnormal']
    rw [real_inner_comm, costaVerticalUnitDirection_inner]
  have hmodel : fderiv ℝ costaUpperGraphHeight w =
      fderiv ℝ (endInversionGraphHeight costaCatenoidLogCoefficient 0
        costaUpperInvertedGraphCorrection) w := hmodelD
  have hcoord : (graphUnitNormal d) 2 =
      (Real.sqrt (graphNormalSquare d))⁻¹ := by
    simp [graphUnitNormal, graphRawNormal, graphNormalSquare, graphGradient,
      graphAmbientEquiv, graphLinearEquiv]
  have hvertical : (graphUnitNormal d) 2 =
      (Real.sqrt (graphSlopeSquare costaUpperGraphHeight w))⁻¹ := by
    simpa [graphNormalSquare, graphSlopeSquare, graphSlopeX, graphSlopeY, d]
      using hcoord
  have hslope : graphSlopeSquare costaUpperGraphHeight w =
      graphSlopeSquare (endInversionGraphHeight costaCatenoidLogCoefficient 0
        costaUpperInvertedGraphCorrection) w := by
    unfold graphSlopeSquare graphSlopeX graphSlopeY
    rw [hmodel]
  have hroot := endInversionGraphHeight_sqrtSlope_eq_catenoidalFactor
    (x := w) hw0 costaCatenoidLogCoefficient 0 costaUpperInvertedGraphCorrection hregular
  calc
    costaArticleUpperEndTheta w = (graphUnitNormal d) 2 := htheta
    _ = (Real.sqrt (graphSlopeSquare costaUpperGraphHeight w))⁻¹ := hvertical
    _ = (Real.sqrt (graphSlopeSquare
          (endInversionGraphHeight costaCatenoidLogCoefficient 0
            costaUpperInvertedGraphCorrection) w))⁻¹ := by rw [hslope]
    _ = (costaCatenoidalEndSlopeFactor costaCatenoidLogCoefficient
          costaUpperInvertedGraphCorrection (endInversion w))⁻¹ := by rw [hroot]


lemma costaLowerCatenoidalEndParameter_endInversion_eq_graphParameter
    (w : ℂ) :
    costaLowerCatenoidalEndParameter (endInversion w) =
      (1 / 2 : ℂ) + costaHalfGraphDisplacement w := by
  unfold costaLowerCatenoidalEndParameter costaHalfGraphDisplacement
  rw [conj_endInversion_eq_inv]
  simp [costaCatenoidHorizontalInversion, div_eq_mul_inv]

lemma costaUpperCatenoidalEndParameter_endInversion_eq_graphParameter
    (w : ℂ) :
    costaUpperCatenoidalEndParameter (endInversion w) = costaUpperGraphParameter w := by
  unfold costaUpperCatenoidalEndParameter costaUpperGraphParameter
  rw [← endInversion_neg_I_mul]
  rw [costaLowerCatenoidalEndParameter_endInversion_eq_graphParameter]

theorem costaArticleActualCatenoidalGraphPoint_mem_interior
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hεscale : ε < costaArticleScaleRadius hHM)
    (γ : ℂ → ℂ) (w : ℂ)
    (hregular : γ w ∈ costaRegularParameters)
    (hposition : ∃ h : ℝ, costaEuclideanCover (γ w) =
      WithLp.toLp 2 ![w.re, w.im, h])
    (hlarge : 2 * costaArticleScaleRadius hHM ≤ ‖w‖) :
    costaTorusProjection (γ w) ∈ interior (costaPhysicalHoleDomain ε) := by
  let q : CostaParameterTorus := costaTorusProjection (γ w)
  obtain ⟨height, hposition⟩ := hposition
  have hhorizontal :
      costaArticleAmbientHorizontalPosition (costaEuclideanCover (γ w)) = w := by
    rw [hposition]
    apply Complex.ext <;> simp [costaArticleAmbientHorizontalPosition]
  have hnorm : 2 * costaArticleScaleRadius hHM ≤ ‖costaEuclideanCover (γ w)‖ := by
    calc
      2 * costaArticleScaleRadius hHM ≤ ‖w‖ := hlarge
      _ = ‖costaArticleAmbientHorizontalPosition (costaEuclideanCover (γ w))‖ := by
        rw [hhorizontal]
      _ ≤ ‖costaEuclideanCover (γ w)‖ := costaArticleAmbientHorizontalPosition_norm_le _
  have hpositionNorm : 2 * costaArticleScaleRadius hHM ≤ costaTorusPositionNorm q := by
    rw [costaTorusPositionNorm_coe hregular]
    exact hnorm
  have hnotU2 : q ∉ costaArticlePhysicalU2 hHM := by
    intro hU2
    exact (not_lt_of_ge hpositionNorm) hU2.2
  have hweight : ε < costaArticleSaddleWeight hHM q := by
    have hlargeWeight := (costaArticleSaddleWeight_bounds_outside_U2 hHM q hnotU2).1
    linarith [costaArticleScaleRadius_pos hHM]
  exact costaPhysicalHole_strict_weight_mem_interior hHM ε hεscale q hweight

/-- On the actual lower catenoidal tail, the physical source read by the
article flow is precisely the open-lift source readout in the genuine
compactified end chart. -/
theorem costaArticleLowerEndSourceTrace_eq_catenoidalChartReadout_of_interior
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (w : ℂ)
    (hinterior : costaTorusProjection
      ((1 / 2 : ℂ) + costaHalfGraphDisplacement w) ∈
        interior (costaPhysicalHoleDomain ε)) :
    costaArticlePhysicalHoleSourceTrace hHM ε hε α u
      (fun z => (1 / 2 : ℂ) + costaHalfGraphDisplacement z) w =
    costaCatenoidalEndWeightedSourceChartReadout hHM
      costaLowerCatenoidalEndParameter ε hε α u (endInversion w) := by
  have hparameter := costaLowerCatenoidalEndParameter_endInversion_eq_graphParameter w
  have hparamInterior :
      costaLowerCatenoidalEndParameter (endInversion w) ∈
        costaPhysicalHoleInteriorLift ε := by
    change costaTorusProjection
      (costaLowerCatenoidalEndParameter (endInversion w)) ∈
        interior (costaPhysicalHoleDomain ε)
    rw [hparameter]
    exact hinterior
  let z : costaPhysicalHoleInteriorLift ε :=
    ⟨costaLowerCatenoidalEndParameter (endInversion w), hparamInterior⟩
  let q : CostaPhysicalHoleCarrier ε :=
    ⟨costaTorusProjection ((1 / 2 : ℂ) + costaHalfGraphDisplacement w),
      interior_subset hinterior⟩
  have hcarrier : costaPhysicalHoleInteriorReading ε z = q := by
    apply Subtype.ext
    simp [costaPhysicalHoleInteriorReading, z, q, hparameter]
  rw [costaArticlePhysicalHoleSourceTrace_of_mem hHM ε hε α u
    (fun z => (1 / 2 : ℂ) + costaHalfGraphDisplacement z) w
    (interior_subset hinterior)]
  have hread := openLiftReading_mem (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε)
    (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1) z
  have hread' : costaCatenoidalEndWeightedSourceChartReadout hHM
      costaLowerCatenoidalEndParameter ε hε α u (endInversion w) =
        costaPhysicalHoleWeightedSourceValue hHM ε hε α u q := by
    unfold costaCatenoidalEndWeightedSourceChartReadout
    rw [← hcarrier, hread]
    rfl
  exact hread'.symm

/-- The upper-end source readout is carried by the actual quarter-turned
Costa parameter and agrees with the corresponding upper compactified chart. -/
theorem costaArticleUpperEndSourceTrace_eq_catenoidalChartReadout_of_interior
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (w : ℂ)
    (hinterior : costaTorusProjection (costaUpperGraphParameter w) ∈
        interior (costaPhysicalHoleDomain ε)) :
    costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaUpperGraphParameter w =
    costaCatenoidalEndWeightedSourceChartReadout hHM
      costaUpperCatenoidalEndParameter ε hε α u (endInversion w) := by
  have hparameter := costaUpperCatenoidalEndParameter_endInversion_eq_graphParameter w
  have hparamInterior :
      costaUpperCatenoidalEndParameter (endInversion w) ∈
        costaPhysicalHoleInteriorLift ε := by
    change costaTorusProjection
      (costaUpperCatenoidalEndParameter (endInversion w)) ∈
        interior (costaPhysicalHoleDomain ε)
    rw [hparameter]
    exact hinterior
  let z : costaPhysicalHoleInteriorLift ε :=
    ⟨costaUpperCatenoidalEndParameter (endInversion w), hparamInterior⟩
  let q : CostaPhysicalHoleCarrier ε :=
    ⟨costaTorusProjection (costaUpperGraphParameter w),
      interior_subset hinterior⟩
  have hcarrier : costaPhysicalHoleInteriorReading ε z = q := by
    apply Subtype.ext
    simp [costaPhysicalHoleInteriorReading, z, q, hparameter]
  rw [costaArticlePhysicalHoleSourceTrace_of_mem hHM ε hε α u costaUpperGraphParameter w
    (interior_subset hinterior)]
  have hread := openLiftReading_mem (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε)
    (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1) z
  have hread' : costaCatenoidalEndWeightedSourceChartReadout hHM
      costaUpperCatenoidalEndParameter ε hε α u (endInversion w) =
        costaPhysicalHoleWeightedSourceValue hHM ε hε α u q := by
    unfold costaCatenoidalEndWeightedSourceChartReadout
    rw [← hcarrier, hread]
    rfl
  exact hread'.symm

/-- A common exterior tail for both true catenoidal parameters lies strictly
inside the actual physical-hole carrier, so both article readouts use the
source rather than their totalized zero branch. -/
theorem exists_costaArticleCatenoidalEndParameters_mem_physicalInterior
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hεscale : ε < costaArticleScaleRadius hHM) :
    ∃ R : ℝ, 0 < R ∧ ∀ w : ℂ, R ≤ ‖w‖ →
      costaTorusProjection ((1 / 2 : ℂ) + costaHalfGraphDisplacement w) ∈
        interior (costaPhysicalHoleDomain ε) ∧
      costaTorusProjection (costaUpperGraphParameter w) ∈
        interior (costaPhysicalHoleDomain ε) := by
  obtain ⟨R₀, hR₀, hends⟩ := exists_costaArticleEndGraph_theta_gt_three_quarters
  let R := max R₀ (2 * costaArticleScaleRadius hHM)
  have hR : 0 < R := by
    dsimp [R]
    positivity [costaArticleScaleRadius_pos hHM]
  refine ⟨R, hR, ?_⟩
  intro w hw
  have hwR₀ : R₀ ≤ ‖w‖ := (le_max_left _ _).trans hw
  have hwlarge : 2 * costaArticleScaleRadius hHM ≤ ‖w‖ :=
    (le_max_right _ _).trans hw
  obtain ⟨_, _, _, hlreg, hlpos, _, hureg, hupos, _⟩ := hends w hwR₀
  have hinteriorLower := costaArticleActualCatenoidalGraphPoint_mem_interior
    hHM ε hεscale (fun z => (1 / 2 : ℂ) + costaHalfGraphDisplacement z) w
    hlreg ⟨costaHalfGraphHeight w, hlpos⟩ hwlarge
  have hinteriorUpper := costaArticleActualCatenoidalGraphPoint_mem_interior
    hHM ε hεscale costaUpperGraphParameter w hureg
    ⟨costaUpperGraphHeight w, hupos⟩ hwlarge
  exact ⟨hinteriorLower, hinteriorUpper⟩

/-- The actual upper graph height has the compactified logarithmic profile
with the article's upper sign and its genuine Costa correction. -/
theorem costaUpperEndHeight_eventually_eq_inversionCoordinateHeight :
    ∀ᶠ y in 𝓝[≠] (0 : ℂ),
      costaUpperEndHeight (costaEndPlaneCoordinate.symm (endInversion y)) =
        endInversionCoordinateHeight costaCatenoidLogCoefficient 0
          costaUpperInvertedGraphCorrection y := by
  have hmodel : ∀ᶠ y in 𝓝[≠] (0 : ℂ),
      costaUpperGraphHeight =ᶠ[𝓝 (endInversion y)]
        endInversionGraphHeight costaCatenoidLogCoefficient 0
          costaUpperInvertedGraphCorrection :=
    tendsto_endInversion_nhdsWithin_cobounded.eventually
      (eventuallyEq_nhds_of_eventuallyEq_cobounded
        costaUpperGraphHeight_eventually_eq_endInversionGraphHeight)
  filter_upwards [hmodel, self_mem_nhdsWithin] with y hyModel hymem
  have hy : y ≠ 0 := by simpa using hymem
  have hval := hyModel.self_of_nhds
  change costaUpperGraphHeight (endInversion y) = _ at hval
  calc
    costaUpperEndHeight (costaEndPlaneCoordinate.symm (endInversion y)) =
        costaUpperGraphHeight (endInversion y) := by
          simp [costaUpperEndHeight, costaEndPlaneCoordinate.apply_symm_apply]
    _ = endInversionGraphHeight costaCatenoidLogCoefficient 0
        costaUpperInvertedGraphCorrection (endInversion y) := hval
    _ = endInversionCoordinateHeight costaCatenoidLogCoefficient 0
        costaUpperInvertedGraphCorrection y :=
      (endInversionCoordinateHeight_eq_sourceHeight hy
        costaCatenoidLogCoefficient 0 costaUpperInvertedGraphCorrection).symm

/-- Both actual catenoidal source traces agree with their compactified
open-lift readouts on a common tail contained in the true physical carrier. -/
theorem exists_costaArticleCatenoidalEndSourceTraces_eq_chartReadouts
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    ∃ R : ℝ, 0 < R ∧ ∀ w : ℂ, R ≤ ‖w‖ →
      costaArticlePhysicalHoleSourceTrace hHM ε hε α u
        (fun z => (1 / 2 : ℂ) + costaHalfGraphDisplacement z) w =
          costaCatenoidalEndWeightedSourceChartReadout hHM
            costaLowerCatenoidalEndParameter ε hε α u (endInversion w) ∧
      costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaUpperGraphParameter w =
          costaCatenoidalEndWeightedSourceChartReadout hHM
            costaUpperCatenoidalEndParameter ε hε α u (endInversion w) := by
  obtain ⟨R, hR, hinterior⟩ :=
    exists_costaArticleCatenoidalEndParameters_mem_physicalInterior hHM ε hεscale
  refine ⟨R, hR, ?_⟩
  intro w hw
  obtain ⟨hinteriorLower, hinteriorUpper⟩ := hinterior w hw
  exact ⟨costaArticleLowerEndSourceTrace_eq_catenoidalChartReadout_of_interior
      hHM ε hε α u w hinteriorLower,
    costaArticleUpperEndSourceTrace_eq_catenoidalChartReadout_of_interior
      hHM ε hε α u w hinteriorUpper⟩

/-- The actual normal-flow graph heights on the two Costa catenoidal ends
are exactly the article's compactified corrected profiles. This identity is
on one common physical tail and retains the actual source charts, signed
logarithmic coefficients, and end-specific article normal speeds. -/
theorem exists_costaArticleCatenoidalEndFlowHeights_eq_correctedProfiles
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    ∃ R : ℝ, 0 < R ∧ ∀ w : ℂ, R ≤ ‖w‖ →
      costaLowerEndHeight (costaEndPlaneCoordinate.symm w) +
          costaArticlePhysicalHoleSourceTrace hHM ε hε α u
            (fun z => (1 / 2 : ℂ) + costaHalfGraphDisplacement z) w /
            costaArticleLowerEndTheta w =
      endInversionCoordinateHeight (-costaCatenoidLogCoefficient) 0
          costaHalfInvertedGraphCorrection (endInversion w) +
        costaCatenoidalEndWeightedSourceChartReadout hHM
          costaLowerCatenoidalEndParameter ε hε α u (endInversion w) *
          costaCatenoidalEndSlopeFactor (-costaCatenoidLogCoefficient)
            costaHalfInvertedGraphCorrection (endInversion w) ∧
      costaUpperEndHeight (costaEndPlaneCoordinate.symm w) +
          costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaUpperGraphParameter w /
            costaArticleUpperEndTheta w =
        endInversionCoordinateHeight costaCatenoidLogCoefficient 0
            costaUpperInvertedGraphCorrection (endInversion w) +
          costaCatenoidalEndWeightedSourceChartReadout hHM
            costaUpperCatenoidalEndParameter ε hε α u (endInversion w) *
            costaCatenoidalEndSlopeFactor costaCatenoidLogCoefficient
              costaUpperInvertedGraphCorrection (endInversion w) := by
  have hbaseLower : ∀ᶠ w in cobounded ℂ,
      costaLowerEndHeight (costaEndPlaneCoordinate.symm w) =
        endInversionCoordinateHeight (-costaCatenoidLogCoefficient) 0
          costaHalfInvertedGraphCorrection (endInversion w) := by
    have h := tendsto_costaEndInversion_cobounded_nhdsWithin.eventually
      costaLowerEndHeight_eventually_eq_inversionCoordinateHeight
    filter_upwards [h, eventually_cobounded_le_norm (E := ℂ) 1] with w hw hlarge
    have hw0 : w ≠ 0 := by
      intro hzero
      norm_num [hzero] at hlarge
    rw [endInversion_involutive hw0] at hw
    exact hw
  have hbaseUpper : ∀ᶠ w in cobounded ℂ,
      costaUpperEndHeight (costaEndPlaneCoordinate.symm w) =
        endInversionCoordinateHeight costaCatenoidLogCoefficient 0
          costaUpperInvertedGraphCorrection (endInversion w) := by
    have h := tendsto_costaEndInversion_cobounded_nhdsWithin.eventually
      costaUpperEndHeight_eventually_eq_inversionCoordinateHeight
    filter_upwards [h, eventually_cobounded_le_norm (E := ℂ) 1] with w hw hlarge
    have hw0 : w ≠ 0 := by
      intro hzero
      norm_num [hzero] at hlarge
    rw [endInversion_involutive hw0] at hw
    exact hw
  have hthetaLower := costaArticleLowerEndTheta_eq_inv_catenoidalSlopeFactor
  have hthetaUpper := costaArticleUpperEndTheta_eq_inv_catenoidalSlopeFactor
  obtain ⟨Rsource, hRsource, hsource⟩ :=
    exists_costaArticleCatenoidalEndSourceTraces_eq_chartReadouts
      hHM ε hε hεscale α u
  have hsourceEvent : ∀ᶠ w in cobounded ℂ,
      costaArticlePhysicalHoleSourceTrace hHM ε hε α u
          (fun z => (1 / 2 : ℂ) + costaHalfGraphDisplacement z) w =
        costaCatenoidalEndWeightedSourceChartReadout hHM
          costaLowerCatenoidalEndParameter ε hε α u (endInversion w) ∧
      costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaUpperGraphParameter w =
        costaCatenoidalEndWeightedSourceChartReadout hHM
          costaUpperCatenoidalEndParameter ε hε α u (endInversion w) := by
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) Rsource] with w hw
    exact hsource w hw
  have hall := hbaseLower.and (hbaseUpper.and
    (hthetaLower.and (hthetaUpper.and hsourceEvent)))
  obtain ⟨r, _, hr⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).mem_iff.mp hall
  let R := max r 1
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨R, hR, ?_⟩
  intro w hw
  have hwr : r ≤ ‖w‖ := (le_max_left _ _).trans hw
  have hbaseL := (hr hwr).1
  have hbaseU := (hr hwr).2.1
  have hthetaL := (hr hwr).2.2.1
  have hthetaU := (hr hwr).2.2.2.1
  have hsource := (hr hwr).2.2.2.2
  have htraceL := hsource.1
  have htraceU := hsource.2
  constructor
  · calc
      costaLowerEndHeight (costaEndPlaneCoordinate.symm w) +
          costaArticlePhysicalHoleSourceTrace hHM ε hε α u
            (fun z => (1 / 2 : ℂ) + costaHalfGraphDisplacement z) w /
            costaArticleLowerEndTheta w =
        endInversionCoordinateHeight (-costaCatenoidLogCoefficient) 0
          costaHalfInvertedGraphCorrection (endInversion w) +
          costaCatenoidalEndWeightedSourceChartReadout hHM
            costaLowerCatenoidalEndParameter ε hε α u (endInversion w) *
            costaCatenoidalEndSlopeFactor (-costaCatenoidLogCoefficient)
              costaHalfInvertedGraphCorrection (endInversion w) := by
                rw [hbaseL, htraceL, hthetaL]
                simp [div_eq_mul_inv]
      _ = endInversionCoordinateHeight (-costaCatenoidLogCoefficient) 0
            costaHalfInvertedGraphCorrection (endInversion w) +
          costaCatenoidalEndWeightedSourceChartReadout hHM
            costaLowerCatenoidalEndParameter ε hε α u (endInversion w) *
          costaCatenoidalEndSlopeFactor (-costaCatenoidLogCoefficient)
            costaHalfInvertedGraphCorrection (endInversion w) := rfl
  · calc
      costaUpperEndHeight (costaEndPlaneCoordinate.symm w) +
          costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaUpperGraphParameter w /
            costaArticleUpperEndTheta w =
        endInversionCoordinateHeight costaCatenoidLogCoefficient 0
          costaUpperInvertedGraphCorrection (endInversion w) +
          costaCatenoidalEndWeightedSourceChartReadout hHM
            costaUpperCatenoidalEndParameter ε hε α u (endInversion w) *
            costaCatenoidalEndSlopeFactor costaCatenoidLogCoefficient
              costaUpperInvertedGraphCorrection (endInversion w) := by
                rw [hbaseU, htraceU, hthetaU]
                simp [div_eq_mul_inv]
      _ = endInversionCoordinateHeight costaCatenoidLogCoefficient 0
            costaUpperInvertedGraphCorrection (endInversion w) +
          costaCatenoidalEndWeightedSourceChartReadout hHM
            costaUpperCatenoidalEndParameter ε hε α u (endInversion w) *
          costaCatenoidalEndSlopeFactor costaCatenoidLogCoefficient
            costaUpperInvertedGraphCorrection (endInversion w) := rfl

/-- The compactified corrected-source formula is exactly the original
logarithmic graph written with the source correction included in its smooth
remainder. This is the form consumed by the inverted-end operator estimates. -/
theorem endInversionGraphHeight_eq_costaCatenoidalEndCorrectedGraphHeight
    {w : ℂ} (hw : w ≠ 0) (a : ℝ) (base normalSource : ℂ → ℝ) :
    endInversionGraphHeight a 0
        (costaCatenoidalEndCorrectedGraphHeight base normalSource a) w =
      endInversionCoordinateHeight a 0 base (endInversion w) +
        normalSource (endInversion w) *
          costaCatenoidalEndSlopeFactor a base (endInversion w) := by
  rw [endInversionGraphHeight_eq_article,
    endInversionCoordinateHeight_eq_article,
    Real.log_norm_endInversion hw]
  simp [costaCatenoidalEndCorrectedGraphHeight]
  ring

/-- The actual lower and upper catenoidal flow heights are the logarithmic
graph heights whose smooth compactified remainders are the corrected profiles
used by the actual weighted-source nonlinear operator estimates. The same
physical tail and chart readouts as in the flow identity are retained. -/
theorem exists_costaArticleCatenoidalEndFlowGraphHeights_eq_correctedGraphHeights
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    ∃ R : ℝ, 0 < R ∧ ∀ w : ℂ, R ≤ ‖w‖ →
      costaLowerEndHeight (costaEndPlaneCoordinate.symm w) +
          costaArticlePhysicalHoleSourceTrace hHM ε hε α u
            (fun z => (1 / 2 : ℂ) + costaHalfGraphDisplacement z) w /
            costaArticleLowerEndTheta w =
        endInversionGraphHeight (-costaCatenoidLogCoefficient) 0
          (costaCatenoidalEndCorrectedGraphHeight
            costaHalfInvertedGraphCorrection
            (costaCatenoidalEndWeightedSourceChartReadout hHM
              costaLowerCatenoidalEndParameter ε hε α u)
            (-costaCatenoidLogCoefficient)) w ∧
      costaUpperEndHeight (costaEndPlaneCoordinate.symm w) +
          costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaUpperGraphParameter w /
            costaArticleUpperEndTheta w =
        endInversionGraphHeight costaCatenoidLogCoefficient 0
          (costaCatenoidalEndCorrectedGraphHeight
            costaUpperInvertedGraphCorrection
            (costaCatenoidalEndWeightedSourceChartReadout hHM
              costaUpperCatenoidalEndParameter ε hε α u)
            costaCatenoidLogCoefficient) w := by
  obtain ⟨R, hR, hflow⟩ :=
    exists_costaArticleCatenoidalEndFlowHeights_eq_correctedProfiles
      hHM ε hε hεscale α u
  refine ⟨R, hR, ?_⟩
  intro w hw
  have hw0 : w ≠ 0 := by
    intro hwzero
    subst w
    have hzero : R ≤ 0 := by simpa using hw
    linarith
  obtain ⟨hLower, hUpper⟩ := hflow w hw
  constructor
  · calc
      costaLowerEndHeight (costaEndPlaneCoordinate.symm w) +
          costaArticlePhysicalHoleSourceTrace hHM ε hε α u
            (fun z => (1 / 2 : ℂ) + costaHalfGraphDisplacement z) w /
            costaArticleLowerEndTheta w =
        endInversionCoordinateHeight (-costaCatenoidLogCoefficient) 0
          costaHalfInvertedGraphCorrection (endInversion w) +
          costaCatenoidalEndWeightedSourceChartReadout hHM
            costaLowerCatenoidalEndParameter ε hε α u (endInversion w) *
            costaCatenoidalEndSlopeFactor (-costaCatenoidLogCoefficient)
              costaHalfInvertedGraphCorrection (endInversion w) := hLower
      _ = endInversionGraphHeight (-costaCatenoidLogCoefficient) 0
          (costaCatenoidalEndCorrectedGraphHeight
            costaHalfInvertedGraphCorrection
            (costaCatenoidalEndWeightedSourceChartReadout hHM
              costaLowerCatenoidalEndParameter ε hε α u)
            (-costaCatenoidLogCoefficient)) w :=
        (endInversionGraphHeight_eq_costaCatenoidalEndCorrectedGraphHeight
          hw0 (-costaCatenoidLogCoefficient) costaHalfInvertedGraphCorrection
          (costaCatenoidalEndWeightedSourceChartReadout hHM
            costaLowerCatenoidalEndParameter ε hε α u)).symm
  · calc
      costaUpperEndHeight (costaEndPlaneCoordinate.symm w) +
          costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaUpperGraphParameter w /
            costaArticleUpperEndTheta w =
        endInversionCoordinateHeight costaCatenoidLogCoefficient 0
          costaUpperInvertedGraphCorrection (endInversion w) +
          costaCatenoidalEndWeightedSourceChartReadout hHM
            costaUpperCatenoidalEndParameter ε hε α u (endInversion w) *
            costaCatenoidalEndSlopeFactor costaCatenoidLogCoefficient
              costaUpperInvertedGraphCorrection (endInversion w) := hUpper
      _ = endInversionGraphHeight costaCatenoidLogCoefficient 0
          (costaCatenoidalEndCorrectedGraphHeight
            costaUpperInvertedGraphCorrection
            (costaCatenoidalEndWeightedSourceChartReadout hHM
              costaUpperCatenoidalEndParameter ε hε α u)
            costaCatenoidLogCoefficient) w :=
        (endInversionGraphHeight_eq_costaCatenoidalEndCorrectedGraphHeight
          hw0 costaCatenoidLogCoefficient costaUpperInvertedGraphCorrection
        (costaCatenoidalEndWeightedSourceChartReadout hHM
            costaUpperCatenoidalEndParameter ε hε α u)).symm


end SteklovLean.Costa
