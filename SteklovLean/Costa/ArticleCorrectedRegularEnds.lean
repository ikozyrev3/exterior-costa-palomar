module

public import SteklovLean.Costa.ArticleSolvedEndSmoothness
public import SteklovLean.Costa.EndGraphRescaleExpansion
public import SteklovLean.Costa.MeridianCorrectedInteriorSmooth
public import SteklovLean.Costa.PlanarEndWeightedSourceFlowRegularity

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Set Bornology Topology Metric Manifold RealInnerProductSpace
open scoped Topology ContDiff NNReal ComplexConjugate Manifold RealInnerProductSpace
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 500000

theorem costaArticleSolvedEndProfiles_eventually_smooth_corrected (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : (α:ℝ) < 1) :
    ∃ s > 0, ∀ ε (hε : 0 < ε), ε < costaArticleScaleRadius H →
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε α), ‖u‖ < s →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      (∀ᶠ w in cobounded ℂ, ContDiffAt ℝ ∞
        (fun z => costaPlanarGraphHeight z -
          costaArticlePhysicalHoleSourceTrace H ε hε α u costaPlanarGraphParameter z /
            costaArticlePlanarEndTheta z) w) ∧
      (∀ᶠ w in cobounded ℂ, ContDiffAt ℝ ∞
        (fun z => costaHalfGraphHeight z +
          costaArticlePhysicalHoleSourceTrace H ε hε α u
            (fun y => (1/2:ℂ) + costaHalfGraphDisplacement y) z /
            costaArticleLowerEndTheta z) w) ∧
      (∀ᶠ w in cobounded ℂ, ContDiffAt ℝ ∞
        (fun z => costaUpperGraphHeight z +
          costaArticlePhysicalHoleSourceTrace H ε hε α u costaUpperGraphParameter z /
            costaArticleUpperEndTheta z) w) := by
  obtain ⟨s,hs,hsolution⟩ := costaMeridian_height_smooth_interior_corrected D ha H O α hα hα1
  refine ⟨s,hs,?_⟩
  intro ε hε hεscale u hu he
  obtain ⟨hP,hL,hU⟩ := costaArticleSolvedEndSourceTraces_eventually_smooth H ε hε hεscale α u
    (hsolution ε hε u hu he)
  obtain ⟨hp,hl,hu'⟩ := costaArticleEndGraphParameters_eventually_smooth
  have hTP : ∀ᶠ w in cobounded ℂ, ContDiffAt ℝ ∞ costaArticlePlanarEndTheta w :=
    costaArticleEndNormalPairing_eventually_smooth _ (-costaVerticalUnitDirection)
      costaPlanarGraphParameter_eventually_regular hp
  have hTL : ∀ᶠ w in cobounded ℂ, ContDiffAt ℝ ∞ costaArticleLowerEndTheta w :=
    costaArticleEndNormalPairing_eventually_smooth _ costaVerticalUnitDirection
      costaHalfGraphDisplacement_eventually_regular hl
  have hTU : ∀ᶠ w in cobounded ℂ, ContDiffAt ℝ ∞ costaArticleUpperEndTheta w :=
    costaArticleEndNormalPairing_eventually_smooth _ costaVerticalUnitDirection
      costaUpperGraphParameter_eventually_regular hu'
  obtain ⟨R,hR,hθ⟩ := exists_costaArticleEndGraph_theta_gt_three_quarters
  have hpos : ∀ᶠ w in cobounded ℂ, 3/4 < costaArticlePlanarEndTheta w ∧
      3/4 < costaArticleLowerEndTheta w ∧ 3/4 < costaArticleUpperEndTheta w := by
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) R] with w hw
    rcases hθ w hw with ⟨_,_,hP,_,_,hL,_,_,hU⟩
    exact ⟨hP,hL,hU⟩
  constructor
  · filter_upwards [costaPlanarGraphHeight_eventually_smooth,hP,hTP,hpos] with w hb hs ht hp
    exact hb.sub (hs.div ht (by linarith [hp.1]))
  constructor
  · filter_upwards [costaHalfGraphHeight_eventually_smooth,hL,hTL,hpos] with w hb hs ht hp
    exact hb.add (hs.div ht (by linarith [hp.2.1]))
  · filter_upwards [costaUpperGraphHeight_eventually_smooth,hU,hTU,hpos] with w hb hs ht hp
    exact hb.add (hs.div ht (by linarith [hp.2.2]))

/-- A smooth complex tail remains smooth after the fixed isometric end-plane
coordinate change. -/

theorem costaArticleSolvedProfiles_mazetMendes_regular_corrected (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : (α:ℝ) < 1) :
    ∃ s ε₀ : ℝ, 0 < s ∧ 0 < ε₀ ∧ ∀ ε (hε : 0 < ε), ε < ε₀ →
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε α), ‖u‖ < s →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      (∃ ζ, IsMazetMendesRegularEndGraph (costaSolvedPlanarEndProfile H ε hε α u) 0 ζ) ∧
      (∃ ζ, IsMazetMendesRegularEndGraph (costaSolvedLowerEndProfile H ε hε α u) (-costaCatenoidLogCoefficient) ζ) ∧
      (∃ ζ, IsMazetMendesRegularEndGraph (costaSolvedUpperEndProfile H ε hε α u) costaCatenoidLogCoefficient ζ) := by
  obtain ⟨s,hs,hsmooth⟩ := costaArticleSolvedEndProfiles_eventually_smooth_corrected D ha H O α hα hα1
  obtain ⟨_,ep,_,hep,hp⟩ := costaPlanarEndWeightedSource_flowProfile_hasPlanarDipoleExpansion H
  obtain ⟨_,el,_,hel,hl⟩ := costaLowerCatenoidalEndWeightedSource_flowProfile_hasPlanarDipoleExpansion H
  obtain ⟨_,eu,_,heu,hu⟩ := costaUpperCatenoidalEndWeightedSource_flowProfile_hasPlanarDipoleExpansion H
  obtain ⟨_,gp,_,hgp,hpg⟩ := costaPlanarEndWeightedSource_flowProfile_hasBoundedGraphGradient H
  obtain ⟨_,gl,_,hgl,hlg⟩ := costaLowerCatenoidalEndWeightedSource_flowProfile_hasBoundedGraphGradient H
  obtain ⟨_,gu,_,hgu,hug⟩ := costaUpperCatenoidalEndWeightedSource_flowProfile_hasBoundedGraphGradient H
  let ε₀ := min (costaArticleScaleRadius H) (min ep (min el (min eu (min gp (min gl gu)))))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min (costaArticleScaleRadius_pos H)
      (lt_min hep (lt_min hel (lt_min heu (lt_min hgp (lt_min hgl hgu)))))
  refine ⟨s,ε₀,hs,hε₀,?_⟩
  intro ε hε hsmall u hsmallU he
  have hscl : ε < costaArticleScaleRadius H := hsmall.trans_le (min_le_left _ _)
  have hpe : ε < ep := hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hle : ε < el := hsmall.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hue : ε < eu := hsmall.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hpge : ε < gp := hsmall.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hlge : ε < gl := hsmall.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have huge : ε < gu := hsmall.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
  obtain ⟨hPs,hLs,hUs⟩ := hsmooth ε hε hscl u hsmallU he
  have hPtail : ∃ R : ℝ, 0 < R ∧ ContDiffOn ℝ ∞ (costaSolvedPlanarEndProfile H ε hε α u) {x : CostaEndPlane | R < ‖x‖} := by
    exact costaEndPlane_smooth_tail_of_complex _ hPs
  have hLtail : ∃ R : ℝ, 0 < R ∧ ContDiffOn ℝ ∞ (costaSolvedLowerEndProfile H ε hε α u) {x : CostaEndPlane | R < ‖x‖} := by
    exact costaEndPlane_smooth_tail_of_complex _ hLs
  have hUtail : ∃ R : ℝ, 0 < R ∧ ContDiffOn ℝ ∞ (costaSolvedUpperEndProfile H ε hε α u) {x : CostaEndPlane | R < ‖x‖} := by
    exact costaEndPlane_smooth_tail_of_complex _ hUs
  have hPd := hp ε hε hpe α u
  have hLd := hl ε hε hle α u
  have hUd := hu ε hε hue α u
  have hPg := hpg ε hε hpge α u
  have hLg := hlg ε hε hlge α u
  have hUg := hug ε hε huge α u
  let ζP := costaPlanarEndCorrectedGraphHeight
    (fun q => openLiftReading (costaPhysicalHoleInteriorLift ε) (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H ε) u.val.1)
      (costaPlanarInversionChart.symm q)) 0
  let ζL := costaCatenoidalEndCorrectedGraphHeight costaHalfInvertedGraphCorrection
    (costaCatenoidalEndWeightedSourceChartReadout H costaLowerCatenoidalEndParameter ε hε α u)
    (-costaCatenoidLogCoefficient) 0
  let ζU := costaCatenoidalEndCorrectedGraphHeight costaUpperInvertedGraphCorrection
    (costaCatenoidalEndWeightedSourceChartReadout H costaUpperCatenoidalEndParameter ε hε α u)
    costaCatenoidLogCoefficient 0
  refine ⟨⟨ζP,⟨?_,?_,?_⟩⟩,⟨ζL,⟨?_,?_,?_⟩⟩,⟨ζU,⟨?_,?_,?_⟩⟩⟩
  · apply costaRegularEndGraph_of_smooth_tail_and_expansion _ _ _ hPtail
    exact hPd.hasRegularEndExpansion
  · exact hPg
  · exact hPd
  · apply costaRegularEndGraph_of_smooth_tail_and_expansion _ _ _ hLtail
    exact hLd.hasRegularEndExpansion
  · exact hLg
  · exact hLd
  · apply costaRegularEndGraph_of_smooth_tail_and_expansion _ _ _ hUtail
    exact hUd.hasRegularEndExpansion
  · exact hUg
  · exact hUd


theorem costaArticleSolvedProfiles_unscaled_regular_corrected (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : (α:ℝ) < 1) :
    ∃ s ε₀ : ℝ, 0 < s ∧ 0 < ε₀ ∧ ∀ ε (hε : 0 < ε), ε < ε₀ →
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε α), ‖u‖ < s →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      (∃ ζ, IsMazetMendesRegularEndGraph
        (costaUnscaledEndProfile ε (costaSolvedPlanarEndProfile H ε hε α u)) 0 ζ) ∧
      (∃ ζ, IsMazetMendesRegularEndGraph
        (costaUnscaledEndProfile ε (costaSolvedLowerEndProfile H ε hε α u))
          (-costaCatenoidLogCoefficient / ε) ζ) ∧
      (∃ ζ, IsMazetMendesRegularEndGraph
        (costaUnscaledEndProfile ε (costaSolvedUpperEndProfile H ε hε α u))
          (costaCatenoidLogCoefficient / ε) ζ) ∧
      -costaCatenoidLogCoefficient / ε < 0 ∧ 0 < costaCatenoidLogCoefficient / ε := by
  obtain ⟨s,ε₀,hs,hε₀,hsol⟩ := costaArticleSolvedProfiles_mazetMendes_regular_corrected D ha H O α hα hα1
  refine ⟨s,ε₀,hs,hε₀,?_⟩
  intro ε hε hsmall u hu he
  obtain ⟨⟨ζp,hp⟩,⟨ζl,hl⟩,⟨ζu,hu'⟩⟩ := hsol ε hε hsmall u hu he
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine ⟨ζp / ε,?_⟩
    simpa using hp.unscale hε
  · exact ⟨((-costaCatenoidLogCoefficient) * Real.log ε + ζl) / ε, hl.unscale hε⟩
  · exact ⟨(costaCatenoidLogCoefficient * Real.log ε + ζu) / ε, hu'.unscale hε⟩
  · exact div_neg_of_neg_of_pos (neg_neg_of_pos costaCatenoidLogCoefficient_pos) hε
  · exact div_pos costaCatenoidLogCoefficient_pos hε


end SteklovLean.Costa
