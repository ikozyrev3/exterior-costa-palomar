module

public import SteklovLean.Costa.ArticleSolvedEndSmoothness
public import SteklovLean.Costa.CatenoidalEndActualGraphNormal
public import SteklovLean.Costa.EndCompactifiedGradientDecay
public import SteklovLean.Costa.EndGraphRescaleExpansion
public import SteklovLean.Costa.PlanarEndActualGraphNormal

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Transfer the compactified gradient decay to the actual source-shifted
Costa end profiles. The graph identities are adapted from
`PlanarEndWeightedSourceFlowRegularity` and `CatenoidalEndWeightedSourceGradient`. -/
noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped ContDiff Topology NNReal
set_option maxHeartbeats 2500000

/-- The horizontal derivative of a graph tends to zero along its end. -/
def CostaGradientVanishes (f : CostaEndPlane → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ S : ℝ, ∀ x : CostaEndPlane, S ≤ ‖x‖ → ‖fderiv ℝ f x‖ < δ

theorem costaGradientVanishes_of_eq_on_tail
    (f g : CostaEndPlane → ℝ) (R : ℝ)
    (heq : ∀ x : CostaEndPlane, R ≤ ‖x‖ → f x = g x)
    (hg : CostaGradientVanishes g) : CostaGradientVanishes f := by
  intro δ hδ
  obtain ⟨S,hS⟩ := hg δ hδ
  refine ⟨max (R+1) S,?_⟩
  intro x hx
  have hxR : R < ‖x‖ := by have := le_max_left (R+1) S; linarith
  have hxS : S ≤ ‖x‖ := (le_max_right _ _).trans hx
  have hlocal' : ∀ᶠ z : CostaEndPlane in 𝓝 x, ‖z‖ ∈ Set.Ioi R :=
    continuous_norm.continuousAt.eventually (isOpen_Ioi.mem_nhds hxR)
  have hlocal : f =ᶠ[𝓝 x] g := by
    filter_upwards [hlocal'] with z hz
    exact heq z hz.le
  rw [hlocal.fderiv_eq]
  exact hS x hxS

private lemma costaPlanarFlow_closedBall_zero_mem_nhds {ρ : ℝ}
    (hρ : 0 < ρ) : Metric.closedBall (0 : ℂ) ρ ∈ 𝓝 (0 : ℂ) := by
  exact Filter.mem_of_superset (Metric.ball_mem_nhds _ hρ)
    Metric.ball_subset_closedBall

private theorem costaHorizontalInversion_eq_negHalf_endInversion {w : ℂ}
    (hw : w ≠ 0) :
    costaHorizontalInversion w = (-1 / 2 : ℂ) * endInversion w := by
  rw [costaHorizontalInversion, endInversion, Complex.real_smul]
  rw [Complex.ofReal_inv]
  have hnorm : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * starRingEnd ℂ w := by
    calc
      ((‖w‖ ^ 2 : ℝ) : ℂ) = (Complex.normSq w : ℂ) := by
        rw [Complex.normSq_eq_norm_sq]
      _ = starRingEnd ℂ w * w := Complex.normSq_eq_conj_mul_self
      _ = w * starRingEnd ℂ w := mul_comm _ _
  rw [hnorm]
  field_simp [hw]

private theorem costaEndPlaneCoordinate_articlePlanarInversion (x : CostaEndPlane) :
    costaEndPlaneCoordinate (CostaChallenge.articlePlanarInversion x) =
      endInversion (costaEndPlaneCoordinate x) := by
  simp [CostaChallenge.articlePlanarInversion, endInversion]

private theorem costaHorizontalInversion_coord_eq_scaledArticleInversion
    (x : CostaEndPlane) (hx : x ≠ 0) :
    costaHorizontalInversion (costaEndPlaneCoordinate x) =
      costaEndPlaneCoordinate
        ((-1 / 2 : ℝ) • CostaChallenge.articlePlanarInversion x) := by
  have hw : costaEndPlaneCoordinate x ≠ 0 := by
    intro h
    apply hx
    exact costaEndPlaneCoordinate.injective (by simpa using h)
  calc
    costaHorizontalInversion (costaEndPlaneCoordinate x) =
        (-1 / 2 : ℂ) * endInversion (costaEndPlaneCoordinate x) :=
      costaHorizontalInversion_eq_negHalf_endInversion
        (w := costaEndPlaneCoordinate x) hw
    _ = (-1 / 2 : ℂ) * costaEndPlaneCoordinate
        (CostaChallenge.articlePlanarInversion x) := by
      rw [← costaEndPlaneCoordinate_articlePlanarInversion]
    _ = costaEndPlaneCoordinate
        ((-1 / 2 : ℝ) • CostaChallenge.articlePlanarInversion x) := by
      simp only [costaEndPlaneCoordinate.map_smul, Complex.real_smul]
      norm_num

private theorem costaPlanarFlowGraph_eq_scaledProfile_on_tail
    (normalSource sourceTrace theta : ℂ → ℝ) (R : ℝ) (hR : 0 < R)
    (hflow : ∀ w : ℂ, R ≤ ‖w‖ →
      costaPlanarGraphHeight w - sourceTrace w / theta w =
        costaPlanarEndCorrectedGraphHeight normalSource
          (costaHorizontalInversion w)) :
    ∀ x : CostaEndPlane, R ≤ ‖x‖ →
      costaPlanarGraphHeight (costaEndPlaneCoordinate x) -
          sourceTrace (costaEndPlaneCoordinate x) /
            theta (costaEndPlaneCoordinate x) =
        costaScaledCompactifiedLogGraphHeight
          (fun y : CostaEndPlane =>
            costaPlanarEndCorrectedGraphHeight normalSource
              (costaEndPlaneCoordinate y)) 0 0 (-1 / 2) x := by
  intro x hx
  have hxne : x ≠ 0 := by
    intro h
    subst x
    have : R ≤ 0 := by simpa using hx
    linarith
  have hflowx := hflow (costaEndPlaneCoordinate x) (by
    simpa only [costaEndPlaneCoordinate.norm_map] using hx)
  calc
    costaPlanarGraphHeight (costaEndPlaneCoordinate x) -
        sourceTrace (costaEndPlaneCoordinate x) /
          theta (costaEndPlaneCoordinate x) =
      costaPlanarEndCorrectedGraphHeight normalSource
        (costaHorizontalInversion (costaEndPlaneCoordinate x)) := hflowx
    _ = costaPlanarEndCorrectedGraphHeight normalSource
        (costaEndPlaneCoordinate
          ((-1 / 2 : ℝ) • CostaChallenge.articlePlanarInversion x)) :=
      congrArg (costaPlanarEndCorrectedGraphHeight normalSource)
        (costaHorizontalInversion_coord_eq_scaledArticleInversion x hxne)
    _ = costaScaledCompactifiedLogGraphHeight
        (fun y : CostaEndPlane =>
          costaPlanarEndCorrectedGraphHeight normalSource
            (costaEndPlaneCoordinate y)) 0 0 (-1 / 2) x := by
      simp [costaScaledCompactifiedLogGraphHeight]

private theorem costaScaledCompactifiedLogGraphHeight_eq_endInversionGraphHeight
    (h : ℂ → ℝ) (a : ℝ) (x : CostaEndPlane) :
    costaScaledCompactifiedLogGraphHeight
        (fun y : CostaEndPlane => h (costaEndPlaneCoordinate y)) a 0 1 x =
      endInversionGraphHeight a 0 h (costaEndPlaneCoordinate x) := by
  rw [endInversionGraphHeight_eq_article]
  simp only [costaScaledCompactifiedLogGraphHeight, one_smul, add_zero]
  rw [← costaEndPlaneCoordinate.norm_map x,
    costaEndPlaneCoordinate_articlePlanarInversion x]

private theorem costaCatenoidalEndFlowGraph_eq_profile_on_tail
    (f : CostaEndPlane → ℝ) (corrected : ℂ → ℝ) (a R : ℝ)
    (hflow : ∀ w : ℂ, R ≤ ‖w‖ →
      f (costaEndPlaneCoordinate.symm w) = endInversionGraphHeight a 0 corrected w) :
    ∀ x : CostaEndPlane, R ≤ ‖x‖ →
      f x = costaScaledCompactifiedLogGraphHeight
        (fun y : CostaEndPlane => corrected (costaEndPlaneCoordinate y)) a 0 1 x := by
  intro x hx
  have hflowx := hflow (costaEndPlaneCoordinate x) (by
    simpa only [costaEndPlaneCoordinate.norm_map] using hx)
  calc
    f x = f (costaEndPlaneCoordinate.symm (costaEndPlaneCoordinate x)) := by simp
    _ = endInversionGraphHeight a 0 corrected (costaEndPlaneCoordinate x) := hflowx
    _ = costaScaledCompactifiedLogGraphHeight
        (fun y : CostaEndPlane => corrected (costaEndPlaneCoordinate y)) a 0 1 x :=
      costaScaledCompactifiedLogGraphHeight_eq_endInversionGraphHeight
        corrected a x |>.symm

private lemma costaCatenoidalGradient_closedBall_zero_mem_nhds {ρ : ℝ}
    (hρ : 0 < ρ) : Metric.closedBall (0 : ℂ) ρ ∈ 𝓝 (0 : ℂ) := by
  exact Filter.mem_of_superset (Metric.ball_mem_nhds _ hρ) Metric.ball_subset_closedBall

theorem costaCatenoidalEndFlowGraph_gradientTendsZero
    (f : CostaEndPlane → ℝ) (corrected : ℂ → ℝ) (a R : ℝ) (_hR : 0 < R)
    (hflow : ∀ w : ℂ, R ≤ ‖w‖ →
      f (costaEndPlaneCoordinate.symm w) = endInversionGraphHeight a 0 corrected w)
    (hprofile : CostaGradientVanishes
      (costaScaledCompactifiedLogGraphHeight
        (fun y : CostaEndPlane => corrected (costaEndPlaneCoordinate y)) a 0 1)) :
    CostaGradientVanishes f := by
  exact costaGradientVanishes_of_eq_on_tail f _ R
    (costaCatenoidalEndFlowGraph_eq_profile_on_tail f corrected a R hflow) hprofile

theorem costaLowerCatenoidalEndWeightedSource_profile_gradientTendsZero
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ (ρ ε₀ : ℝ), 0 < ρ ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ →
        ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          CostaGradientVanishes
            (costaScaledCompactifiedLogGraphHeight
              (fun y ↦ costaCatenoidalEndCorrectedGraphHeight
                costaHalfInvertedGraphCorrection
                (fun z ↦ openLiftReading (costaPhysicalHoleInteriorLift ε)
                  (costaPhysicalHoleInteriorReading ε)
                  (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
                    u.val.1) (costaLowerCatenoidalEndParameter z))
                (-costaCatenoidLogCoefficient) (costaEndPlaneCoordinate y))
              (-costaCatenoidLogCoefficient) 0 1) := by
  obtain ⟨ρ, ε₀, hρ, hε₀, hdata⟩ :=
    costaLowerCatenoidalEndWeightedSource_corrected_height_contDiffOn_chart hHM
  refine ⟨ρ, ε₀, hρ, hε₀, ?_⟩
  intro ε hε hεsmall α u
  obtain ⟨_q, _hq, _hinterior, hheight⟩ := hdata ε hε hεsmall α u
  let corrected : ℂ → ℝ := costaCatenoidalEndCorrectedGraphHeight
    costaHalfInvertedGraphCorrection
    (fun z ↦ openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
        u.val.1) (costaLowerCatenoidalEndParameter z))
    (-costaCatenoidLogCoefficient)
  let h : CostaEndPlane → ℝ := fun y ↦ corrected (costaEndPlaneCoordinate y)
  have hAt : ContDiffAt ℝ 2 corrected 0 :=
    hheight.contDiffAt (costaCatenoidalGradient_closedBall_zero_mem_nhds hρ)
  have hCoord : ContDiffAt ℝ ∞ costaEndPlaneCoordinate 0 :=
    costaEndPlaneCoordinate.toContinuousLinearEquiv.contDiff.contDiffAt
  have hAtCoord : ContDiffAt ℝ 2 corrected (costaEndPlaneCoordinate 0) := by
    simpa using hAt
  have hAtPlane : ContDiffAt ℝ 2 h 0 := by
    exact ContDiffAt.comp (f := costaEndPlaneCoordinate) (g := corrected)
      0 hAtCoord (hCoord.of_le (by norm_num))
  have hresult := costaScaledCompactifiedLogGraphHeight_gradient_tends_zero
    h (-costaCatenoidLogCoefficient) 0 1 hAtPlane
  simpa [h, corrected, CostaGradientVanishes] using hresult

/-- The actual upper catenoidal corrected weighted-source profile satisfies
a horizontal gradient tending to zero at its end. -/
theorem costaUpperCatenoidalEndWeightedSource_profile_gradientTendsZero
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ (ρ ε₀ : ℝ), 0 < ρ ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ →
        ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          CostaGradientVanishes
            (costaScaledCompactifiedLogGraphHeight
              (fun y ↦ costaCatenoidalEndCorrectedGraphHeight
                costaUpperInvertedGraphCorrection
                (fun z ↦ openLiftReading (costaPhysicalHoleInteriorLift ε)
                  (costaPhysicalHoleInteriorReading ε)
                  (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
                    u.val.1) (costaUpperCatenoidalEndParameter z))
                costaCatenoidLogCoefficient (costaEndPlaneCoordinate y))
              costaCatenoidLogCoefficient 0 1) := by
  obtain ⟨ρ, ε₀, hρ, hε₀, hdata⟩ :=
    costaUpperCatenoidalEndWeightedSource_corrected_height_contDiffOn_chart hHM
  refine ⟨ρ, ε₀, hρ, hε₀, ?_⟩
  intro ε hε hεsmall α u
  obtain ⟨_q, _hq, _hinterior, hheight⟩ := hdata ε hε hεsmall α u
  let corrected : ℂ → ℝ := costaCatenoidalEndCorrectedGraphHeight
    costaUpperInvertedGraphCorrection
    (fun z ↦ openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
        u.val.1) (costaUpperCatenoidalEndParameter z))
    costaCatenoidLogCoefficient
  let h : CostaEndPlane → ℝ := fun y ↦ corrected (costaEndPlaneCoordinate y)
  have hAt : ContDiffAt ℝ 2 corrected 0 :=
    hheight.contDiffAt (costaCatenoidalGradient_closedBall_zero_mem_nhds hρ)
  have hCoord : ContDiffAt ℝ ∞ costaEndPlaneCoordinate 0 :=
    costaEndPlaneCoordinate.toContinuousLinearEquiv.contDiff.contDiffAt
  have hAtCoord : ContDiffAt ℝ 2 corrected (costaEndPlaneCoordinate 0) := by
    simpa using hAt
  have hAtPlane : ContDiffAt ℝ 2 h 0 := by
    exact ContDiffAt.comp (f := costaEndPlaneCoordinate) (g := corrected)
      0 hAtCoord (hCoord.of_le (by norm_num))
  have hresult := costaScaledCompactifiedLogGraphHeight_gradient_tends_zero
    h costaCatenoidLogCoefficient 0 1 hAtPlane
  simpa [h, corrected, CostaGradientVanishes] using hresult

/-- The actual lower catenoidal weighted-source flow graph has horizontal gradient tending to zero, by transfer from its exact
corrected profile identity. -/
theorem costaLowerCatenoidalEndWeightedSource_flowProfile_gradientTendsZero
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ (ρ ε₀ : ℝ), 0 < ρ ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ →
        ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          CostaGradientVanishes (fun x : CostaEndPlane =>
            costaLowerEndHeight x +
              costaArticlePhysicalHoleSourceTrace hHM ε hε α u
                (fun z => (1 / 2 : ℂ) + costaHalfGraphDisplacement z)
                (costaEndPlaneCoordinate x) /
              costaArticleLowerEndTheta (costaEndPlaneCoordinate x)) := by
  obtain ⟨ρ, εp, hρ, hεp, hprofile⟩ :=
    costaLowerCatenoidalEndWeightedSource_profile_gradientTendsZero hHM
  let ε₀ := min εp (costaArticleScaleRadius hHM)
  have hε₀ : 0 < ε₀ := lt_min hεp (costaArticleScaleRadius_pos hHM)
  refine ⟨ρ, ε₀, hρ, hε₀, ?_⟩
  intro ε hε hεsmall α u
  have hεprofile : ε < εp := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεscale : ε < costaArticleScaleRadius hHM :=
    lt_of_lt_of_le hεsmall (min_le_right _ _)
  have hprofile' := hprofile ε hε hεprofile α u
  obtain ⟨R, hR, hflow⟩ :=
    exists_costaArticleCatenoidalEndFlowGraphHeights_eq_correctedGraphHeights
      hHM ε hε hεscale α u
  let corrected : ℂ → ℝ := costaCatenoidalEndCorrectedGraphHeight
    costaHalfInvertedGraphCorrection
    (fun z => openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
        u.val.1) (costaLowerCatenoidalEndParameter z))
    (-costaCatenoidLogCoefficient)
  have hreadout :
      (fun z => openLiftReading (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε)
        (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
          u.val.1) (costaLowerCatenoidalEndParameter z)) =
        costaCatenoidalEndWeightedSourceChartReadout hHM
          costaLowerCatenoidalEndParameter ε hε α u := by
    funext z
    rfl
  have hprofile'' : CostaGradientVanishes
      (costaScaledCompactifiedLogGraphHeight
        (fun y : CostaEndPlane => corrected (costaEndPlaneCoordinate y))
        (-costaCatenoidLogCoefficient) 0 1) := by
    simpa [corrected] using hprofile'
  let flowHeight : CostaEndPlane → ℝ := fun x =>
    costaLowerEndHeight x +
      costaArticlePhysicalHoleSourceTrace hHM ε hε α u
        (fun z => (1 / 2 : ℂ) + costaHalfGraphDisplacement z)
        (costaEndPlaneCoordinate x) /
      costaArticleLowerEndTheta (costaEndPlaneCoordinate x)
  have hflow' : ∀ w : ℂ, R ≤ ‖w‖ →
      flowHeight (costaEndPlaneCoordinate.symm w) =
        endInversionGraphHeight (-costaCatenoidLogCoefficient) 0 corrected w := by
    intro w hw
    have hflowEq := (hflow w hw).1
    rw [← hreadout] at hflowEq
    simpa [flowHeight, corrected] using hflowEq
  have hresult := costaCatenoidalEndFlowGraph_gradientTendsZero
    flowHeight corrected (-costaCatenoidLogCoefficient) R hR hflow' hprofile''
  simpa [flowHeight] using hresult

/-- The actual upper catenoidal weighted-source flow graph has horizontal gradient tending to zero, by transfer from its exact
corrected profile identity. -/
theorem costaUpperCatenoidalEndWeightedSource_flowProfile_gradientTendsZero
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ (ρ ε₀ : ℝ), 0 < ρ ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ →
        ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          CostaGradientVanishes (fun x : CostaEndPlane =>
            costaUpperEndHeight x +
              costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaUpperGraphParameter
                (costaEndPlaneCoordinate x) /
              costaArticleUpperEndTheta (costaEndPlaneCoordinate x)) := by
  obtain ⟨ρ, εp, hρ, hεp, hprofile⟩ :=
    costaUpperCatenoidalEndWeightedSource_profile_gradientTendsZero hHM
  let ε₀ := min εp (costaArticleScaleRadius hHM)
  have hε₀ : 0 < ε₀ := lt_min hεp (costaArticleScaleRadius_pos hHM)
  refine ⟨ρ, ε₀, hρ, hε₀, ?_⟩
  intro ε hε hεsmall α u
  have hεprofile : ε < εp := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεscale : ε < costaArticleScaleRadius hHM :=
    lt_of_lt_of_le hεsmall (min_le_right _ _)
  have hprofile' := hprofile ε hε hεprofile α u
  obtain ⟨R, hR, hflow⟩ :=
    exists_costaArticleCatenoidalEndFlowGraphHeights_eq_correctedGraphHeights
      hHM ε hε hεscale α u
  let corrected : ℂ → ℝ := costaCatenoidalEndCorrectedGraphHeight
    costaUpperInvertedGraphCorrection
    (fun z => openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
        u.val.1) (costaUpperCatenoidalEndParameter z))
    costaCatenoidLogCoefficient
  have hreadout :
      (fun z => openLiftReading (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε)
        (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
          u.val.1) (costaUpperCatenoidalEndParameter z)) =
        costaCatenoidalEndWeightedSourceChartReadout hHM
          costaUpperCatenoidalEndParameter ε hε α u := by
    funext z
    rfl
  have hprofile'' : CostaGradientVanishes
      (costaScaledCompactifiedLogGraphHeight
        (fun y : CostaEndPlane => corrected (costaEndPlaneCoordinate y))
        costaCatenoidLogCoefficient 0 1) := by
    simpa [corrected] using hprofile'
  let flowHeight : CostaEndPlane → ℝ := fun x =>
    costaUpperEndHeight x +
      costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaUpperGraphParameter
        (costaEndPlaneCoordinate x) /
      costaArticleUpperEndTheta (costaEndPlaneCoordinate x)
  have hflow' : ∀ w : ℂ, R ≤ ‖w‖ →
      flowHeight (costaEndPlaneCoordinate.symm w) =
        endInversionGraphHeight costaCatenoidLogCoefficient 0 corrected w := by
    intro w hw
    have hflowEq := (hflow w hw).2
    rw [← hreadout] at hflowEq
    simpa [flowHeight, corrected] using hflowEq
  have hresult := costaCatenoidalEndFlowGraph_gradientTendsZero
    flowHeight corrected costaCatenoidLogCoefficient R hR hflow' hprofile''
  simpa [flowHeight] using hresult

theorem costaPlanarEndWeightedSource_profile_gradientTendsZero
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ (ρ ε₀ : ℝ), 0 < ρ ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ →
        ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          CostaGradientVanishes
            (costaScaledCompactifiedLogGraphHeight
              (fun y => costaPlanarEndCorrectedGraphHeight
                (fun z => openLiftReading (costaPhysicalHoleInteriorLift ε)
                  (costaPhysicalHoleInteriorReading ε)
                  (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
                    u.val.1) (costaPlanarInversionChart.symm z))
                (costaEndPlaneCoordinate y))
              0 0 (-1 / 2)) := by
  obtain ⟨ρ, ε₀, hρ, hε₀, hdata⟩ :=
    costaPlanarEndWeightedSource_corrected_height_contDiffOn_chart hHM
  refine ⟨ρ, ε₀, hρ, hε₀, ?_⟩
  intro ε hε hεsmall α u
  obtain ⟨_q, _hq, _hinterior, _hsourceBound, hheight⟩ :=
    hdata ε hε hεsmall α u
  let corrected : ℂ → ℝ := costaPlanarEndCorrectedGraphHeight
    (fun z => openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
        u.val.1) (costaPlanarInversionChart.symm z))
  have hAt : ContDiffAt ℝ 2 corrected 0 :=
    hheight.contDiffAt (costaPlanarFlow_closedBall_zero_mem_nhds hρ)
  have hcoord : ContDiffAt ℝ ∞ costaEndPlaneCoordinate 0 :=
    costaEndPlaneCoordinate.toContinuousLinearEquiv.contDiff.contDiffAt
  have hcoordZero : costaEndPlaneCoordinate (0 : CostaEndPlane) = 0 := by simp
  have hAtCoord : ContDiffAt ℝ 2 corrected (costaEndPlaneCoordinate 0) := by
    simpa [hcoordZero] using hAt
  have hAtPlane : ContDiffAt ℝ 2 (fun y : CostaEndPlane => corrected
      (costaEndPlaneCoordinate y)) 0 :=
    ContDiffAt.comp (f := costaEndPlaneCoordinate) (g := corrected) 0 hAtCoord
      (hcoord.of_le (by norm_num))
  have hresult := costaScaledCompactifiedLogGraphHeight_gradient_tends_zero
    (fun y : CostaEndPlane => corrected (costaEndPlaneCoordinate y))
    0 0 (-1 / 2) hAtPlane
  simpa [corrected, CostaGradientVanishes] using hresult

/-- The actual article planar flow-height graph has horizontal gradient tending to zero. The physical source trace and article normal factor
remain explicit. -/
theorem costaPlanarEndWeightedSource_flowProfile_gradientTendsZero
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ (ρ ε₀ : ℝ), 0 < ρ ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ →
        ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          CostaGradientVanishes (fun x : CostaEndPlane =>
            costaPlanarGraphHeight (costaEndPlaneCoordinate x) -
              costaArticlePhysicalHoleSourceTrace hHM ε hε α u
                costaPlanarGraphParameter (costaEndPlaneCoordinate x) /
              costaArticlePlanarEndTheta (costaEndPlaneCoordinate x)) := by
  obtain ⟨ρ, εp, hρ, hεp, hprofile⟩ :=
    costaPlanarEndWeightedSource_profile_gradientTendsZero hHM
  let ε₀ := min εp (costaArticleScaleRadius hHM)
  have hε₀ : 0 < ε₀ := lt_min hεp (costaArticleScaleRadius_pos hHM)
  refine ⟨ρ, ε₀, hρ, hε₀, ?_⟩
  intro ε hε hεsmall α u
  have hεprofile : ε < εp := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεscale : ε < costaArticleScaleRadius hHM :=
    lt_of_lt_of_le hεsmall (min_le_right _ _)
  have hprofile' := hprofile ε hε hεprofile α u
  obtain ⟨R, hR, hflow⟩ :=
    exists_costaArticlePlanarFlowHeight_eq_correctedProfile
      hHM ε hε hεscale α u
  let normalSource : ℂ → ℝ := fun q => openLiftReading
    (costaPhysicalHoleInteriorLift ε) (costaPhysicalHoleInteriorReading ε)
    (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
    (costaPlanarInversionChart.symm q)
  let sourceTrace : ℂ → ℝ := costaArticlePhysicalHoleSourceTrace hHM ε hε α u
    costaPlanarGraphParameter
  have hflow' : ∀ w : ℂ, R ≤ ‖w‖ →
      costaPlanarGraphHeight w - sourceTrace w / costaArticlePlanarEndTheta w =
        costaPlanarEndCorrectedGraphHeight normalSource
          (costaHorizontalInversion w) := by
    intro w hw
    simpa [normalSource, sourceTrace] using hflow w hw
  let flowHeight : CostaEndPlane → ℝ := fun x =>
    costaPlanarGraphHeight (costaEndPlaneCoordinate x) -
      sourceTrace (costaEndPlaneCoordinate x) /
        costaArticlePlanarEndTheta (costaEndPlaneCoordinate x)
  let profile : CostaEndPlane → ℝ :=
    costaScaledCompactifiedLogGraphHeight
      (fun y : CostaEndPlane =>
        costaPlanarEndCorrectedGraphHeight normalSource (costaEndPlaneCoordinate y))
      0 0 (-1 / 2)
  have heq := costaPlanarFlowGraph_eq_scaledProfile_on_tail normalSource
    sourceTrace costaArticlePlanarEndTheta R hR hflow'
  have hresult := costaGradientVanishes_of_eq_on_tail flowHeight profile R heq hprofile'
  simpa [flowHeight, profile, sourceTrace] using hresult


/-- The three actual Costa source-shifted profiles have horizontal gradients
vanishing at infinity, uniformly in the sense of each individual end. -/
theorem costaArticleEndProfiles_gradientTendsZero (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε (hε : 0 < ε), ε < ε₀ →
      ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H ε hε α),
        CostaGradientVanishes (costaSolvedPlanarEndProfile H ε hε α u) ∧
        CostaGradientVanishes (costaSolvedLowerEndProfile H ε hε α u) ∧
        CostaGradientVanishes (costaSolvedUpperEndProfile H ε hε α u) := by
  obtain ⟨_,ep,_,hep,hp⟩ := costaPlanarEndWeightedSource_flowProfile_gradientTendsZero H
  obtain ⟨_,el,_,hel,hl⟩ := costaLowerCatenoidalEndWeightedSource_flowProfile_gradientTendsZero H
  obtain ⟨_,eu,_,heu,hu⟩ := costaUpperCatenoidalEndWeightedSource_flowProfile_gradientTendsZero H
  refine ⟨min ep (min el eu),lt_min hep (lt_min hel heu),?_⟩
  intro ε hε hsmall α u
  obtain ⟨hp',hl',hu'⟩ := (lt_min_iff.mp hsmall).imp_right lt_min_iff.mp
  exact ⟨hp ε hε hp' α u,hl ε hε hl' α u,hu ε hε hu' α u⟩

/-- Vanishing horizontal gradient is invariant under positive graph rescaling
when the original profile is smooth outside a compact set. -/
theorem CostaGradientVanishes.unscale {f : CostaEndPlane → ℝ} {ε : ℝ}
    (hε : 0 < ε) (h : CostaGradientVanishes f)
    (hsmooth : ∃ R : ℝ, ContDiffOn ℝ ∞ f {x | R < ‖x‖}) :
    CostaGradientVanishes (costaUnscaledEndProfile ε f) := by
  obtain ⟨R,hR⟩ := hsmooth
  intro δ hδ
  obtain ⟨S,hS⟩ := h δ hδ
  let T := max S (R+1)
  refine ⟨T / ε,?_⟩
  intro x hx
  have hlarge : T ≤ ‖ε • x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hε]
    exact ((div_le_iff₀ hε).mp hx).trans_eq (mul_comm _ _)
  have hR' : R < ‖ε • x‖ := by have := le_max_right S (R+1); linarith
  have hopen : IsOpen {x : CostaEndPlane | R < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hf : DifferentiableAt ℝ f (ε • x) :=
    (hR.contDiffAt (hopen.mem_nhds hR')).differentiableAt (by simp)
  rw [costaUnscaledEndProfile_fderiv ε hε f x hf]
  exact hS (ε • x) ((le_max_left _ _).trans hlarge)


end SteklovLean.Costa
