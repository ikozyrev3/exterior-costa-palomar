module

public import SteklovLean.Costa.ArticleWeightedSourceEndDipole
public import SteklovLean.Costa.CatenoidalEndActualGraphNormal
public import SteklovLean.Costa.Statement.RegularEndGradientAdapter

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Bounded gradient for the actual compactified weighted-source profiles on
both Costa catenoidal ends. The conclusion is a graph-tail estimate, retaining
the exact signed logarithmic coefficient and the physical source chart. -/

noncomputable section
namespace SteklovLean.Costa

open Metric
open scoped ContDiff Topology NNReal

private lemma costaCatenoidalGradient_closedBall_zero_mem_nhds {ρ : ℝ}
    (hρ : 0 < ρ) : Metric.closedBall (0 : ℂ) ρ ∈ 𝓝 (0 : ℂ) := by
  exact Filter.mem_of_superset (Metric.ball_mem_nhds _ hρ)
    Metric.ball_subset_closedBall

/-- A logarithmic graph with any fixed scaled inversion and a C² compactified
remainder has bounded gradient on a genuine exterior tail. -/
theorem costaScaledCompactifiedLogGraphHeight_hasBoundedGraphGradient
    (h : CostaEndPlane → ℝ) (a b scale : ℝ)
    (hh : ContDiffAt ℝ 2 h 0) (R : ℝ) (hR : 0 < R) :
    HasBoundedGraphGradient
      (costaScaledCompactifiedLogGraphHeight h a b scale) := by
  let hScaled : CostaEndPlane → ℝ := fun y ↦ h (scale • y)
  have hscale : ContDiffAt ℝ ∞ (fun y : CostaEndPlane ↦ scale • y) 0 := by
    fun_prop
  have hscaleZero : scale • (0 : CostaEndPlane) = 0 := by simp
  have hScaledAt : ContDiffAt ℝ 2 hScaled 0 := by
    have hh0 : ContDiffAt ℝ 2 h (scale • (0 : CostaEndPlane)) := by
      simpa [hscaleZero] using hh
    change ContDiffAt ℝ 2 (h ∘ (fun y : CostaEndPlane ↦ scale • y)) 0
    exact ContDiffAt.comp (f := fun y : CostaEndPlane ↦ scale • y)
      (g := h) 0 hh0 (hscale.of_le (by norm_num))
  let f : CostaEndPlane → ℝ := costaScaledCompactifiedLogGraphHeight h a b scale
  have hgraph : ∀ x : CostaEndPlane, R ≤ ‖x‖ →
      f x = a * Real.log ‖x‖ + b + hScaled (CostaChallenge.articlePlanarInversion x) := by
    intro x _
    simp [f, costaScaledCompactifiedLogGraphHeight, hScaled]
  obtain ⟨S, K, hRS, hK, hbound⟩ :=
    CostaChallenge.exists_boundedGradient_of_compactifiedC2_with_value
      f R a hScaled b hScaledAt hgraph
  exact ⟨S, K, lt_of_lt_of_le hR hRS, hK, hbound⟩

private theorem costaEndPlaneCoordinate_articlePlanarInversion (x : CostaEndPlane) :
    costaEndPlaneCoordinate (CostaChallenge.articlePlanarInversion x) =
      endInversion (costaEndPlaneCoordinate x) := by
  simp [CostaChallenge.articlePlanarInversion, endInversion]

private theorem costaScaledCompactifiedLogGraphHeight_eq_endInversionGraphHeight
    (h : ℂ → ℝ) (a : ℝ) (x : CostaEndPlane) :
    costaScaledCompactifiedLogGraphHeight
        (fun y : CostaEndPlane => h (costaEndPlaneCoordinate y)) a 0 1 x =
      endInversionGraphHeight a 0 h (costaEndPlaneCoordinate x) := by
  rw [endInversionGraphHeight_eq_article]
  simp only [costaScaledCompactifiedLogGraphHeight, one_smul, add_zero]
  rw [← costaEndPlaneCoordinate.norm_map x,
    costaEndPlaneCoordinate_articlePlanarInversion x]

private theorem hasBoundedGraphGradient_of_eq_on_tail
    (f g : CostaEndPlane → ℝ) (R S K : ℝ) (hR : 0 < R) (hK : 0 ≤ K)
    (heq : ∀ x : CostaEndPlane, R ≤ ‖x‖ → f x = g x)
    (hbound : ∀ x : CostaEndPlane, S ≤ ‖x‖ → ‖fderiv ℝ g x‖ ≤ K) :
    HasBoundedGraphGradient f := by
  let T := max (R + 1) S
  refine ⟨T, K, ?_, hK, ?_⟩
  · exact lt_of_lt_of_le (by linarith : 0 < R + 1) (le_max_left _ _)
  intro x hx
  have hRx : R < ‖x‖ := by
    exact lt_of_lt_of_le (lt_of_lt_of_le (by linarith : R < R + 1)
      (le_max_left _ _)) hx
  have hSx : S ≤ ‖x‖ := (le_max_right _ _).trans hx
  have hlocal' : ∀ᶠ z : CostaEndPlane in 𝓝 x, ‖z‖ ∈ Set.Ioi R :=
    continuous_norm.continuousAt.eventually
      (isOpen_Ioi.mem_nhds (show ‖x‖ ∈ Set.Ioi R from hRx))
  have hlocal : (fun z : CostaEndPlane => f z) =ᶠ[𝓝 x] fun z => g z := by
    filter_upwards [hlocal'] with z hz
    exact heq z (le_of_lt hz)
  rw [hlocal.fderiv_eq]
  exact hbound x hSx

private theorem hasPlanarDipoleExpansion_of_eq_on_tail
    (f g : CostaEndPlane → ℝ) (μ ζ R : ℝ) (hR : 0 < R)
    (heq : ∀ x : CostaEndPlane, R ≤ ‖x‖ → f x = g x)
    (hexp : HasPlanarDipoleExpansion g μ ζ) : HasPlanarDipoleExpansion f μ ζ := by
  obtain ⟨S, C, c, hS, hC, hbound⟩ := hexp
  let T := max R S
  refine ⟨T, C, c, lt_of_lt_of_le hR (le_max_left _ _), hC, ?_⟩
  intro x hx
  rw [heq x ((le_max_left _ _).trans hx)]
  exact hbound x ((le_max_right _ _).trans hx)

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

/-- Transfer the profile gradient estimate to an actual catenoidal flow graph
when its exact logarithmic graph identity holds on a tail. -/
theorem costaCatenoidalEndFlowGraph_hasBoundedGraphGradient
    (f : CostaEndPlane → ℝ) (corrected : ℂ → ℝ) (a R : ℝ) (hR : 0 < R)
    (hflow : ∀ w : ℂ, R ≤ ‖w‖ →
      f (costaEndPlaneCoordinate.symm w) = endInversionGraphHeight a 0 corrected w)
    (hprofile : HasBoundedGraphGradient
      (costaScaledCompactifiedLogGraphHeight
        (fun y : CostaEndPlane => corrected (costaEndPlaneCoordinate y)) a 0 1)) :
    HasBoundedGraphGradient f := by
  obtain ⟨S, K, hS, hK, hbound⟩ := hprofile
  let profile : CostaEndPlane → ℝ :=
    costaScaledCompactifiedLogGraphHeight
      (fun y : CostaEndPlane => corrected (costaEndPlaneCoordinate y)) a 0 1
  have heq := costaCatenoidalEndFlowGraph_eq_profile_on_tail f corrected a R hflow
  exact hasBoundedGraphGradient_of_eq_on_tail f profile R S K hR hK heq
    (fun x hx => hbound x hx)

/-- The actual lower catenoidal corrected weighted-source profile satisfies
the exact planar bounded-gradient condition required at its end. -/
theorem costaLowerCatenoidalEndWeightedSource_profile_hasBoundedGraphGradient
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ (ρ ε₀ : ℝ), 0 < ρ ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ →
        ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          HasBoundedGraphGradient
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
  have hresult := costaScaledCompactifiedLogGraphHeight_hasBoundedGraphGradient
    h (-costaCatenoidLogCoefficient) 0 1 hAtPlane ρ hρ
  simpa [h, corrected] using hresult

/-- The actual upper catenoidal corrected weighted-source profile satisfies
the exact planar bounded-gradient condition required at its end. -/
theorem costaUpperCatenoidalEndWeightedSource_profile_hasBoundedGraphGradient
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ (ρ ε₀ : ℝ), 0 < ρ ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ →
        ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          HasBoundedGraphGradient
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
  have hresult := costaScaledCompactifiedLogGraphHeight_hasBoundedGraphGradient
    h costaCatenoidLogCoefficient 0 1 hAtPlane ρ hρ
  simpa [h, corrected] using hresult

/-- The actual lower catenoidal weighted-source flow graph has bounded
gradient on a genuine exterior tail, by transfer from its exact corrected
profile identity. -/
theorem costaLowerCatenoidalEndWeightedSource_flowProfile_hasBoundedGraphGradient
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ (ρ ε₀ : ℝ), 0 < ρ ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ →
        ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          HasBoundedGraphGradient (fun x : CostaEndPlane =>
            costaLowerEndHeight x +
              costaArticlePhysicalHoleSourceTrace hHM ε hε α u
                (fun z => (1 / 2 : ℂ) + costaHalfGraphDisplacement z)
                (costaEndPlaneCoordinate x) /
              costaArticleLowerEndTheta (costaEndPlaneCoordinate x)) := by
  obtain ⟨ρ, εp, hρ, hεp, hprofile⟩ :=
    costaLowerCatenoidalEndWeightedSource_profile_hasBoundedGraphGradient hHM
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
  have hprofile'' : HasBoundedGraphGradient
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
  have hresult := costaCatenoidalEndFlowGraph_hasBoundedGraphGradient
    flowHeight corrected (-costaCatenoidLogCoefficient) R hR hflow' hprofile''
  simpa [flowHeight] using hresult

/-- The actual upper catenoidal weighted-source flow graph has bounded
gradient on a genuine exterior tail, by transfer from its exact corrected
profile identity. -/
theorem costaUpperCatenoidalEndWeightedSource_flowProfile_hasBoundedGraphGradient
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ (ρ ε₀ : ℝ), 0 < ρ ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ →
        ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          HasBoundedGraphGradient (fun x : CostaEndPlane =>
            costaUpperEndHeight x +
              costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaUpperGraphParameter
                (costaEndPlaneCoordinate x) /
              costaArticleUpperEndTheta (costaEndPlaneCoordinate x)) := by
  obtain ⟨ρ, εp, hρ, hεp, hprofile⟩ :=
    costaUpperCatenoidalEndWeightedSource_profile_hasBoundedGraphGradient hHM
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
  have hprofile'' : HasBoundedGraphGradient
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
  have hresult := costaCatenoidalEndFlowGraph_hasBoundedGraphGradient
    flowHeight corrected costaCatenoidLogCoefficient R hR hflow' hprofile''
  simpa [flowHeight] using hresult

/-- The actual lower catenoidal weighted-source flow graph has the exact
logarithmic-plus-dipole asymptotic on an exterior tail. -/
theorem costaLowerCatenoidalEndWeightedSource_flowProfile_hasPlanarDipoleExpansion
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ (ρ ε₀ : ℝ), 0 < ρ ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ →
        ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          HasPlanarDipoleExpansion (fun x : CostaEndPlane =>
            costaLowerEndHeight x +
              costaArticlePhysicalHoleSourceTrace hHM ε hε α u
                (fun z => (1 / 2 : ℂ) + costaHalfGraphDisplacement z)
                (costaEndPlaneCoordinate x) /
              costaArticleLowerEndTheta (costaEndPlaneCoordinate x))
            (-costaCatenoidLogCoefficient)
            (costaCatenoidalEndCorrectedGraphHeight costaHalfInvertedGraphCorrection
              (costaCatenoidalEndWeightedSourceChartReadout hHM
                costaLowerCatenoidalEndParameter ε hε α u)
              (-costaCatenoidLogCoefficient) 0) := by
  obtain ⟨ρ, εp, hρ, hεp, hprofile⟩ :=
    costaLowerCatenoidalEndWeightedSource_profile_hasPlanarDipoleExpansion hHM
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
  have hprofile'' : HasPlanarDipoleExpansion
      (costaScaledCompactifiedLogGraphHeight
        (fun y : CostaEndPlane => corrected (costaEndPlaneCoordinate y))
        (-costaCatenoidLogCoefficient) 0 1)
      (-costaCatenoidLogCoefficient) (corrected 0) := by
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
  let profile : CostaEndPlane → ℝ :=
    costaScaledCompactifiedLogGraphHeight
      (fun y : CostaEndPlane => corrected (costaEndPlaneCoordinate y))
      (-costaCatenoidLogCoefficient) 0 1
  have heq := costaCatenoidalEndFlowGraph_eq_profile_on_tail
    flowHeight corrected (-costaCatenoidLogCoefficient) R hflow'
  have hresult := hasPlanarDipoleExpansion_of_eq_on_tail flowHeight profile
    (-costaCatenoidLogCoefficient) (corrected 0) R hR heq hprofile''
  simpa [flowHeight, ← hreadout] using hresult

/-- The actual upper catenoidal weighted-source flow graph has the exact
logarithmic-plus-dipole asymptotic on an exterior tail. -/
theorem costaUpperCatenoidalEndWeightedSource_flowProfile_hasPlanarDipoleExpansion
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ (ρ ε₀ : ℝ), 0 < ρ ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ →
        ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          HasPlanarDipoleExpansion (fun x : CostaEndPlane =>
            costaUpperEndHeight x +
              costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaUpperGraphParameter
                (costaEndPlaneCoordinate x) /
              costaArticleUpperEndTheta (costaEndPlaneCoordinate x))
            costaCatenoidLogCoefficient
            (costaCatenoidalEndCorrectedGraphHeight costaUpperInvertedGraphCorrection
              (costaCatenoidalEndWeightedSourceChartReadout hHM
                costaUpperCatenoidalEndParameter ε hε α u)
              costaCatenoidLogCoefficient 0) := by
  obtain ⟨ρ, εp, hρ, hεp, hprofile⟩ :=
    costaUpperCatenoidalEndWeightedSource_profile_hasPlanarDipoleExpansion hHM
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
  have hprofile'' : HasPlanarDipoleExpansion
      (costaScaledCompactifiedLogGraphHeight
        (fun y : CostaEndPlane => corrected (costaEndPlaneCoordinate y))
        costaCatenoidLogCoefficient 0 1)
      costaCatenoidLogCoefficient (corrected 0) := by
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
  let profile : CostaEndPlane → ℝ :=
    costaScaledCompactifiedLogGraphHeight
      (fun y : CostaEndPlane => corrected (costaEndPlaneCoordinate y))
      costaCatenoidLogCoefficient 0 1
  have heq := costaCatenoidalEndFlowGraph_eq_profile_on_tail
    flowHeight corrected costaCatenoidLogCoefficient R hflow'
  have hresult := hasPlanarDipoleExpansion_of_eq_on_tail flowHeight profile
    costaCatenoidLogCoefficient (corrected 0) R hR heq hprofile''
  simpa [flowHeight, ← hreadout] using hresult

end SteklovLean.Costa


