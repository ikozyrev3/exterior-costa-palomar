module

public import SteklovLean.Costa.CatenoidalEndWeightedSourceGradient
public import SteklovLean.Costa.PlanarEndActualGraphNormal

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Transfer the two graph regularity clauses from the weighted-source
compactified profile to the actual article flow graph at the planar end. -/

noncomputable section
namespace SteklovLean.Costa

open Metric
open scoped ContDiff Topology NNReal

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

/-- The actual planar corrected weighted-source profile has bounded gradient
on a genuine exterior tail, from its actual C² chart remainder. -/
theorem costaPlanarEndWeightedSource_profile_hasBoundedGraphGradient
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ (ρ ε₀ : ℝ), 0 < ρ ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ →
        ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          HasBoundedGraphGradient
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
  have hresult := costaScaledCompactifiedLogGraphHeight_hasBoundedGraphGradient
    (fun y : CostaEndPlane => corrected (costaEndPlaneCoordinate y))
    0 0 (-1 / 2) hAtPlane ρ hρ
  simpa [corrected] using hresult

/-- The actual article planar flow-height graph has bounded gradient on a
genuine exterior tail. The physical source trace and article normal factor
remain explicit. -/
theorem costaPlanarEndWeightedSource_flowProfile_hasBoundedGraphGradient
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ (ρ ε₀ : ℝ), 0 < ρ ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ →
        ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          HasBoundedGraphGradient (fun x : CostaEndPlane =>
            costaPlanarGraphHeight (costaEndPlaneCoordinate x) -
              costaArticlePhysicalHoleSourceTrace hHM ε hε α u
                costaPlanarGraphParameter (costaEndPlaneCoordinate x) /
              costaArticlePlanarEndTheta (costaEndPlaneCoordinate x)) := by
  obtain ⟨ρ, εp, hρ, hεp, hprofile⟩ :=
    costaPlanarEndWeightedSource_profile_hasBoundedGraphGradient hHM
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
  obtain ⟨S, K, hS, hK, hbound⟩ := hprofile'
  have hresult := hasBoundedGraphGradient_of_eq_on_tail
    flowHeight profile R S K hR hK heq (fun x hx => hbound x hx)
  simpa [flowHeight, profile, sourceTrace] using hresult

/-- The actual article planar flow-height graph has the exact
logarithmic-plus-dipole expansion on an exterior tail. -/
theorem costaPlanarEndWeightedSource_flowProfile_hasPlanarDipoleExpansion
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ (ρ ε₀ : ℝ), 0 < ρ ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ →
        ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          HasPlanarDipoleExpansion (fun x : CostaEndPlane =>
            costaPlanarGraphHeight (costaEndPlaneCoordinate x) -
              costaArticlePhysicalHoleSourceTrace hHM ε hε α u
                costaPlanarGraphParameter (costaEndPlaneCoordinate x) /
              costaArticlePlanarEndTheta (costaEndPlaneCoordinate x))
            0
            (costaPlanarEndCorrectedGraphHeight
              (fun q => openLiftReading (costaPhysicalHoleInteriorLift ε)
                (costaPhysicalHoleInteriorReading ε)
                (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
                  u.val.1) (costaPlanarInversionChart.symm q)) 0) := by
  obtain ⟨ρ, εp, hρ, hεp, hprofile⟩ :=
    costaPlanarEndWeightedSource_profile_hasPlanarDipoleExpansion hHM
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
  have hprofile' : HasPlanarDipoleExpansion profile 0
      (costaPlanarEndCorrectedGraphHeight normalSource 0) := by
    simpa [profile, normalSource] using hprofile'
  have hresult := hasPlanarDipoleExpansion_of_eq_on_tail flowHeight profile
    0 (costaPlanarEndCorrectedGraphHeight normalSource 0) R hR heq hprofile'
  simpa [flowHeight, profile, sourceTrace, normalSource] using hresult

end SteklovLean.Costa


