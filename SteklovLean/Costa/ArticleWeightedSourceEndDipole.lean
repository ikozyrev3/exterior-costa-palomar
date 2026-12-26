module

public import SteklovLean.Costa.CatenoidalEndCorrectedSource
public import SteklovLean.Costa.PlanarEndCorrectedSource
public import SteklovLean.Costa.RegularEndGraphs

@[expose] public section

/-! Exact dipole asymptotics for the compactified graph profiles produced by
the actual weighted source on each Costa end. The conclusions below are the
asymptotic clause of regular-end theory; they do not assert smoothness of all
orders or the global topology of the perturbed surface. -/

noncomputable section
namespace SteklovLean.Costa

open Filter Metric
open scoped Topology ContDiff NNReal

/-- A logarithmic graph whose remainder is given in a scaled compactified
inversion coordinate. -/
def costaScaledCompactifiedLogGraphHeight
    (h : CostaEndPlane → ℝ) (a b scale : ℝ) (x : CostaEndPlane) : ℝ :=
  a * Real.log ‖x‖ + b + h (scale • CostaChallenge.articlePlanarInversion x)

/-- A C² compactified remainder gives the exact two-dimensional dipole
expansion, including for a fixed scalar rescaling of the inversion chart. -/
theorem costaScaledCompactifiedLogGraphHeight_hasPlanarDipoleExpansion
    (h : CostaEndPlane → ℝ) (a b scale : ℝ)
    (hh : ContDiffAt ℝ 2 h 0) :
    HasPlanarDipoleExpansion
      (costaScaledCompactifiedLogGraphHeight h a b scale) a (b + h 0) := by
  let hScaled : CostaEndPlane → ℝ := fun y => h (scale • y)
  have hscale : ContDiffAt ℝ 2 (fun y : CostaEndPlane => scale • y) 0 := by
    fun_prop
  have hscaleZero : scale • (0 : CostaEndPlane) = 0 := by simp
  have hScaledAt : ContDiffAt ℝ 2 hScaled 0 := by
    have hh0 : ContDiffAt ℝ 2 h (scale • (0 : CostaEndPlane)) := by
      simpa [hscaleZero] using hh
    have hcomp := ContDiffAt.comp
      (f := fun y : CostaEndPlane => scale • y) (g := h) 0 hh0 hscale
    change ContDiffAt ℝ 2 (fun y : CostaEndPlane => h (scale • y)) 0
    exact hcomp
  obtain ⟨R, C, c, hR, hC, hTaylor⟩ :=
    CostaChallenge.exists_exact_planar_dipole_expansion_of_compactified_c2
      hScaled hScaledAt
  refine ⟨R, C, c, hR, hC, ?_⟩
  intro x hx
  have harg :
      costaScaledCompactifiedLogGraphHeight h a b scale x -
        (a * Real.log ‖x‖ + (b + h 0) + inner ℝ c x / ‖x‖ ^ 2) =
      hScaled (CostaChallenge.articlePlanarInversion x) -
        (hScaled 0 + inner ℝ c x / ‖x‖ ^ 2) := by
    simp [costaScaledCompactifiedLogGraphHeight, hScaled]
    ring
  rw [harg]
  simpa [hScaled] using hTaylor x hx

/-- The same compactified estimate for a complex-valued chart, transported by
the fixed orthonormal identification of the end plane with ℂ. -/
theorem costaComplexScaledCompactifiedLogGraphHeight_hasPlanarDipoleExpansion
    (h : ℂ → ℝ) (a b scale : ℝ) (hh : ContDiffAt ℝ 2 h 0) :
    HasPlanarDipoleExpansion
      (costaScaledCompactifiedLogGraphHeight
        (fun y => h (costaEndPlaneCoordinate y)) a b scale)
      a (b + h 0) := by
  have hcoord : ContDiffAt ℝ 2 costaEndPlaneCoordinate 0 :=
    costaEndPlaneCoordinate.toContinuousLinearEquiv.contDiff.contDiffAt
  have hcoordZero : costaEndPlaneCoordinate 0 = 0 := by simp
  have hh0 : ContDiffAt ℝ 2 h (costaEndPlaneCoordinate 0) := by
    simpa [hcoordZero] using hh
  have hplane : ContDiffAt ℝ 2
      (fun y : CostaEndPlane => h (costaEndPlaneCoordinate y)) 0 := by
    exact ContDiffAt.comp (f := costaEndPlaneCoordinate) (g := h) 0 hh0 hcoord
  have hresult := costaScaledCompactifiedLogGraphHeight_hasPlanarDipoleExpansion
    (fun y : CostaEndPlane => h (costaEndPlaneCoordinate y)) a b scale hplane
  simpa [costaEndPlaneCoordinate.map_zero] using hresult

theorem costaClosedBall_zero_mem_nhds {ρ : ℝ} (hρ : 0 < ρ) :
    Metric.closedBall (0 : ℂ) ρ ∈ 𝓝 (0 : ℂ) := by
  exact Filter.mem_of_superset (Metric.ball_mem_nhds _ hρ)
    Metric.ball_subset_closedBall

set_option maxHeartbeats 5000000 in
/-- The actual weighted source's corrected planar chart profile has an exact
dipole expansion at infinity. The chart's horizontal inversion is the
article's `-1/2` scaled Euclidean inversion. -/
theorem costaPlanarEndWeightedSource_profile_hasPlanarDipoleExpansion
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ (ρ ε₀ : ℝ), 0 < ρ ∧ 0 < ε₀ ∧
      ∀ ε (hε : 0 < ε), ε < ε₀ →
        ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          HasPlanarDipoleExpansion
            (costaScaledCompactifiedLogGraphHeight
              (fun y => costaPlanarEndCorrectedGraphHeight
                (fun z => openLiftReading (costaPhysicalHoleInteriorLift ε)
                  (costaPhysicalHoleInteriorReading ε)
                  (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
                    u.val.1) (costaPlanarInversionChart.symm z))
                (costaEndPlaneCoordinate y))
              0 0 (-1 / 2))
            0
            (costaPlanarEndCorrectedGraphHeight
              (fun z => openLiftReading (costaPhysicalHoleInteriorLift ε)
                (costaPhysicalHoleInteriorReading ε)
                (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
                  u.val.1) (costaPlanarInversionChart.symm z)) 0) := by
  obtain ⟨ρ, ε₀, hρ, hε₀, hdata⟩ :=
    costaPlanarEndWeightedSource_corrected_height_contDiffOn_chart hHM
  refine ⟨ρ, ε₀, hρ, hε₀, ?_⟩
  intro ε hε hεsmall α u
  obtain ⟨q, hq, hinterior, hsourceBound, hheight⟩ := hdata ε hε hεsmall α u
  let h : ℂ → ℝ := costaPlanarEndCorrectedGraphHeight
    (fun z => openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
        u.val.1) (costaPlanarInversionChart.symm z))
  have hAtBase : ContDiffAt ℝ 2
      (costaPlanarEndCorrectedGraphHeight
        (fun z => openLiftReading (costaPhysicalHoleInteriorLift ε)
          (costaPhysicalHoleInteriorReading ε)
          (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
            u.val.1) (costaPlanarInversionChart.symm z))) 0 :=
    hheight.contDiffAt (costaClosedBall_zero_mem_nhds hρ)
  have hAt : ContDiffAt ℝ 2 h 0 := by
    simpa [h] using hAtBase
  simpa [h] using
    costaComplexScaledCompactifiedLogGraphHeight_hasPlanarDipoleExpansion
      h 0 0 (-1 / 2) hAt

set_option maxHeartbeats 5000000 in
/-- The lower catenoidal corrected profile (with the article's signed
logarithmic coefficient) has the exact dipole expansion for every weighted
source in the fixed source range. -/
theorem costaLowerCatenoidalEndWeightedSource_profile_hasPlanarDipoleExpansion
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ (ρ ε₀ : ℝ), 0 < ρ ∧ 0 < ε₀ ∧
      ∀ ε (hε : 0 < ε), ε < ε₀ →
        ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          HasPlanarDipoleExpansion
            (costaScaledCompactifiedLogGraphHeight
              (fun y => costaCatenoidalEndCorrectedGraphHeight
                costaHalfInvertedGraphCorrection
                (fun z => openLiftReading (costaPhysicalHoleInteriorLift ε)
                  (costaPhysicalHoleInteriorReading ε)
                  (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
                    u.val.1) (costaLowerCatenoidalEndParameter z))
                (-costaCatenoidLogCoefficient)
                (costaEndPlaneCoordinate y))
              (-costaCatenoidLogCoefficient) 0 1)
            (-costaCatenoidLogCoefficient)
            (costaCatenoidalEndCorrectedGraphHeight costaHalfInvertedGraphCorrection
              (fun z => openLiftReading (costaPhysicalHoleInteriorLift ε)
                (costaPhysicalHoleInteriorReading ε)
                (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
                  u.val.1) (costaLowerCatenoidalEndParameter z))
              (-costaCatenoidLogCoefficient) 0) := by
  obtain ⟨ρ, ε₀, hρ, hε₀, hdata⟩ :=
    costaLowerCatenoidalEndWeightedSource_corrected_height_contDiffOn_chart hHM
  refine ⟨ρ, ε₀, hρ, hε₀, ?_⟩
  intro ε hε hεsmall α u
  obtain ⟨q, hq, hinterior, hheight⟩ := hdata ε hε hεsmall α u
  let h : ℂ → ℝ := costaCatenoidalEndCorrectedGraphHeight
    costaHalfInvertedGraphCorrection
    (fun y => openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
        u.val.1) (costaLowerCatenoidalEndParameter y))
    (-costaCatenoidLogCoefficient)
  have hAtBase : ContDiffAt ℝ 2
      (costaCatenoidalEndCorrectedGraphHeight costaHalfInvertedGraphCorrection
        (fun y => openLiftReading (costaPhysicalHoleInteriorLift ε)
          (costaPhysicalHoleInteriorReading ε)
          (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
            u.val.1) (costaLowerCatenoidalEndParameter y))
        (-costaCatenoidLogCoefficient)) 0 :=
    hheight.contDiffAt (costaClosedBall_zero_mem_nhds hρ)
  have hAt : ContDiffAt ℝ 2 h 0 := by
    simpa [h] using hAtBase
  simpa [h] using
    costaComplexScaledCompactifiedLogGraphHeight_hasPlanarDipoleExpansion
      h (-costaCatenoidLogCoefficient) 0 1 hAt

set_option maxHeartbeats 5000000 in
/-- The upper catenoidal corrected profile has the matching exact dipole
expansion with the opposite signed logarithmic coefficient. -/
theorem costaUpperCatenoidalEndWeightedSource_profile_hasPlanarDipoleExpansion
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ (ρ ε₀ : ℝ), 0 < ρ ∧ 0 < ε₀ ∧
      ∀ ε (hε : 0 < ε), ε < ε₀ →
        ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          HasPlanarDipoleExpansion
            (costaScaledCompactifiedLogGraphHeight
              (fun y => costaCatenoidalEndCorrectedGraphHeight
                costaUpperInvertedGraphCorrection
                (fun z => openLiftReading (costaPhysicalHoleInteriorLift ε)
                  (costaPhysicalHoleInteriorReading ε)
                  (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
                    u.val.1) (costaUpperCatenoidalEndParameter z))
                costaCatenoidLogCoefficient
                (costaEndPlaneCoordinate y))
              costaCatenoidLogCoefficient 0 1)
            costaCatenoidLogCoefficient
            (costaCatenoidalEndCorrectedGraphHeight costaUpperInvertedGraphCorrection
              (fun z => openLiftReading (costaPhysicalHoleInteriorLift ε)
                (costaPhysicalHoleInteriorReading ε)
                (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
                  u.val.1) (costaUpperCatenoidalEndParameter z))
              costaCatenoidLogCoefficient 0) := by
  obtain ⟨ρ, ε₀, hρ, hε₀, hdata⟩ :=
    costaUpperCatenoidalEndWeightedSource_corrected_height_contDiffOn_chart hHM
  refine ⟨ρ, ε₀, hρ, hε₀, ?_⟩
  intro ε hε hεsmall α u
  obtain ⟨q, hq, hinterior, hheight⟩ := hdata ε hε hεsmall α u
  let h : ℂ → ℝ := costaCatenoidalEndCorrectedGraphHeight
    costaUpperInvertedGraphCorrection
    (fun y => openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
        u.val.1) (costaUpperCatenoidalEndParameter y))
    costaCatenoidLogCoefficient
  have hAtBase : ContDiffAt ℝ 2
      (costaCatenoidalEndCorrectedGraphHeight costaUpperInvertedGraphCorrection
        (fun y => openLiftReading (costaPhysicalHoleInteriorLift ε)
          (costaPhysicalHoleInteriorReading ε)
          (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
            u.val.1) (costaUpperCatenoidalEndParameter y))
        costaCatenoidLogCoefficient) 0 :=
    hheight.contDiffAt (costaClosedBall_zero_mem_nhds hρ)
  have hAt : ContDiffAt ℝ 2 h 0 := by
    simpa [h] using hAtBase
  simpa [h] using
    costaComplexScaledCompactifiedLogGraphHeight_hasPlanarDipoleExpansion
      h costaCatenoidLogCoefficient 0 1 hAt

end SteklovLean.Costa
