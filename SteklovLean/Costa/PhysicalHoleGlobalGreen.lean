module

public import SteklovLean.Costa.PhysicalHolePolarAnnulusDensity
public import SteklovLean.Costa.PhysicalHolePolarAreaDomain
public import SteklovLean.Costa.PhysicalHolePolarFrontierFlux
public import SteklovLean.Costa.PhysicalHolePolarInteriorAnnulus
public import SteklovLean.Costa.SquareCapCellFlux

@[expose] public section

/-! The actual carrier area integral of the article's weighted Green density
glues across the true Costa frontier collar, the fixed annulus, and all four
square-cap sectors. The common polar profile is shared with the boundary
balance, so the artificial circle fluxes cancel without changing carriers or
domains. -/

noncomputable section
set_option maxHeartbeats 5000000
namespace SteklovLean.Costa

open MeasureTheory Set
open scoped ContDiff Topology NNReal

/-- The canonical flat-area integral of the actual Costa Green density is the
polar flux through the physical-hole frontier. The proof uses the actual
closed carrier measure, its true smooth immersion level, the open-lift source
domains, and the four actual tangent-sector divergence balances. -/
theorem costaPhysicalHoleFlatAreaMeasure_integral_eq_frontierPolarFlux
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ R ε₀ : ℝ, 0 < R ∧ R ≤ 1 / 4 ∧ 0 < ε₀ ∧
      ∀ (ε : ℝ) (hε : 0 < ε), ε < ε₀ →
        ∀ (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α),
          ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
            (∀ θ, radius (θ + 2 * Real.pi) = radius θ) ∧
            (∀ θ, radius θ ∈ Set.Ioo 0 costaEuclideanPositionSqRadialRadius ∧
              ‖costaEuclideanCover
                (omega + radius θ • costaPolarUnitDirection θ)‖ = ε) ∧
            ∃ q : unitInterval × unitInterval → CostaPhysicalHoleCarrier ε,
              Continuous q ∧
              (∀ p, (q p).val = costaTorusProjection
                (omega + costaPhysicalHolePolarTraceRadius radius
                  (fun _ => R) p •
                  costaPolarUnitDirection (costaPhysicalHolePolarTraceAngle p))) ∧
              (∫ x : CostaPhysicalHoleCarrier ε,
                costaPhysicalHoleCarrierPolarGreenBulkDensity hHM ε hε α u v x
                  ∂costaPhysicalHoleFlatAreaMeasure ε) =
                -((2 * Real.pi) * (∫ t : unitInterval,
                  radius (costaPhysicalHolePolarTraceAngle
                    (t, ⟨0, by norm_num⟩)) *
                    costaPhysicalHoleCarrierPolarRadialFlux hHM ε hε α u v
                      (q (t, ⟨0, by norm_num⟩))
                      (costaPhysicalHolePolarTraceAngle (t, ⟨0, by norm_num⟩)) -
                  deriv radius (costaPhysicalHolePolarTraceAngle
                    (t, ⟨0, by norm_num⟩)) *
                    costaPhysicalHoleCarrierPolarAngularFlux hHM ε hε α u v
                      (q (t, ⟨0, by norm_num⟩))
                      (costaPhysicalHolePolarTraceAngle (t, ⟨0, by norm_num⟩)))) := by
  obtain ⟨R, δ, εgreen, hR, hRquarter, hδ, hsmallScale,
    hεgreen, hεgreenδ, hεgreenR, hgreen⟩ :=
    costaPhysicalHolePolarGreen_frontierToThirdCircleBalance hHM
  obtain ⟨εpolar, hεpolar, hpolar⟩ :=
    costaPhysicalHoleSaddlePolar_eq_smoothRadialGraph_ae hHM
  obtain ⟨εsector, hεsector, hsector⟩ :=
    costaPhysicalHole_squareCapSector_actualDivergence hHM
  let ε₀ := min εgreen (min εpolar εsector)
  have hε₀ : 0 < ε₀ := lt_min hεgreen (lt_min hεpolar hεsector)
  refine ⟨R, ε₀, hR, hRquarter, hε₀, ?_⟩
  intro ε hε hεsmall α u v
  have hεgreen' : ε < εgreen := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεpolar' : ε < εpolar :=
    lt_of_lt_of_le hεsmall (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεsector' : ε < εsector :=
    lt_of_lt_of_le hεsmall
      (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨radius, hradius, hperiod, hprofile, hprofileOuter,
    hprofileScaleBound, hprofileInterior, q, hq, hqval,
    hgreenBalance, houterIntegrable, hfrontIntegrable⟩ :=
    hgreen ε hε hεgreen' α u v
  obtain ⟨radiusPolar, hradiusPolar, _hperiodPolar, hprofilePolar,
    _hthreshold, hpolarAE⟩ := hpolar ε hε hεpolar'
  have hlevelPolar : ∀ θ, radiusPolar θ ∈
      Set.Ioo 0 costaEuclideanPositionSqRadialRadius ∧
      ‖costaEuclideanCover
        (omega + radiusPolar θ • costaPolarUnitDirection θ)‖ = ε := by
    intro θ
    exact ⟨(hprofilePolar θ).1, (hprofilePolar θ).2.2⟩
  have hradiusEq : radiusPolar = radius :=
    costaPhysicalHolePolarRadius_eq_of_actualLevel ε radiusPolar radius
      hlevelPolar hprofile
  have hpolarAE' :
      costaPolarPreimage
          (costaSaddleCenteredTorusRegion (costaPhysicalHoleDomain ε)) =ᵐ[volume.prod volume]
        costaPolarRadialGraphRegion radius costaSquarePolarRadius
          (-Real.pi) Real.pi := by
    simpa [hradiusEq] using hpolarAE
  have hf : Continuous
      (costaPhysicalHoleCarrierPolarGreenBulkDensity hHM ε hε α u v) :=
    costaPhysicalHoleCarrierPolarGreenBulkDensity_continuous hHM ε hε α u v
  have hnonneg : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ radius θ := by
    intro θ hθ
    exact (hprofile θ).1.1.le
  have houterProfile : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      radius θ ≤ R / 2 := by
    intro θ hθ
    exact (hprofileOuter θ).le
  obtain ⟨F, hF, hareaSplit⟩ :=
    costaPhysicalHoleFlatAreaMeasure_integral_eq_joinRadialSectors
      ε _ hf radius hradius.continuous hnonneg hpolarAE' R hRquarter
      houterProfile
  obtain ⟨δsector, hδsector, hsectorDomain, hsectorBalance⟩ :=
    hsector ε hε hεsector' α u v
  have hsector0 := costaPhysicalHoleSquareSector_areaIntegral_eq_bulk
    hHM ε hε α u v δsector hδsector 0 (hsectorDomain 0) F hF
  have hsector1 := costaPhysicalHoleSquareSector_areaIntegral_eq_bulk
    hHM ε hε α u v δsector hδsector 1 (hsectorDomain 1) F hF
  have hsector2 := costaPhysicalHoleSquareSector_areaIntegral_eq_bulk
    hHM ε hε α u v δsector hδsector 2 (hsectorDomain 2) F hF
  have hsector3 := costaPhysicalHoleSquareSector_areaIntegral_eq_bulk
    hHM ε hε α u v δsector hδsector 3 (hsectorDomain 3) F hF
  have hsectorArea :
      (∫ p in costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ))
          costaSquarePolarRadius
          (costaSquareCapSectorAngle (0 : Fin 4) (-1))
          (costaSquareCapSectorAngle (0 : Fin 4) 1),
        p.1 * F (costaTorusProjection (Complex.polarCoord.symm p + omega))) +
      (∫ p in costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ))
          costaSquarePolarRadius
          (costaSquareCapSectorAngle (1 : Fin 4) (-1))
          (costaSquareCapSectorAngle (1 : Fin 4) 1),
        p.1 * F (costaTorusProjection (Complex.polarCoord.symm p + omega))) +
      (∫ p in costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ))
          costaSquarePolarRadius
          (costaSquareCapSectorAngle (2 : Fin 4) (-1))
          (costaSquareCapSectorAngle (2 : Fin 4) 1),
        p.1 * F (costaTorusProjection (Complex.polarCoord.symm p + omega))) +
      ∫ p in costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ))
          costaSquarePolarRadius
          (costaSquareCapSectorAngle (3 : Fin 4) (-1))
          (costaSquareCapSectorAngle (3 : Fin 4) 1),
        p.1 * F (costaTorusProjection (Complex.polarCoord.symm p + omega)) =
      costaPhysicalHoleSquareSectorBulk hHM ε hε α u v δsector 0 +
        costaPhysicalHoleSquareSectorBulk hHM ε hε α u v δsector 1 +
        costaPhysicalHoleSquareSectorBulk hHM ε hε α u v δsector 2 +
        costaPhysicalHoleSquareSectorBulk hHM ε hε α u v δsector 3 := by
    rw [hsector0, hsector1, hsector2, hsector3]
  have hcuts := costaPhysicalHoleSquareSector_fourCutFluxes_cancel
    hHM ε hε α u v δsector
  have houter := costaPhysicalHoleSquareCell_outerFlux_eq_neg_fullCircle
    hHM ε hε α u v δsector hδsector hsectorDomain
  have hsectorSum :
      costaPhysicalHoleSquareSectorBulk hHM ε hε α u v δsector 0 +
        costaPhysicalHoleSquareSectorBulk hHM ε hε α u v δsector 1 +
        costaPhysicalHoleSquareSectorBulk hHM ε hε α u v δsector 2 +
        costaPhysicalHoleSquareSectorBulk hHM ε hε α u v δsector 3 =
      -((2 * Real.pi) * (∫ t : unitInterval,
        (1 / 3 : ℝ) * costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
          (2 * Real.pi * t.1, 1 / 3))) := by
    have h0 := hsectorBalance 0
    have h1 := hsectorBalance 1
    have h2 := hsectorBalance 2
    have h3 := hsectorBalance 3
    have hsum :
        costaPhysicalHoleSquareSectorBulk hHM ε hε α u v δsector 0 +
          costaPhysicalHoleSquareSectorBulk hHM ε hε α u v δsector 1 +
          costaPhysicalHoleSquareSectorBulk hHM ε hε α u v δsector 2 +
          costaPhysicalHoleSquareSectorBulk hHM ε hε α u v δsector 3 =
        (costaPhysicalHoleSquareSectorOuterFlux hHM ε hε α u v δsector 0 +
          costaPhysicalHoleSquareSectorOuterFlux hHM ε hε α u v δsector 1 +
          costaPhysicalHoleSquareSectorOuterFlux hHM ε hε α u v δsector 2 +
          costaPhysicalHoleSquareSectorOuterFlux hHM ε hε α u v δsector 3) +
        (costaPhysicalHoleSquareSectorCutFlux hHM ε hε α u v δsector 0 +
          costaPhysicalHoleSquareSectorCutFlux hHM ε hε α u v δsector 1 +
          costaPhysicalHoleSquareSectorCutFlux hHM ε hε α u v δsector 2 +
          costaPhysicalHoleSquareSectorCutFlux hHM ε hε α u v δsector 3) := by
      rw [h0, h1, h2, h3]
      ring
    rw [hcuts, add_zero] at hsum
    exact hsum.trans houter
  have hannulusData :=
    costaPhysicalHolePolarGreen_innerDiskAnnulusBalance_of_profile
      hHM R δ ε hR hRquarter
      hsmallScale
      hε (lt_of_lt_of_le hεgreen' hεgreenδ)
      (lt_of_lt_of_le hεgreen' hεgreenR)
      α u v radius hprofileScaleBound hprofileInterior
  have hannulusDomain := hannulusData.1
  have hcollarArea := costaPhysicalHoleFlatAreaMeasure_collar_eq_carrierDensity
    hHM ε hε α u v R radius hradius.continuous hperiod
    (fun θ => (hprofile θ).1.1) hprofileOuter q hqval F hF
  have hannulusArea := costaPhysicalHoleFlatAreaMeasure_annulus_eq_carrierDensity
    hHM ε hε α u v R hR hRquarter hannulusDomain F hF
  have hannulusDensity := costaPhysicalHolePolarGreen_innerAnnulus_eq_carrierDensity
    hHM ε hε α u v R hannulusDomain
  have hannulusAreaDiv := hannulusArea.trans hannulusDensity.symm
  have hgreenArea :
      (∫ p in costaPolarRadialGraphRegion (fun _ => R / 2)
          (fun _ => (1 / 3 : ℝ)) (-Real.pi) Real.pi,
        p.1 * F (costaTorusProjection (Complex.polarCoord.symm p + omega))) +
      (∫ p in costaPolarRadialGraphRegion radius (fun _ => R / 2)
          (-Real.pi) Real.pi,
        p.1 * F (costaTorusProjection (Complex.polarCoord.symm p + omega))) =
      (2 * Real.pi) * (∫ t : unitInterval,
        (1 / 3 : ℝ) * costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
            (2 * Real.pi * t.1, 1 / 3) -
          (radius (costaPhysicalHolePolarTraceAngle
              (t, ⟨0, by norm_num⟩)) *
              costaPhysicalHoleCarrierPolarRadialFlux hHM ε hε α u v
                (q (t, ⟨0, by norm_num⟩))
                (costaPhysicalHolePolarTraceAngle (t, ⟨0, by norm_num⟩)) -
            deriv radius (costaPhysicalHolePolarTraceAngle
              (t, ⟨0, by norm_num⟩)) *
              costaPhysicalHoleCarrierPolarAngularFlux hHM ε hε α u v
                (q (t, ⟨0, by norm_num⟩))
                (costaPhysicalHolePolarTraceAngle (t, ⟨0, by norm_num⟩)))) := by
    calc
      _ =
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            ∫ r in (R / 2)..(1 / 3 : ℝ),
              costaPhysicalHolePolarRadialFluxField hHM ε hε α u v (θ, r) +
                r * (fderiv ℝ
                  (costaPhysicalHolePolarRadialFluxField hHM ε hε α u v)
                  (θ, r)) (0, 1) +
                (fderiv ℝ
                  (costaPhysicalHolePolarAngularFluxField hHM ε hε α u v)
                  (θ, r)) (1, 0)) +
            (2 * Real.pi) *
              (∫ t : unitInterval, ∫ s : unitInterval,
                (R / 2 - radius (costaPhysicalHolePolarTraceAngle (t, s))) *
                  costaPhysicalHolePolarTraceRadius radius (fun _ => R) (t, s) *
                  costaPhysicalHoleCarrierPolarGreenBulkDensity hHM ε hε α u v
                    (q (t, s))) := by
          rw [← hcollarArea, ← hannulusAreaDiv]
      _ = _ := hgreenBalance
  let collarArea : ℝ :=
    ∫ p in costaPolarRadialGraphRegion radius (fun _ => R / 2)
      (-Real.pi) Real.pi,
      p.1 * F (costaTorusProjection (Complex.polarCoord.symm p + omega))
  let annulusArea : ℝ :=
    ∫ p in costaPolarRadialGraphRegion (fun _ => R / 2)
      (fun _ => (1 / 3 : ℝ)) (-Real.pi) Real.pi,
      p.1 * F (costaTorusProjection (Complex.polarCoord.symm p + omega))
  let sectorArea (j : Fin 4) : ℝ :=
    ∫ p in costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ))
      costaSquarePolarRadius (costaSquareCapSectorAngle j (-1))
      (costaSquareCapSectorAngle j 1),
      p.1 * F (costaTorusProjection (Complex.polarCoord.symm p + omega))
  let sectorBulk (j : Fin 4) : ℝ :=
    costaPhysicalHoleSquareSectorBulk hHM ε hε α u v δsector j
  have hsectorArea' :
      sectorArea 0 + sectorArea 1 + sectorArea 2 + sectorArea 3 =
        sectorBulk 0 + sectorBulk 1 + sectorBulk 2 + sectorBulk 3 := by
    simpa [sectorArea, sectorBulk] using hsectorArea
  have hareaSplit' :
      (∫ x : CostaPhysicalHoleCarrier ε,
        costaPhysicalHoleCarrierPolarGreenBulkDensity hHM ε hε α u v x
          ∂costaPhysicalHoleFlatAreaMeasure ε) =
        (((collarArea + annulusArea + sectorArea 0) + sectorArea 1) +
          sectorArea 2) + sectorArea 3 := by
    simpa [collarArea, annulusArea, sectorArea] using hareaSplit
  have hareaToBulks :
      (∫ x : CostaPhysicalHoleCarrier ε,
        costaPhysicalHoleCarrierPolarGreenBulkDensity hHM ε hε α u v x
          ∂costaPhysicalHoleFlatAreaMeasure ε) =
        (collarArea + annulusArea) +
          (sectorBulk 0 + sectorBulk 1 + sectorBulk 2 + sectorBulk 3) := by
    calc
      _ = (collarArea + annulusArea) +
            (sectorArea 0 + sectorArea 1 + sectorArea 2 + sectorArea 3) := by
          rw [hareaSplit']
          ring
      _ = _ := by rw [hsectorArea']
  refine ⟨radius, hradius, hperiod, hprofile, q, hq, hqval, ?_⟩
  calc
    _ =
        (∫ p in costaPolarRadialGraphRegion radius (fun _ => R / 2)
            (-Real.pi) Real.pi,
          p.1 * F (costaTorusProjection (Complex.polarCoord.symm p + omega))) +
        (∫ p in costaPolarRadialGraphRegion (fun _ => R / 2)
            (fun _ => (1 / 3 : ℝ)) (-Real.pi) Real.pi,
          p.1 * F (costaTorusProjection (Complex.polarCoord.symm p + omega))) +
        (costaPhysicalHoleSquareSectorBulk hHM ε hε α u v δsector 0 +
          costaPhysicalHoleSquareSectorBulk hHM ε hε α u v δsector 1 +
          costaPhysicalHoleSquareSectorBulk hHM ε hε α u v δsector 2 +
          costaPhysicalHoleSquareSectorBulk hHM ε hε α u v δsector 3) := by
          exact hareaToBulks
    _ =
        ((∫ p in costaPolarRadialGraphRegion (fun _ => R / 2)
            (fun _ => (1 / 3 : ℝ)) (-Real.pi) Real.pi,
          p.1 * F (costaTorusProjection (Complex.polarCoord.symm p + omega))) +
          (∫ p in costaPolarRadialGraphRegion radius (fun _ => R / 2)
            (-Real.pi) Real.pi,
          p.1 * F (costaTorusProjection (Complex.polarCoord.symm p + omega)))) +
        (costaPhysicalHoleSquareSectorBulk hHM ε hε α u v δsector 0 +
          costaPhysicalHoleSquareSectorBulk hHM ε hε α u v δsector 1 +
          costaPhysicalHoleSquareSectorBulk hHM ε hε α u v δsector 2 +
          costaPhysicalHoleSquareSectorBulk hHM ε hε α u v δsector 3) := by ring
    _ =
        (2 * Real.pi) * (∫ t : unitInterval,
          (1 / 3 : ℝ) * costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
              (2 * Real.pi * t.1, 1 / 3) -
            (radius (costaPhysicalHolePolarTraceAngle
                (t, ⟨0, by norm_num⟩)) *
                costaPhysicalHoleCarrierPolarRadialFlux hHM ε hε α u v
                  (q (t, ⟨0, by norm_num⟩))
                  (costaPhysicalHolePolarTraceAngle (t, ⟨0, by norm_num⟩)) -
              deriv radius (costaPhysicalHolePolarTraceAngle
                (t, ⟨0, by norm_num⟩)) *
                costaPhysicalHoleCarrierPolarAngularFlux hHM ε hε α u v
                  (q (t, ⟨0, by norm_num⟩))
                  (costaPhysicalHolePolarTraceAngle (t, ⟨0, by norm_num⟩)))) +
        -((2 * Real.pi) * (∫ t : unitInterval,
          (1 / 3 : ℝ) * costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
            (2 * Real.pi * t.1, 1 / 3))) := by
          rw [hgreenArea, hsectorSum]
    _ = _ := by
          rw [integral_sub houterIntegrable hfrontIntegrable]
          ring

/-- Global Green identity on the actual Costa physical-hole carrier: the
canonical area integral of the article density equals the Robin boundary
pairing against the genuine flat outward normal and canonical boundary
Riemannian measure. The polar parametrization is only an intermediate chart;
the conclusion uses the original geometric boundary. -/
theorem costaPhysicalHoleFlatAreaMeasure_integral_eq_boundaryGreenPairing
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, ∃ hε₀atlas : ε₀ ≤ costaBoundaryAtlasRadius hHM,
      0 < ε₀ ∧
      ∀ (ε : ℝ) (hε : 0 < ε) (hεsmall : ε < ε₀)
        (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α),
        let hεatlas : ε < costaBoundaryAtlasRadius hHM :=
          hεsmall.trans_le hε₀atlas
        (∫ x : CostaPhysicalHoleCarrier ε,
          costaPhysicalHoleCarrierPolarGreenBulkDensity hHM ε hε α u v x
            ∂costaPhysicalHoleFlatAreaMeasure ε) =
          ∫ b,
            costaWeightedSourceBoundaryFlatNormalReading hHM ε hε α u b *
              costaWeightedSourceBoundaryValue hHM ε hε α v b ∂
                costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas := by
  obtain ⟨_R, εgreen, _hR, _hRquarter, hεgreen, hglobal⟩ :=
    costaPhysicalHoleFlatAreaMeasure_integral_eq_frontierPolarFlux hHM
  obtain ⟨εboundary, hεboundaryAtlas, hεboundary, _Rboundary, _hRboundary,
    hboundary⟩ := costaPhysicalHolePolarGreen_frontierFluxIntegral hHM
  let ε₀ := min εgreen εboundary
  have hε₀ : 0 < ε₀ := lt_min hεgreen hεboundary
  have hε₀atlas : ε₀ ≤ costaBoundaryAtlasRadius hHM :=
    (min_le_right _ _).trans hεboundaryAtlas
  refine ⟨ε₀, hε₀atlas, hε₀, ?_⟩
  intro ε hε hεsmall α u v
  have hεgreen' : ε < εgreen := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεboundary' : ε < εboundary :=
    lt_of_lt_of_le hεsmall (min_le_right _ _)
  let hεatlas : ε < costaBoundaryAtlasRadius hHM := hεsmall.trans_le hε₀atlas
  obtain ⟨radius, hradius, _hperiod, hprofile, q, hq, hqval, harea⟩ :=
    hglobal ε hε hεgreen' α u v
  obtain ⟨radiusBoundary, hradiusBoundary, hperiodBoundary, hlevelBoundary,
    e, heval, qBoundary, hqBoundary, hqBoundaryVal, hqFrontier, hboundaryFlux⟩ :=
    hboundary ε hε hεboundary' α u v
  have hradiusEq : radiusBoundary = radius :=
    costaPhysicalHolePolarRadius_eq_of_actualLevel ε radiusBoundary radius
      hlevelBoundary hprofile
  let zero : unitInterval := ⟨0, by norm_num⟩
  let unitParam (t : ℝ) (ht : t ∈ Set.Icc 0 (2 * Real.pi)) : unitInterval :=
    ⟨t / (2 * Real.pi), by
      constructor
      · exact div_nonneg ht.1 (by positivity)
      · apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).2
        simpa using ht.2⟩
  have hangleParam (t : ℝ) (ht : t ∈ Set.Icc 0 (2 * Real.pi)) :
      costaPhysicalHolePolarTraceAngle (unitParam t ht, zero) = t := by
    have hden : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    dsimp [unitParam, zero, costaPhysicalHolePolarTraceAngle]
    field_simp
  have hparam (t : ℝ) (ht : t ∈ Set.Icc 0 (2 * Real.pi)) :
      costaPhysicalHolePolarFrontierParameter t = (unitParam t ht, zero) := by
    apply Prod.ext
    · apply Subtype.ext
      have ht0 : 0 ≤ t / (2 * Real.pi) := div_nonneg ht.1 (by positivity)
      have ht1 : t / (2 * Real.pi) ≤ 1 := by
        apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).2
        simpa using ht.2
      simp [unitParam, costaPhysicalHolePolarFrontierParameter,
        max_eq_right ht0, min_eq_right ht1]
    · apply Subtype.ext
      rfl
  have hfrontierAngle (t : ℝ) (ht : t ∈ Set.Icc 0 (2 * Real.pi)) :
      costaPhysicalHolePolarTraceAngle
        (costaPhysicalHolePolarFrontierParameter t) = t := by
    rcases eq_or_lt_of_le ht.1 with hzero | hpositive
    · subst t
      simp [costaPhysicalHolePolarFrontierParameter,
        costaPhysicalHolePolarTraceAngle]
    · exact costaPhysicalHolePolarFrontierParameter_angle t ⟨hpositive, ht.2⟩
  have hfrontierPoint (t : ℝ) (ht : t ∈ Set.Icc 0 (2 * Real.pi)) :
      qBoundary (costaPhysicalHolePolarFrontierParameter t) =
        q (unitParam t ht, zero) := by
    apply Subtype.ext
    rw [hqBoundaryVal, hqval]
    have hbAngle := hfrontierAngle t ht
    have hgAngle := hangleParam t ht
    have hbRadius : costaPhysicalHolePolarTraceRadius radiusBoundary
        (fun _ => _Rboundary) (costaPhysicalHolePolarFrontierParameter t) =
        radiusBoundary t := by
      change radiusBoundary
          (costaPhysicalHolePolarTraceAngle
            (costaPhysicalHolePolarFrontierParameter t)) +
        (costaPhysicalHolePolarFrontierParameter t).2.1 * _ = radiusBoundary t
      rw [hbAngle]
      simp [costaPhysicalHolePolarFrontierParameter]
    have hgRadius : costaPhysicalHolePolarTraceRadius radius (fun _ => _R)
        (unitParam t ht, zero) = radius t := by
      change radius (costaPhysicalHolePolarTraceAngle (unitParam t ht, zero)) +
        zero.1 * _ = radius t
      rw [hgAngle]
      simp [zero]
    rw [hbRadius, hgRadius, hradiusEq]
    rw [hbAngle, hgAngle]
  let front : unitInterval → ℝ := fun s =>
    radius (costaPhysicalHolePolarTraceAngle (s, zero)) *
        costaPhysicalHoleCarrierPolarRadialFlux hHM ε hε α u v
          (q (s, zero)) (costaPhysicalHolePolarTraceAngle (s, zero)) -
      deriv radius (costaPhysicalHolePolarTraceAngle (s, zero)) *
        costaPhysicalHoleCarrierPolarAngularFlux hHM ε hε α u v
          (q (s, zero)) (costaPhysicalHolePolarTraceAngle (s, zero))
  let boundaryIntegrand : ℝ → ℝ := fun t =>
    deriv radiusBoundary t *
        costaPhysicalHoleCarrierPolarAngularFlux hHM ε hε α u v
          (qBoundary (costaPhysicalHolePolarFrontierParameter t)) t -
      radiusBoundary t *
        costaPhysicalHoleCarrierPolarRadialFlux hHM ε hε α u v
          (qBoundary (costaPhysicalHolePolarFrontierParameter t)) t
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc 0 (2 * Real.pi)) :
      boundaryIntegrand t = -front (unitParam t ht) := by
    have hqeq := hfrontierPoint t ht
    dsimp [boundaryIntegrand, front]
    rw [hradiusEq, hqeq, hangleParam t ht]
    ring_nf
  have hboundaryAsUnit :
      (∫ t in Set.Ioc 0 (2 * Real.pi), boundaryIntegrand t) =
        -((2 * Real.pi) * (∫ s : unitInterval, front s)) := by
    have hIoc :
        (∫ t in Set.Ioc 0 (2 * Real.pi), boundaryIntegrand t) =
          ∫ t in (0 : ℝ)..(2 * Real.pi), boundaryIntegrand t :=
      (intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)).symm
    have hAffine := costaArticle_unitInterval_affineIntegral_eq_intervalIntegral
      (0 : ℝ) (2 * Real.pi) boundaryIntegrand
    calc
      _ = ∫ t in (0 : ℝ)..(2 * Real.pi), boundaryIntegrand t := hIoc
      _ = (2 * Real.pi) * (∫ s : unitInterval,
            boundaryIntegrand (2 * Real.pi * s.1)) := by
          dsimp [boundaryIntegrand] at hAffine ⊢
          simpa [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using hAffine.symm
      _ = (2 * Real.pi) * (∫ s : unitInterval, -front s) := by
          congr 1
          apply integral_congr_ae
          filter_upwards with s
          have ht : 2 * Real.pi * s.1 ∈ Set.Icc 0 (2 * Real.pi) := by
            constructor
            · exact mul_nonneg (by positivity) s.2.1
            · nlinarith [s.2.2, Real.pi_pos]
          simpa [unitParam, ht] using hpoint (2 * Real.pi * s.1) ht
      _ = -((2 * Real.pi) * (∫ s : unitInterval, front s)) := by
          rw [integral_neg]
          ring
  have hboundaryPairing :
      (∫ b,
          costaWeightedSourceBoundaryFlatNormalReading hHM ε hε α u b *
            costaWeightedSourceBoundaryValue hHM ε hε α v b ∂
              costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas) =
        ∫ t in Set.Ioc 0 (2 * Real.pi), boundaryIntegrand t := by
    simpa [boundaryIntegrand, hεatlas] using hboundaryFlux
  calc
    _ = -((2 * Real.pi) * (∫ s : unitInterval, front s)) := harea
    _ = ∫ t in Set.Ioc 0 (2 * Real.pi), boundaryIntegrand t :=
      hboundaryAsUnit.symm
    _ = _ := hboundaryPairing.symm

end SteklovLean.Costa
