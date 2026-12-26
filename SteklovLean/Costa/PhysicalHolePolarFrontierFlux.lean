module

public import SteklovLean.Costa.PhysicalHolePolarClosedTrace
public import SteklovLean.Costa.PolarBoundaryFlux

@[expose] public section

/-! Identify the inner polar flux trace with the actual flat normal flux on the
Costa physical-hole frontier. -/
noncomputable section
set_option maxHeartbeats 5000000
namespace SteklovLean.Costa

open MeasureTheory Set
open scoped ContDiff Topology NNReal

def costaPhysicalHolePolarFrontierParameter
    (t : ℝ) : unitInterval × unitInterval :=
  (⟨min 1 (max 0 (t / (2 * Real.pi))), by
      constructor
      · exact le_min (by norm_num) (le_max_left _ _)
      · exact min_le_left _ _⟩,
    ⟨0, by norm_num⟩)

theorem costaPhysicalHolePolarFrontierParameter_angle
    (t : ℝ) (ht : t ∈ Set.Ioc 0 (2 * Real.pi)) :
    costaPhysicalHolePolarTraceAngle
      (costaPhysicalHolePolarFrontierParameter t) = t := by
  have ht0 : 0 ≤ t / (2 * Real.pi) := div_nonneg ht.1.le (by positivity)
  have ht1 : t / (2 * Real.pi) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).2
    simpa using ht.2
  simp [costaPhysicalHolePolarFrontierParameter,
    costaPhysicalHolePolarTraceAngle, max_eq_right ht0, min_eq_right ht1]
  field_simp

/-- The inner edge term of the polar divergence balance is exactly the actual
flat normal flux integral on the physical-hole frontier. The carrier trace is
continuous on the closed annulus, and the frontier radius is identified with
the independently constructed boundary radius by the actual immersion level.
-/
theorem costaPhysicalHolePolarGreen_frontierFluxIntegral
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, ∃ hε₀atlas : ε₀ ≤ costaBoundaryAtlasRadius hHM,
      0 < ε₀ ∧
      ∃ R : ℝ, 0 < R ∧
        ∀ (ε : ℝ) (hε : 0 < ε) (hεsmall : ε < ε₀)
          (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α),
          let hεatlas : ε < costaBoundaryAtlasRadius hHM :=
            hεsmall.trans_le hε₀atlas
          ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
            (∀ θ : ℝ, radius (θ + 2 * Real.pi) = radius θ) ∧
            (∀ θ : ℝ,
              radius θ ∈ Set.Ioo 0 costaEuclideanPositionSqRadialRadius ∧
              ‖costaEuclideanCover
                (omega + radius θ • costaPolarUnitDirection θ)‖ = ε) ∧
            ∃ e : AddCircle (2 * Real.pi) ≃ₜ CostaPhysicalHoleBoundary ε,
              (∀ t : ℝ, t ∈ Set.Ico 0 (2 * Real.pi) →
                (e (t : AddCircle (2 * Real.pi))).val =
                  costaTorusProjection
                    (omega + radius t • costaPolarUnitDirection t)) ∧
              ∃ q : unitInterval × unitInterval → CostaPhysicalHoleCarrier ε,
                Continuous q ∧
                (∀ p, (q p).val = costaTorusProjection
                  (omega + costaPhysicalHolePolarTraceRadius radius (fun _ => R) p •
                    costaPolarUnitDirection
                      (costaPhysicalHolePolarTraceAngle p))) ∧
                (∀ t : unitInterval,
                  (q (t, ⟨0, by norm_num⟩)).val ∈
                    frontier (costaPhysicalHoleDomain ε)) ∧
                (∫ b,
                    costaWeightedSourceBoundaryFlatNormalReading
                        hHM ε hε α u b *
                      costaWeightedSourceBoundaryValue hHM ε hε α v b ∂
                        costaPhysicalHoleBoundaryRiemannianMeasure
                          hHM ε hε hεatlas) =
                  ∫ t in Set.Ioc 0 (2 * Real.pi),
                    deriv radius t *
                        costaPhysicalHoleCarrierPolarAngularFlux hHM ε hε α u v
                          (q (costaPhysicalHolePolarFrontierParameter t)) t -
                      radius t *
                        costaPhysicalHoleCarrierPolarRadialFlux hHM ε hε α u v
                          (q (costaPhysicalHolePolarFrontierParameter t)) t
                    ∂volume := by
  obtain ⟨ε₀boundary, hε₀boundaryAtlas, hε₀boundary,
    _hε₀normal, hboundary⟩ :=
    costaPhysicalHoleBoundary_globalPolarRadius_flatFlux_integral hHM
  obtain ⟨R, ε₀trace, hR, hε₀trace, _hRquarter, htrace⟩ :=
    costaPhysicalHolePolarGreen_closedAnnulusFluxExtension hHM
  let ε₀ := min ε₀boundary ε₀trace
  have hε₀ : 0 < ε₀ := lt_min hε₀boundary hε₀trace
  have hε₀atlas : ε₀ ≤ costaBoundaryAtlasRadius hHM :=
    (min_le_left _ _).trans hε₀boundaryAtlas
  refine ⟨ε₀, hε₀atlas, hε₀, R, hR, ?_⟩
  intro ε hε hεsmall α u v
  have hεboundary : ε < ε₀boundary := hεsmall.trans_le (min_le_left _ _)
  have hεtrace : ε < ε₀trace := hεsmall.trans_le (min_le_right _ _)
  let hεatlas : ε < costaBoundaryAtlasRadius hHM := hεsmall.trans_le hε₀atlas
  obtain ⟨radiusTrace, hradiusTrace, hperiodTrace, hlevelTrace,
    _hprofileOuter, _hprofileScaleBound, _hprofileInterior,
    q, hq, hqval, _hqInterior, _hPcont, _hBcont, _hPagree, _hBagree,
    hfrontier⟩ :=
    htrace ε hε hεtrace α u v
  obtain ⟨radius, hradius, hperiod, hlevel, e, heval, hboundaryFlux⟩ :=
    hboundary ε hε hεboundary α u v
  have hradiusEq : radiusTrace = radius :=
    costaPhysicalHolePolarRadius_eq_of_actualLevel ε radiusTrace radius
      hlevelTrace hlevel
  let z : ℝ → ℂ := fun t =>
    omega + radius t • costaPolarUnitDirection t
  have hpoint (t : ℝ) (ht : t ∈ Set.Ioc 0 (2 * Real.pi)) :
      costaWeightedSourceBoundaryGradient hHM ε hε α u
          (e (t : AddCircle (2 * Real.pi))) (Complex.I * deriv z t) *
        costaWeightedSourceBoundaryValue hHM ε hε α v
          (e (t : AddCircle (2 * Real.pi))) =
      deriv radius t *
          costaPhysicalHoleCarrierPolarAngularFlux hHM ε hε α u v
            (q (costaPhysicalHolePolarFrontierParameter t)) t -
        radius t *
          costaPhysicalHoleCarrierPolarRadialFlux hHM ε hε α u v
            (q (costaPhysicalHolePolarFrontierParameter t)) t := by
    let p := costaPhysicalHolePolarFrontierParameter t
    have hpangle : costaPhysicalHolePolarTraceAngle p = t :=
      costaPhysicalHolePolarFrontierParameter_angle t ht
    have hpfront : (q p).val ∈ frontier (costaPhysicalHoleDomain ε) := by
      simpa [p, costaPhysicalHolePolarFrontierParameter] using hfrontier p.1
    let b : CostaPhysicalHoleBoundary ε := ⟨(q p).val, hpfront⟩
    have hqvalue : costaPhysicalBoundaryToHole ε b = q p := by
      apply Subtype.ext
      rfl
    have heqb : e (t : AddCircle (2 * Real.pi)) = b := by
      apply Subtype.ext
      change (e (t : AddCircle (2 * Real.pi))).val = (q p).val
      calc
        (e (t : AddCircle (2 * Real.pi))).val =
            costaTorusProjection (omega + radius t • costaPolarUnitDirection t) := by
          rcases lt_or_eq_of_le ht.2 with htlt | hteq
          · exact heval t ⟨ht.1.le, htlt⟩
          ·
            have hperiodCircle :
                ((2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) = 0 :=
              AddCircle.coe_period (2 * Real.pi)
            have hcircle : (t : AddCircle (2 * Real.pi)) = 0 := by
              calc
                (t : AddCircle (2 * Real.pi)) =
                    ((2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) :=
                  congrArg (fun x : ℝ => (x : AddCircle (2 * Real.pi))) hteq
                _ = 0 := hperiodCircle
            have hradiusPeriod : radius (2 * Real.pi) = radius 0 := by
              simpa using hperiod 0
            have hdirectionPeriod :
                costaPolarUnitDirection (2 * Real.pi) =
                  costaPolarUnitDirection 0 := by
              simpa using costaPolarUnitDirection_period 0
            have hprofilePeriod :
                costaTorusProjection (omega + radius 0 • costaPolarUnitDirection 0) =
                  costaTorusProjection
                    (omega + radius t • costaPolarUnitDirection t) := by
              rw [congrArg radius hteq,
                congrArg costaPolarUnitDirection hteq,
                hradiusPeriod, hdirectionPeriod]
            calc
              (e (t : AddCircle (2 * Real.pi))).val =
                  (e (0 : AddCircle (2 * Real.pi))).val := by
                rw [hcircle]
              _ = costaTorusProjection
                    (omega + radius 0 • costaPolarUnitDirection 0) :=
                heval 0 ⟨by norm_num, by positivity⟩
              _ = costaTorusProjection
                    (omega + radius t • costaPolarUnitDirection t) := hprofilePeriod
        _ = costaTorusProjection
              (omega + radiusTrace t • costaPolarUnitDirection t) := by
          rw [← hradiusEq]
        _ = (q p).val := by
          symm
          have hradialZero :
              costaPhysicalHolePolarTraceRadius radiusTrace (fun _ => R) p =
                radiusTrace t := by
            dsimp [costaPhysicalHolePolarTraceRadius]
            rw [hpangle]
            simp [p, costaPhysicalHolePolarFrontierParameter]
          have hq' := hqval p
          rw [hradialZero] at hq'
          rw [hpangle] at hq'
          exact hq'
        _ = b.val := rfl
    let er := costaPolarUnitDirection t
    let etheta := (Complex.I : ℂ) * er
    have hderiv := costaPolarRadialLift_deriv radius hradius t
    have hrot : (Complex.I : ℂ) * deriv z t =
        (-(radius t)) • er + (deriv radius t) • etheta := by
      rw [show z = fun s : ℝ =>
        omega + radius s • costaPolarUnitDirection s by rfl, hderiv]
      simp only [Complex.real_smul]
      have hI2 : (Complex.I : ℂ) * ((Complex.I : ℂ) * er) = -er := by
        rw [← mul_assoc, Complex.I_mul_I]
        simp
      calc
        Complex.I *
            (↑(deriv radius t) * costaPolarUnitDirection t +
              ↑(radius t) * (Complex.I * costaPolarUnitDirection t)) =
            ↑(deriv radius t) * (Complex.I * er) +
              ↑(radius t) * (Complex.I * (Complex.I * er)) := by ring
        _ = ↑(deriv radius t) * (Complex.I * er) + ↑(radius t) * (-er) := by
          rw [hI2]
        _ = (-(radius t)) • er + (deriv radius t) • etheta := by
          simp [etheta, Complex.real_smul]
          ring
    have hgrad : u.val.2.1 (q p) (Complex.I * deriv z t) =
        deriv radius t * u.val.2.1 (q p) etheta -
          radius t * u.val.2.1 (q p) er := by
      rw [hrot]
      simp only [map_add, map_smul, smul_eq_mul]
      ring
    have hboundaryGradient :
        costaWeightedSourceBoundaryGradient hHM ε hε α u b =
          u.val.2.1 (q p) := by
      change u.val.2.1 (costaPhysicalBoundaryToHole ε b) = _
      rw [hqvalue]
    have hboundaryValue :
        costaWeightedSourceBoundaryValue hHM ε hε α v b =
          costaPhysicalHoleWeightedSourceValue hHM ε hε α v (q p) := by
      change localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
          v.val.1 (costaPhysicalBoundaryToHole ε b) = _
      rw [hqvalue]
      rfl
    rw [heqb, hboundaryGradient, hboundaryValue]
    dsimp [costaPhysicalHoleCarrierPolarAngularFlux,
      costaPhysicalHoleCarrierPolarRadialFlux, etheta, er]
    dsimp [p]
    have hgrad' :
        u.val.2.1 (q (costaPhysicalHolePolarFrontierParameter t))
            (Complex.I * deriv z t) =
          deriv radius t * u.val.2.1
              (q (costaPhysicalHolePolarFrontierParameter t))
              (Complex.I * costaPolarUnitDirection t) -
            radius t * u.val.2.1
              (q (costaPhysicalHolePolarFrontierParameter t))
              (costaPolarUnitDirection t) := by
      simpa [p, etheta, er] using hgrad
    rw [hgrad']
    ring
  refine ⟨radius, hradius, hperiod, hlevel, e, heval, q, hq, ?_, ?_, ?_⟩
  · intro p
    rw [hqval p]
    congr 1
    rw [hradiusEq]
  · exact hfrontier
  · calc
      (∫ b,
          costaWeightedSourceBoundaryFlatNormalReading hHM ε hε α u b *
            costaWeightedSourceBoundaryValue hHM ε hε α v b ∂
              costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas) =
          ∫ t in Set.Ioc 0 (2 * Real.pi),
            costaWeightedSourceBoundaryGradient hHM ε hε α u
                (e (t : AddCircle (2 * Real.pi))) (Complex.I * deriv z t) *
              costaWeightedSourceBoundaryValue hHM ε hε α v
                (e (t : AddCircle (2 * Real.pi))) ∂volume := hboundaryFlux
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc]
          with t ht
        exact hpoint t ht

end SteklovLean.Costa
