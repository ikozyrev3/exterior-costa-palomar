module

public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.Costa.PolarBoundaryConormal
public import SteklovLean.Costa.PolarBoundaryMeasure

@[expose] public section

/-! The normal flux of an actual Costa weighted source on the physical hole,
integrated with its canonical boundary measure, is the full-period polar
flux of the same source. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace SteklovLean.Costa

open MeasureTheory Set
open scoped ContDiff Manifold Topology NNReal

/-- Two polar radii in the common radial chart that lie on the same actual
Costa immersion level must agree, by strict radial growth of the genuine
immersion. -/
lemma costaPhysicalHolePolarRadius_eq_of_actualLevel
    (ε : ℝ) (ρ σ : ℝ → ℝ)
    (hρ : ∀ θ : ℝ,
      ρ θ ∈ Ioo 0 costaEuclideanPositionSqRadialRadius ∧
      ‖costaEuclideanCover
        (omega + ρ θ • costaPolarUnitDirection θ)‖ = ε)
    (hσ : ∀ θ : ℝ,
      σ θ ∈ Ioo 0 costaEuclideanPositionSqRadialRadius ∧
      ‖costaEuclideanCover
        (omega + σ θ • costaPolarUnitDirection θ)‖ = ε) :
    ρ = σ := by
  funext θ
  have hdirection := costaPolarUnitDirection_norm θ
  apply le_antisymm
  · by_contra hnot
    have hlt : σ θ < ρ θ := lt_of_not_ge hnot
    have hmono := costaEuclideanPosition_radial_strictMonoOn
      (costaPolarUnitDirection θ) hdirection (hσ θ).1 (hρ θ).1 hlt
    have hmono' := hmono
    change ‖costaEuclideanCover
        (omega + σ θ • costaPolarUnitDirection θ)‖ <
      ‖costaEuclideanCover
        (omega + ρ θ • costaPolarUnitDirection θ)‖ at hmono'
    rw [(hσ θ).2, (hρ θ).2] at hmono'
    exact (lt_irrefl ε) hmono'
  · by_contra hnot
    have hlt : ρ θ < σ θ := lt_of_not_ge hnot
    have hmono := costaEuclideanPosition_radial_strictMonoOn
      (costaPolarUnitDirection θ) hdirection (hρ θ).1 (hσ θ).1 hlt
    have hmono' := hmono
    change ‖costaEuclideanCover
        (omega + ρ θ • costaPolarUnitDirection θ)‖ <
      ‖costaEuclideanCover
        (omega + σ θ • costaPolarUnitDirection θ)‖ at hmono'
    rw [(hρ θ).2, (hσ θ).2] at hmono'
    exact (lt_irrefl ε) hmono'

/-- For every sufficiently small physical hole, the canonical Riemannian
boundary integral of the actual flat normal flux equals its full-period polar
integral. The polar radius is the actual immersion level radius, and the
normal is the outward normal of the genuine physical-hole frontier. -/
theorem costaPhysicalHoleBoundary_globalPolarRadius_flatFlux_integral
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, ∃ hε₀atlas : ε₀ ≤ costaBoundaryAtlasRadius hHM,
      0 < ε₀ ∧
      ε₀ ≤ costaBoundaryNormalRadius hHM ∧
      ∀ (ε : ℝ) (hε : 0 < ε) (hεsmall : ε < ε₀)
        (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α),
        let hεatlas : ε < costaBoundaryAtlasRadius hHM :=
          hεsmall.trans_le hε₀atlas
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          (∀ θ : ℝ, radius (θ + 2 * Real.pi) = radius θ) ∧
          (∀ θ : ℝ,
            radius θ ∈ Ioo 0 costaEuclideanPositionSqRadialRadius ∧
            ‖costaEuclideanCover
              (omega + radius θ • costaPolarUnitDirection θ)‖ = ε) ∧
          ∃ e : AddCircle (2 * Real.pi) ≃ₜ CostaPhysicalHoleBoundary ε,
            (∀ t : ℝ, t ∈ Ico 0 (2 * Real.pi) →
              (e (t : AddCircle (2 * Real.pi))).val =
                costaTorusProjection
                  (omega + radius t • costaPolarUnitDirection t)) ∧
            ∫ q,
                costaWeightedSourceBoundaryFlatNormalReading
                    hHM ε hε α u q *
                  costaWeightedSourceBoundaryValue hHM ε hε α v q ∂
                costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas =
              ∫ t in Ioc 0 (2 * Real.pi),
                costaWeightedSourceBoundaryGradient hHM ε hε α u
                    (e (t : AddCircle (2 * Real.pi)))
                    (Complex.I * deriv
                      (fun s => omega + radius s • costaPolarUnitDirection s) t) *
                  costaWeightedSourceBoundaryValue hHM ε hε α v
                    (e (t : AddCircle (2 * Real.pi))) ∂volume := by
  obtain ⟨εmeasure, hεmeasure, hεmeasureAtlas, hmeasure⟩ :=
    costaPhysicalHoleBoundary_globalPolarRadius_arclength_integral hHM
  obtain ⟨εnormal, hεnormalAtlas, hεnormal, hnormal⟩ :=
    costaPhysicalHoleBoundary_globalPolarRadius_outwardNormal_formula hHM
  obtain ⟨ρ, hρ, hρnormal, hregular⟩ :=
    costa_exists_weighted_boundary_Robin_C1_radius hHM
  let ε₀ := min (min εmeasure εnormal) ρ
  have hε₀ : 0 < ε₀ := lt_min (lt_min hεmeasure hεnormal) hρ
  have hε₀measure : ε₀ ≤ εmeasure :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hε₀normal : ε₀ ≤ εnormal :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hε₀ρ : ε₀ ≤ ρ := min_le_right _ _
  have hε₀atlas : ε₀ ≤ costaBoundaryAtlasRadius hHM :=
    hε₀measure.trans hεmeasureAtlas
  have hε₀normalRadius : ε₀ ≤ costaBoundaryNormalRadius hHM :=
    hε₀ρ.trans hρnormal
  refine ⟨ε₀, hε₀atlas, hε₀, hε₀normalRadius, ?_⟩
  intro ε hε hεsmall α u v
  let hεatlas : ε < costaBoundaryAtlasRadius hHM :=
    hεsmall.trans_le hε₀atlas
  have hεmeasureSmall : ε < εmeasure := hεsmall.trans_le hε₀measure
  have hεnormalSmall : ε < εnormal := hεsmall.trans_le hε₀normal
  have hερ : ε < ρ := hεsmall.trans_le hε₀ρ
  have hεnormal' : ε < costaBoundaryNormalRadius hHM :=
    hερ.trans_le hρnormal
  letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  letI := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  letI := costaBoundaryFlatContinuousRiemannianBundle hHM ε hε hεatlas
  let ν := costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas
  let f : CostaPhysicalHoleBoundary ε → ℝ := fun q =>
    costaWeightedSourceBoundaryFlatNormalReading hHM ε hε α u q *
      costaWeightedSourceBoundaryValue hHM ε hε α v q
  have hregular' := hregular ε hε hερ α u
  have hfcont : Continuous f := by
    change Continuous (fun q =>
      costaWeightedSourceBoundaryFlatNormalReading hHM ε hε α u q *
        costaWeightedSourceBoundaryValue hHM ε hε α v q)
    exact hregular'.1.continuous.mul
      (costaWeightedSourceBoundaryValue hHM ε hε α v).continuous
  have hνcompact : IsFiniteMeasureOnCompacts ν := by
    change IsFiniteMeasureOnCompacts
      (SteklovLean.riemannianMeasure (I := 𝓘(ℝ, ℝ))
        (M := CostaPhysicalHoleBoundary ε) (volume : Measure ℝ)
        costaPhysicalHoleBoundaryVolumeBasis)
    exact SteklovLean.isFiniteMeasureOnCompacts_riemannianMeasure
      (I := 𝓘(ℝ, ℝ)) (M := CostaPhysicalHoleBoundary ε)
      (volume : Measure ℝ) costaPhysicalHoleBoundaryVolumeBasis
  letI : IsFiniteMeasureOnCompacts ν := hνcompact
  have hf : Integrable f ν := integrableOn_univ.mp
    (hfcont.continuousOn.integrableOn_compact (μ := ν) isCompact_univ)
  obtain ⟨radiusM, hradiusM, hperiodM, hlevelM, e, heval, hchange⟩ :=
    hmeasure ε hε hεmeasureSmall hεatlas f hf
  obtain ⟨radiusN, hradiusN, hperiodN, hfrontN, hlevelN, hnormalN⟩ :=
    hnormal ε hε hεnormalSmall
  have hradiusEq : radiusM = radiusN :=
    costaPhysicalHolePolarRadius_eq_of_actualLevel ε radiusM radiusN
      hlevelM hlevelN
  let zM : ℝ → ℂ := fun t =>
    omega + radiusM t • costaPolarUnitDirection t
  let zN : ℝ → ℂ := fun t =>
    omega + radiusN t • costaPolarUnitDirection t
  have hzEq : zM = zN := by
    funext t
    simp [zM, zN, hradiusEq]
  have hderivEq : deriv zM = deriv zN := congrArg deriv hzEq
  let p : ℝ := 2 * Real.pi
  letI : Fact (0 < p) := ⟨by dsimp [p]; positivity⟩
  have hzmperiod : zM p = zM 0 := by
    dsimp [zM, p]
    rw [← zero_add (2 * Real.pi), hperiodM 0,
      costaPolarUnitDirection_period]
  have hevalIoc : ∀ t : ℝ, t ∈ Ioc 0 p →
      (e (t : AddCircle p)).val = costaTorusProjection (zM t) := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with htp | htp
    · apply heval t
      exact ⟨ht.1.le, by simpa [p] using htp⟩
    · subst t
      have hpzero : (p : AddCircle p) = 0 := AddCircle.coe_period p
      calc
        (e (p : AddCircle p)).val = (e (0 : AddCircle p)).val := by
          rw [hpzero]
        _ = costaTorusProjection (zM 0) :=
          heval 0 ⟨by norm_num, by positivity⟩
        _ = costaTorusProjection (zM p) := by
          exact congrArg costaTorusProjection hzmperiod.symm
  have hchange' :
      (∫ q, f q ∂ν) =
        ∫ t in Ioc 0 p,
          ‖deriv zM t‖ * f (e (t : AddCircle p)) ∂volume := by
    simpa [p, zM] using hchange
  have hpolarIntegrand : ∀ t : ℝ, t ∈ Ioc 0 p →
      ‖deriv zM t‖ * f (e (t : AddCircle p)) =
        costaWeightedSourceBoundaryGradient hHM ε hε α u
            (e (t : AddCircle p)) (Complex.I * deriv zM t) *
          costaWeightedSourceBoundaryValue hHM ε hε α v
            (e (t : AddCircle p)) := by
    intro t ht
    let qM : CostaPhysicalHoleBoundary ε := e (t : AddCircle p)
    let qN : CostaPhysicalHoleBoundary ε :=
      costaPhysicalHoleFrontierCurve ε zN hfrontN t
    have hq : qM = qN := by
      apply Subtype.ext
      change (e (t : AddCircle p)).val = costaTorusProjection (zN t)
      calc
        (e (t : AddCircle p)).val = costaTorusProjection (zM t) :=
          hevalIoc t ht
        _ = costaTorusProjection (zN t) :=
          congrArg costaTorusProjection (congrFun hzEq t)
    have hnormalAt : costaBoundaryFlatOutwardNormal ε qM =
        ‖deriv zM t‖⁻¹ • (Complex.I * deriv zM t) := by
      rw [hq, hderivEq]
      exact hnormalN t
    have hnormsq : ‖deriv zM t‖ ^ 2 =
        radiusM t ^ 2 + (deriv radiusM t) ^ 2 := by
      simpa [zM] using costaPolarRadialLift_deriv_norm_sq radiusM hradiusM t
    have hrpos : 0 < radiusM t := (hlevelM t).1.1
    have hnormsqpos : 0 < ‖deriv zM t‖ ^ 2 := by
      rw [hnormsq]
      positivity
    have hnormpos : 0 < ‖deriv zM t‖ := by
      nlinarith [norm_nonneg (deriv zM t)]
    have hgradient :
        costaWeightedSourceBoundaryGradient hHM ε hε α u qM
            (costaBoundaryFlatOutwardNormal ε qM) =
          ‖deriv zM t‖⁻¹ *
            costaWeightedSourceBoundaryGradient hHM ε hε α u qM
              (Complex.I * deriv zM t) := by
      rw [hnormalAt, map_smul, smul_eq_mul]
    change ‖deriv zM t‖ *
        (((costaWeightedSourceBoundaryGradient hHM ε hε α u qM)
          (costaBoundaryFlatOutwardNormal ε qM)) *
          costaWeightedSourceBoundaryValue hHM ε hε α v qM) =
      (costaWeightedSourceBoundaryGradient hHM ε hε α u qM
        (Complex.I * deriv zM t)) *
        costaWeightedSourceBoundaryValue hHM ε hε α v qM
    rw [hgradient]
    field_simp [hnormpos.ne']
  refine ⟨radiusM, hradiusM, hperiodM, hlevelM, e, ?_, ?_⟩
  · intro t ht
    simpa [zM] using heval t ht
  · calc
      (∫ q,
          costaWeightedSourceBoundaryFlatNormalReading hHM ε hε α u q *
            costaWeightedSourceBoundaryValue hHM ε hε α v q ∂ν) =
          ∫ q, f q ∂ν := rfl
      _ = ∫ t in Ioc 0 p,
            ‖deriv zM t‖ * f (e (t : AddCircle p)) ∂volume := hchange'
      _ = ∫ t in Ioc 0 p,
            costaWeightedSourceBoundaryGradient hHM ε hε α u
                (e (t : AddCircle p)) (Complex.I * deriv zM t) *
              costaWeightedSourceBoundaryValue hHM ε hε α v
                (e (t : AddCircle p)) ∂volume := by
          apply integral_congr_ae
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc]
            with t ht
          exact hpolarIntegrand t ht

end SteklovLean.Costa
