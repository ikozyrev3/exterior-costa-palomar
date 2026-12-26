module

public import SteklovLean.Costa.PhysicalHolePolarClosedTrace

@[expose] public section

/-! A continuous closed-carrier extension of the actual polar bulk density.
The positive part of the interpolated annulus is identified with the open
physical-hole lift, so the extension agrees there with the article's pointwise
`LaplacianParts` expression. -/
noncomputable section
set_option maxHeartbeats 5000000
namespace SteklovLean.Costa

open Set
open scoped ContDiff Topology NNReal

/-- The coordinate gradient pairing plus the weighted-source Laplacian,
evaluated on the actual closed physical-hole carrier. -/
def costaPhysicalHoleCarrierPolarGreenBulkDensity
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε) : ℝ :=
  u.val.2.1 q 1 * v.val.2.1 q 1 +
    u.val.2.1 q Complex.I * v.val.2.1 q Complex.I +
    costaPhysicalHoleWeightedSourceValue hHM ε hε α v q *
      costaPhysicalHoleHolderTargetToContinuous hHM ε hε α
        (costaWeightedHoleLaplacian hHM ε hε α u) q

theorem costaPhysicalHoleCarrierPolarGreenBulkDensity_continuous
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    Continuous (costaPhysicalHoleCarrierPolarGreenBulkDensity
      hHM ε hε α u v) := by
  have hu : Continuous (u.val.2.1) := u.val.2.1.continuous
  have hv : Continuous (v.val.2.1) := v.val.2.1.continuous
  have hu1 : Continuous (fun q : CostaPhysicalHoleCarrier ε => u.val.2.1 q 1) :=
    hu.clm_apply continuous_const
  have hv1 : Continuous (fun q : CostaPhysicalHoleCarrier ε => v.val.2.1 q 1) :=
    hv.clm_apply continuous_const
  have huI : Continuous (fun q : CostaPhysicalHoleCarrier ε =>
      u.val.2.1 q Complex.I) := hu.clm_apply continuous_const
  have hvI : Continuous (fun q : CostaPhysicalHoleCarrier ε =>
      v.val.2.1 q Complex.I) := hv.clm_apply continuous_const
  have hsource : Continuous
      (costaPhysicalHoleWeightedSourceValue hHM ε hε α v) :=
    (costaPhysicalHoleWeightedSourceValue hHM ε hε α v).continuous
  have hlap : Continuous
      (costaPhysicalHoleHolderTargetToContinuous hHM ε hε α
        (costaWeightedHoleLaplacian hHM ε hε α u)) :=
    (costaPhysicalHoleHolderTargetToContinuous hHM ε hε α
      (costaWeightedHoleLaplacian hHM ε hε α u)).continuous
  change Continuous (fun q : CostaPhysicalHoleCarrier ε =>
    u.val.2.1 q 1 * v.val.2.1 q 1 +
      u.val.2.1 q Complex.I * v.val.2.1 q Complex.I +
      costaPhysicalHoleWeightedSourceValue hHM ε hε α v q *
        costaPhysicalHoleHolderTargetToContinuous hHM ε hε α
          (costaWeightedHoleLaplacian hHM ε hε α u) q)
  exact ((hu1.mul hv1).add (huI.mul hvI)).add (hsource.mul hlap)

/-- The actual bulk density extends continuously across the physical frontier
on the closed local polar annulus. At positive interpolation parameter, the
extension equals the open polar divergence from the source's actual jets. -/
theorem costaPhysicalHolePolarGreen_closedAnnulusBulkDensityExtension
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ R ε₀ : ℝ, 0 < R ∧ 0 < ε₀ ∧ R ≤ 1 / 4 ∧
      ∀ (ε : ℝ) (hε : 0 < ε), ε < ε₀ →
        ∀ (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α),
          ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
            (∀ θ, radius (θ + 2 * Real.pi) = radius θ) ∧
            (∀ θ : ℝ,
              radius θ ∈ Set.Ioo 0 costaEuclideanPositionSqRadialRadius ∧
              ‖costaEuclideanCover
                (omega + radius θ • costaPolarUnitDirection θ)‖ = ε) ∧
            (∀ θ, radius θ < R / 2) ∧
            (∀ θ, radius θ < 3 * ε / Real.pi) ∧
            (∀ θ r, r ∈ Set.Ioo 0 R → radius θ < r →
              omega + r • costaPolarUnitDirection θ ∈
                costaPhysicalHoleInteriorLift ε) ∧
            ∃ q : unitInterval × unitInterval → CostaPhysicalHoleCarrier ε,
              Continuous q ∧
              (∀ p, (q p).val = costaTorusProjection
                (omega + costaPhysicalHolePolarTraceRadius radius (fun _ => R) p •
                  costaPolarUnitDirection (costaPhysicalHolePolarTraceAngle p))) ∧
              (∀ p, 0 < p.2.1 →
                (q p).val ∈ interior (costaPhysicalHoleDomain ε)) ∧
              Continuous (fun p => costaPhysicalHoleCarrierPolarRadialFlux
                hHM ε hε α u v (q p) (costaPhysicalHolePolarTraceAngle p)) ∧
              Continuous (fun p => costaPhysicalHoleCarrierPolarAngularFlux
                hHM ε hε α u v (q p) (costaPhysicalHolePolarTraceAngle p)) ∧
              (∀ p, 0 < p.2.1 →
                costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
                    (costaPhysicalHolePolarTraceAngle p,
                      costaPhysicalHolePolarTraceRadius radius (fun _ => R) p) =
                  costaPhysicalHoleCarrierPolarRadialFlux
                    hHM ε hε α u v (q p) (costaPhysicalHolePolarTraceAngle p)) ∧
              (∀ p, 0 < p.2.1 →
                costaPhysicalHolePolarAngularFluxField hHM ε hε α u v
                    (costaPhysicalHolePolarTraceAngle p,
                      costaPhysicalHolePolarTraceRadius radius (fun _ => R) p) =
                  costaPhysicalHoleCarrierPolarAngularFlux
                    hHM ε hε α u v (q p) (costaPhysicalHolePolarTraceAngle p)) ∧
              (∀ t : unitInterval,
                (q (t, ⟨0, by norm_num⟩)).val ∈
                  frontier (costaPhysicalHoleDomain ε)) ∧
              Continuous (fun p =>
                costaPhysicalHolePolarTraceRadius radius (fun _ => R) p *
                  costaPhysicalHoleCarrierPolarGreenBulkDensity
                    hHM ε hε α u v (q p)) ∧
              (∀ p, 0 < p.2.1 →
                costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
                    (costaPhysicalHolePolarTraceAngle p,
                      costaPhysicalHolePolarTraceRadius radius (fun _ => R) p) +
                  costaPhysicalHolePolarTraceRadius radius (fun _ => R) p *
                    deriv (fun s : ℝ =>
                      costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
                        (costaPhysicalHolePolarTraceAngle p, s))
                      (costaPhysicalHolePolarTraceRadius radius (fun _ => R) p) +
                  deriv (fun t : ℝ =>
                    costaPhysicalHolePolarAngularFluxField hHM ε hε α u v
                      (t, costaPhysicalHolePolarTraceRadius radius (fun _ => R) p))
                    (costaPhysicalHolePolarTraceAngle p) =
                costaPhysicalHolePolarTraceRadius radius (fun _ => R) p *
                  costaPhysicalHoleCarrierPolarGreenBulkDensity
                    hHM ε hε α u v (q p)) := by
  obtain ⟨R, ε₀, hR, hε₀, hRquarter, htrace⟩ :=
    costaPhysicalHolePolarGreen_closedAnnulusFluxExtension hHM
  refine ⟨R, ε₀, hR, hε₀, hRquarter, ?_⟩
  intro ε hε hεsmall α u v
  obtain ⟨radius, hradius, hradiusPeriod, hprofile, hprofileOuter,
    hprofileScaleBound, hprofileInterior, q, hq, hqval,
    hqInterior, hPcont, hBcont, hPagree, hBagree, hfrontier⟩ :=
    htrace ε hε hεsmall α u v
  let angle := costaPhysicalHolePolarTraceAngle
  let radial := costaPhysicalHolePolarTraceRadius radius (fun _ => R)
  have hangle : Continuous angle := by
    dsimp [angle, costaPhysicalHolePolarTraceAngle]
    exact continuous_const.mul
      (continuous_subtype_val.comp continuous_fst)
  have hradiusCont : Continuous radius := hradius.continuous
  have hradialCont : Continuous radial := by
    dsimp [radial, costaPhysicalHolePolarTraceRadius]
    exact (hradiusCont.comp hangle).add
      ((continuous_subtype_val.comp continuous_snd).mul
        (continuous_const.sub (hradiusCont.comp hangle)))
  have hbulkCont : Continuous (fun p : unitInterval × unitInterval =>
      radial p * costaPhysicalHoleCarrierPolarGreenBulkDensity
        hHM ε hε α u v (q p)) := by
    exact hradialCont.mul
      ((costaPhysicalHoleCarrierPolarGreenBulkDensity_continuous
        hHM ε hε α u v).comp hq)
  have hbulkAgree (p : unitInterval × unitInterval) (hs : 0 < p.2.1) :
      costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
          (angle p, radial p) +
        radial p * deriv (fun s : ℝ =>
          costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
            (angle p, s)) (radial p) +
        deriv (fun t : ℝ =>
          costaPhysicalHolePolarAngularFluxField hHM ε hε α u v
            (t, radial p)) (angle p) =
      radial p * costaPhysicalHoleCarrierPolarGreenBulkDensity
        hHM ε hε α u v (q p) := by
    let z : ℂ := omega + radial p • costaPolarUnitDirection (angle p)
    have hprojection : costaTorusProjection z = (q p).val := by
      dsimp [z, radial, angle, costaPhysicalHolePolarTraceRadius,
        costaPhysicalHolePolarTraceAngle]
      exact (hqval p).symm
    have hz : z ∈ costaPhysicalHoleInteriorLift ε := by
      change costaTorusProjection z ∈ interior (costaPhysicalHoleDomain ε)
      rw [hprojection]
      exact hqInterior p hs
    let qInterior : costaPhysicalHoleInteriorLift ε := ⟨z, hz⟩
    have hread : costaPhysicalHoleInteriorReading ε qInterior = q p := by
      apply Subtype.ext
      exact hprojection
    have harticle := costaPhysicalHolePolarGreen_bulkIdentity_eq_article
      hHM ε hε α u v (radial p) (angle p) hz
    change
      costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
          (angle p, radial p) +
        radial p * deriv (fun s : ℝ =>
          costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
            (angle p, s)) (radial p) +
        deriv (fun t : ℝ =>
          costaPhysicalHolePolarAngularFluxField hHM ε hε α u v
            (t, radial p)) (angle p) = _
      at harticle
    rw [harticle]
    rw [← hread]
    rfl
  refine ⟨radius, hradius, hradiusPeriod, hprofile, hprofileOuter,
    hprofileScaleBound, hprofileInterior,
    q, hq, ?_, hqInterior, hPcont, hBcont, hPagree, hBagree, hfrontier,
    ?_, ?_⟩
  · intro p
    exact hqval p
  · simpa only [radial] using hbulkCont
  · intro p hs
    simpa only [angle, radial] using hbulkAgree p hs

end SteklovLean.Costa
