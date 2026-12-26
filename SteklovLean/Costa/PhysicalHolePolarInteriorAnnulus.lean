module

public import SteklovLean.Costa.PhysicalHolePolarCollarBalance

@[expose] public section

/-! The actual weighted-source divergence balance on a fixed annulus between
the local Costa chart and a circle contained strictly inside the square cell.
This extends the collar calculation into a full-period region where the
square-cell seams do not yet enter. -/
noncomputable section
set_option maxHeartbeats 5000000
namespace SteklovLean.Costa

open Filter MeasureTheory Set Metric
open scoped ContDiff Topology NNReal

/-- The source divergence integrates across the actual annulus from `R/2` to
radius `1/3`. The local frontier profile and the saddle sublevel separation
are explicit inputs, so this balance can be glued to the collar using exactly
the same geometric radius. -/
theorem costaPhysicalHolePolarGreen_innerDiskAnnulusBalance_of_profile
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (R δ ε : ℝ) (hRpos : 0 < R) (hRquarter : R ≤ 1 / 4)
    (hsmallScale : ∀ q : CostaParameterTorus,
      costaInvariantTorusSaddleScale q ≤ δ →
        q ∈ costaTorusProjection '' Metric.ball omega R)
    (hε : 0 < ε) (hεδ : ε < δ) (hεR : ε < Real.pi * R / 6)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (radius : ℝ → ℝ)
    (hprofileScaleBound : ∀ θ, radius θ < 3 * ε / Real.pi)
    (hprofileInterior : ∀ θ r, r ∈ Set.Ioo 0 R → radius θ < r →
      omega + r • costaPolarUnitDirection θ ∈
        costaPhysicalHoleInteriorLift ε) :
    (∀ θ (s : unitInterval),
      omega + (R / 2 + s.1 * (1 / 3 - R / 2)) •
        costaPolarUnitDirection θ ∈ costaPhysicalHoleInteriorLift ε) ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∫ r in (R / 2)..(1 / 3 : ℝ),
        costaPhysicalHolePolarRadialFluxField hHM ε hε α u v (θ, r) +
          r * (fderiv ℝ
            (costaPhysicalHolePolarRadialFluxField hHM ε hε α u v)
            (θ, r)) (0, 1) +
          (fderiv ℝ
            (costaPhysicalHolePolarAngularFluxField hHM ε hε α u v)
            (θ, r)) (1, 0)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (1 / 3 : ℝ) * costaPhysicalHolePolarRadialFluxField
            hHM ε hε α u v (θ, 1 / 3) -
          (R / 2) * costaPhysicalHolePolarRadialFluxField
            hHM ε hε α u v (θ, R / 2) := by
  let Rtrace := R
  have hRleTrace : R ≤ Rtrace := le_rfl
  have hεδ' : ε < δ := hεδ
  have hεR' : ε < Real.pi * R / 6 := hεR
  have hr₀ : 0 < R / 2 := by positivity
  have hr₀lt : R / 2 < 1 / 3 := by
    have h := hRquarter
    norm_num at h ⊢
    linarith
  let ρ : ℝ → ℝ := fun _ => R / 2
  let σ : ℝ → ℝ := fun _ => (1 / 3 : ℝ)
  let Rρ : ℝ → ℝ := fun _ => 0
  let Sσ : ℝ → ℝ := fun _ => 0
  let P : ℝ × ℝ → ℝ :=
    costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
  let B : ℝ × ℝ → ℝ :=
    costaPhysicalHolePolarAngularFluxField hHM ε hε α u v
  have hρ : ∀ θ, HasDerivAt ρ (Rρ θ) θ := by
    intro θ
    simpa [ρ, Rρ] using (hasDerivAt_const θ (R / 2))
  have hσ : ∀ θ, HasDerivAt σ (Sσ θ) θ := by
    intro θ
    simpa [σ, Sσ] using (hasDerivAt_const θ (1 / 3 : ℝ))
  have hRρ : Continuous Rρ := continuous_const
  have hSσ : Continuous Sσ := continuous_const
  have hρnonneg : ∀ θ, 0 ≤ ρ θ := fun _ => hr₀.le
  have hρleσ : ∀ θ, ρ θ ≤ σ θ := fun _ => hr₀lt.le
  have hDomain : ∀ θ (s : unitInterval),
      omega + (ρ θ + s.1 * (σ θ - ρ θ)) • costaPolarUnitDirection θ ∈
        costaPhysicalHoleInteriorLift ε := by
    intro θ s
    let r := ρ θ + s.1 * (σ θ - ρ θ)
    let z : ℂ := r • costaPolarUnitDirection θ
    have hrLower : R / 2 ≤ r := by
      dsimp [r, ρ, σ]
      have hwidth : 0 ≤ (1 / 3 : ℝ) - R / 2 := sub_nonneg.mpr hr₀lt.le
      nlinarith [s.2.1]
    have hrUpper : r ≤ (1 / 3 : ℝ) := by
      dsimp [r, ρ, σ]
      have hwidth : 0 ≤ (1 / 3 : ℝ) - R / 2 := sub_nonneg.mpr hr₀lt.le
      nlinarith [s.2.2]
    have hrpos : 0 < r := lt_of_lt_of_le hr₀ hrLower
    by_cases hlocal : r < R
    · have hrLocal : r ∈ Set.Ioo 0 Rtrace :=
        ⟨hrpos, lt_of_lt_of_le hlocal hRleTrace⟩
      have hprofileUpper : 3 * ε / Real.pi < R / 2 := by
        apply (div_lt_iff₀ Real.pi_pos).2
        nlinarith [hεR]
      have hprofileLt : radius θ < r :=
        lt_trans (hprofileScaleBound θ)
          (lt_of_lt_of_le hprofileUpper hrLower)
      exact hprofileInterior θ r hrLocal hprofileLt
    · have hRle : R ≤ r := le_of_not_gt hlocal
      have hzNorm : ‖z‖ = r := by
        have hrnorm : ‖(r : ℂ)‖ = r := by
          simp [Real.norm_eq_abs, abs_of_nonneg hrpos.le]
        calc
          ‖z‖ = ‖(r : ℂ) * costaPolarUnitDirection θ‖ := by
            simp [z, Complex.real_smul]
          _ = ‖(r : ℂ)‖ * ‖costaPolarUnitDirection θ‖ := norm_mul _ _
          _ = r := by
            rw [hrnorm, costaPolarUnitDirection_norm, mul_one]
      have hzCell : z ∈ costaPlaneFundamentalCell (-(1 / 2 : ℝ)) := by
        rw [costaPlaneFundamentalCell_mem]
        have hre : |z.re| ≤ r := by
          exact (Complex.abs_re_le_norm z).trans_eq hzNorm
        have him : |z.im| ≤ r := by
          exact (Complex.abs_im_le_norm z).trans_eq hzNorm
        constructor <;> constructor
        · have := (abs_le.mp hre).1
          linarith [hrUpper]
        · have := (abs_le.mp hre).2
          linarith [hrUpper]
        · have := (abs_le.mp him).1
          linarith [hrUpper]
        · have := (abs_le.mp him).2
          linarith [hrUpper]
      have hgap : δ < costaInvariantTorusSaddleScale
          (costaTorusProjection (z + omega)) := by
        by_contra hnot
        have hsmall : costaInvariantTorusSaddleScale
            (costaTorusProjection (z + omega)) ≤ δ := le_of_not_gt hnot
        exact (costa_saddleCenteredCell_projection_avoids_image_ball
          R hRpos (by linarith [hRquarter]) z hzCell
            (by rw [hzNorm]; exact hRle))
          (hsmallScale _ hsmall)
      have hscaleStrict : ε < costaInvariantTorusSaddleScale
          (costaTorusProjection (z + omega)) := lt_trans hεδ hgap
      have hUopen : IsOpen {q : CostaParameterTorus |
          ε < costaInvariantTorusSaddleScale q} :=
        isOpen_lt continuous_const costaInvariantTorusSaddleScale_continuous
      have hUsubset : {q : CostaParameterTorus |
          ε < costaInvariantTorusSaddleScale q} ⊆ costaPhysicalHoleDomain ε := by
        intro q hq
        change ε < costaInvariantTorusSaddleScale q at hq
        exact hq.le
      have hUinterior : {q : CostaParameterTorus |
          ε < costaInvariantTorusSaddleScale q} ⊆
            interior (costaPhysicalHoleDomain ε) :=
        hUopen.subset_interior_iff.mpr hUsubset
      change costaTorusProjection (omega + z) ∈
        interior (costaPhysicalHoleDomain ε)
      apply hUinterior
      change ε < costaInvariantTorusSaddleScale
        (costaTorusProjection (omega + z))
      rw [add_comm]
      exact hscaleStrict
  have hbalance := costaPhysicalHolePolarGreen_annulusDivergenceBoundaryFlux
    hHM ε hε α u v 0 (2 * Real.pi) ρ Rρ σ Sσ
    hρnonneg hρleσ hρ hσ hRρ hSσ hDomain
  have hdirperiod : costaPolarUnitDirection (2 * Real.pi) =
      costaPolarUnitDirection 0 := by
    simp [costaPolarUnitDirection]
  have hBperiod (r : ℝ) : B (2 * Real.pi, r) = B (0, r) := by
    dsimp [B, costaPhysicalHolePolarAngularFluxField]
    rw [hdirperiod]
  have hcut : (∫ r in (R / 2)..(1 / 3 : ℝ), B (2 * Real.pi, r)) =
      ∫ r in (R / 2)..(1 / 3 : ℝ), B (0, r) := by
    apply intervalIntegral.integral_congr
    intro r hr
    exact hBperiod r
  have hside : (∫ r in ρ (2 * Real.pi)..σ (2 * Real.pi),
        B (2 * Real.pi, r)) - ∫ r in ρ 0..σ 0, B (0, r) = 0 := by
    have hcut' : (∫ r in ρ (2 * Real.pi)..σ (2 * Real.pi),
          B (2 * Real.pi, r)) = ∫ r in ρ 0..σ 0, B (0, r) := by
      simpa [ρ, σ] using hcut
    rw [hcut']
    ring
  rw [hside] at hbalance
  simp only [add_zero] at hbalance
  refine ⟨?_, ?_⟩
  · intro θ s
    simpa [ρ, σ] using hDomain θ s
  · simpa [ρ, σ, Rρ, Sσ, P] using hbalance


/-- The actual frontier collar and the full annulus up to radius `1/3` use
one and the same local scale and one and the same Costa frontier profile. The
two boundary identities therefore meet on their common circle `R/2`. -/
theorem costaPhysicalHolePolarGreen_frontierToThirdCircleJoin
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ R δ ε₀ : ℝ, 0 < R ∧ R ≤ 1 / 4 ∧ 0 < δ ∧
      (∀ q : CostaParameterTorus, costaInvariantTorusSaddleScale q ≤ δ →
        q ∈ costaTorusProjection '' Metric.ball omega R) ∧ 0 < ε₀ ∧
      ε₀ ≤ δ ∧ ε₀ ≤ Real.pi * R / 6 ∧
      ∀ (ε : ℝ) (hε : 0 < ε), ε < ε₀ →
        ∀ (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α),
          ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
            (∀ θ, radius (θ + 2 * Real.pi) = radius θ) ∧
            (∀ θ, radius θ ∈ Set.Ioo 0 costaEuclideanPositionSqRadialRadius ∧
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
              (∀ t : unitInterval,
                costaPhysicalHoleCarrierPolarRadialFlux hHM ε hε α u v
                    (q (t, ⟨1, by norm_num⟩))
                    (costaPhysicalHolePolarTraceAngle (t, ⟨1, by norm_num⟩)) =
                  costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
                    (2 * Real.pi * t.1, R / 2)) ∧
              Continuous (fun p => costaPhysicalHoleCarrierPolarRadialFlux
                hHM ε hε α u v (q p) (costaPhysicalHolePolarTraceAngle p)) ∧
              Continuous (fun p => costaPhysicalHoleCarrierPolarAngularFlux
                hHM ε hε α u v (q p) (costaPhysicalHolePolarTraceAngle p)) ∧
              Continuous (fun p =>
                costaPhysicalHolePolarTraceRadius radius (fun _ => R) p *
                  costaPhysicalHoleCarrierPolarGreenBulkDensity
                    hHM ε hε α u v (q p)) ∧
              ((∫ θ in (0 : ℝ)..(2 * Real.pi),
                ∫ r in (R / 2)..(1 / 3 : ℝ),
                  costaPhysicalHolePolarRadialFluxField hHM ε hε α u v (θ, r) +
                    r * (fderiv ℝ
                      (costaPhysicalHolePolarRadialFluxField hHM ε hε α u v)
                      (θ, r)) (0, 1) +
                    (fderiv ℝ
                      (costaPhysicalHolePolarAngularFluxField hHM ε hε α u v)
                      (θ, r)) (1, 0)) =
                ∫ θ in (0 : ℝ)..(2 * Real.pi),
                  (1 / 3 : ℝ) * costaPhysicalHolePolarRadialFluxField
                      hHM ε hε α u v (θ, 1 / 3) -
                    (R / 2) * costaPhysicalHolePolarRadialFluxField
                      hHM ε hε α u v (θ, R / 2)) ∧
              ((2 * Real.pi) *
                  (∫ t : unitInterval, ∫ s : unitInterval,
                    (R / 2 - radius
                        (costaPhysicalHolePolarTraceAngle (t, s))) *
                      costaPhysicalHolePolarTraceRadius radius (fun _ => R) (t, s) *
                      costaPhysicalHoleCarrierPolarGreenBulkDensity
                        hHM ε hε α u v (q (t, s))) =
                (2 * Real.pi) *
                  (∫ t : unitInterval,
                    (R / 2) * costaPhysicalHoleCarrierPolarRadialFlux
                        hHM ε hε α u v
                        (q (t, ⟨1, by norm_num⟩))
                        (costaPhysicalHolePolarTraceAngle (t, ⟨1, by norm_num⟩)) -
                      (radius (costaPhysicalHolePolarTraceAngle
                          (t, ⟨0, by norm_num⟩)) *
                          costaPhysicalHoleCarrierPolarRadialFlux hHM ε hε α u v
                            (q (t, ⟨0, by norm_num⟩))
                            (costaPhysicalHolePolarTraceAngle (t, ⟨0, by norm_num⟩)) -
                        deriv radius (costaPhysicalHolePolarTraceAngle
                            (t, ⟨0, by norm_num⟩)) *
                          costaPhysicalHoleCarrierPolarAngularFlux hHM ε hε α u v
                            (q (t, ⟨0, by norm_num⟩))
                            (costaPhysicalHolePolarTraceAngle (t, ⟨0, by norm_num⟩))))) := by
  obtain ⟨R, εcollar, hR, hεcollar, hRquarter, hcollar⟩ :=
    costaPhysicalHolePolarGreen_frontierCollarBalance hHM
  let N : Set CostaParameterTorus :=
    costaTorusProjection '' Metric.ball omega R
  have hN : N ∈ 𝓝 (costaTorusProjection omega) := by
    have hopen : IsOpen N :=
      isCoveringMap_costaTorusProjection.isOpenMap _ isOpen_ball
    apply hopen.mem_nhds
    exact ⟨omega, Metric.mem_ball_self hR, rfl⟩
  obtain ⟨δ, hδ, _hsmallRegular, hsmallScale⟩ :=
    costa_saddle_two_sided_sublevel_identification hHM hN
  let ε₀ := min εcollar (min δ (Real.pi * R / 6))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hεcollar (lt_min hδ (by positivity))
  refine ⟨R, δ, ε₀, hR, hRquarter, hδ,
    (by
      intro q hscale
      exact (hsmallScale q hscale).1), hε₀,
    (by
      dsimp [ε₀]
      calc
        min εcollar (min δ (Real.pi * R / 6)) ≤ min δ (Real.pi * R / 6) :=
          min_le_right _ _
        _ ≤ δ := min_le_left _ _),
    (by
      dsimp [ε₀]
      calc
        min εcollar (min δ (Real.pi * R / 6)) ≤ min δ (Real.pi * R / 6) :=
          min_le_right _ _
        _ ≤ Real.pi * R / 6 := min_le_right _ _), ?_⟩
  intro ε hε hεsmall α u v
  have hεcollar' : ε < εcollar :=
    lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεδ : ε < δ :=
    lt_of_lt_of_le hεsmall (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεR : ε < Real.pi * R / 6 :=
    lt_of_lt_of_le hεsmall
      (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨radius, hradius, hradiusPeriod, hprofile, hprofileOuter,
    hprofileScaleBound, hprofileInterior, q, hq, hqval,
    hPcont, hBcont, hbulkCont, hcollarBalance⟩ :=
    hcollar ε hε hεcollar' α u v
  have hmid : ∀ t : unitInterval,
      costaPhysicalHoleCarrierPolarRadialFlux hHM ε hε α u v
          (q (t, ⟨1, by norm_num⟩))
          (costaPhysicalHolePolarTraceAngle (t, ⟨1, by norm_num⟩)) =
        costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
          (2 * Real.pi * t.1, R / 2) := by
    intro t
    let one : unitInterval := ⟨1, by norm_num⟩
    let p : unitInterval × unitInterval := (t, one)
    let θ : ℝ := 2 * Real.pi * t.1
    have hangle : costaPhysicalHolePolarTraceAngle p = θ := by
      simp [p, θ, costaPhysicalHolePolarTraceAngle]
    have hradial : costaPhysicalHolePolarTraceRadius radius (fun _ => R) p =
        R / 2 := by
      change radius θ + 1 * (R / 2 - radius θ) = R / 2
      ring
    have hri : R / 2 ∈ Set.Ioo 0 R := by
      constructor
      · positivity
      · linarith [hR]
    have hfrontierInterior := hprofileInterior θ (R / 2) hri
      (hprofileOuter θ)
    let qInterior : costaPhysicalHoleInteriorLift ε :=
      ⟨omega + (R / 2) • costaPolarUnitDirection θ, hfrontierInterior⟩
    have hprojection : costaTorusProjection qInterior.val = (q p).val := by
      calc
        costaTorusProjection qInterior.val =
            costaTorusProjection
              (omega + costaPhysicalHolePolarTraceRadius radius (fun _ => R) p •
                costaPolarUnitDirection (costaPhysicalHolePolarTraceAngle p)) := by
                  rw [hradial, hangle]
        _ = (q p).val := (hqval p).symm
    have hreading : costaPhysicalHoleInteriorReading ε qInterior = q p := by
      apply Subtype.ext
      exact hprojection
    have hfields := costaPhysicalHolePolarGreenFluxFields_eq_carrier
      hHM ε hε α u v qInterior (R / 2) θ rfl
    have hfieldEq :
        costaPhysicalHolePolarRadialFluxField hHM ε hε α u v (θ, R / 2) =
          costaPhysicalHoleCarrierPolarRadialFlux hHM ε hε α u v (q p) θ := by
      dsimp [θ]
      rw [hfields.1, hreading]
      rfl
    simpa [p, one, θ, costaPhysicalHolePolarTraceAngle] using hfieldEq.symm
  have hannulusBalance :=
    (costaPhysicalHolePolarGreen_innerDiskAnnulusBalance_of_profile
      hHM R δ ε hR hRquarter
      (by
        intro q hscale
        exact (hsmallScale q hscale).1)
      hε hεδ hεR α u v radius hprofileScaleBound hprofileInterior).2
  exact ⟨radius, hradius, hradiusPeriod, hprofile, hprofileOuter,
    hprofileScaleBound, hprofileInterior, q, hq, hqval, hmid,
    hPcont, hBcont, hbulkCont, hannulusBalance, hcollarBalance⟩

/-- Adding the shared-radius collar and disk balances cancels the complete
circle `R/2` trace. The remaining boundary consists of the true physical
frontier and the circle of radius `1/3`. -/
theorem costaPhysicalHolePolarGreen_frontierToThirdCircleBalance
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ R δ ε₀ : ℝ, 0 < R ∧ R ≤ 1 / 4 ∧ 0 < δ ∧
      (∀ q : CostaParameterTorus, costaInvariantTorusSaddleScale q ≤ δ →
        q ∈ costaTorusProjection '' Metric.ball omega R) ∧ 0 < ε₀ ∧
      ε₀ ≤ δ ∧ ε₀ ≤ Real.pi * R / 6 ∧
      ∀ (ε : ℝ) (hε : 0 < ε), ε < ε₀ →
        ∀ (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α),
          ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
            (∀ θ, radius (θ + 2 * Real.pi) = radius θ) ∧
            (∀ θ, radius θ ∈ Set.Ioo 0 costaEuclideanPositionSqRadialRadius ∧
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
              ((∫ θ in (0 : ℝ)..(2 * Real.pi),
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
                    (R / 2 - radius
                        (costaPhysicalHolePolarTraceAngle (t, s))) *
                      costaPhysicalHolePolarTraceRadius radius (fun _ => R) (t, s) *
                      costaPhysicalHoleCarrierPolarGreenBulkDensity
                        hHM ε hε α u v (q (t, s)))) =
              (2 * Real.pi) *
                (∫ t : unitInterval,
                  (1 / 3 : ℝ) * costaPhysicalHolePolarRadialFluxField
                      hHM ε hε α u v (2 * Real.pi * t.1, 1 / 3) -
                    (radius (costaPhysicalHolePolarTraceAngle
                        (t, ⟨0, by norm_num⟩)) *
                        costaPhysicalHoleCarrierPolarRadialFlux hHM ε hε α u v
                          (q (t, ⟨0, by norm_num⟩))
                          (costaPhysicalHolePolarTraceAngle (t, ⟨0, by norm_num⟩)) -
                      deriv radius (costaPhysicalHolePolarTraceAngle
                          (t, ⟨0, by norm_num⟩)) *
                        costaPhysicalHoleCarrierPolarAngularFlux hHM ε hε α u v
                          (q (t, ⟨0, by norm_num⟩))
                          (costaPhysicalHolePolarTraceAngle (t, ⟨0, by norm_num⟩)))) ∧
              Integrable (fun t : unitInterval =>
                (1 / 3 : ℝ) * costaPhysicalHolePolarRadialFluxField
                  hHM ε hε α u v (2 * Real.pi * t.1, 1 / 3)) ∧
              Integrable (fun t : unitInterval =>
                radius (costaPhysicalHolePolarTraceAngle
                    (t, ⟨0, by norm_num⟩)) *
                    costaPhysicalHoleCarrierPolarRadialFlux hHM ε hε α u v
                      (q (t, ⟨0, by norm_num⟩))
                      (costaPhysicalHolePolarTraceAngle (t, ⟨0, by norm_num⟩)) -
                  deriv radius (costaPhysicalHolePolarTraceAngle
                      (t, ⟨0, by norm_num⟩)) *
                    costaPhysicalHoleCarrierPolarAngularFlux hHM ε hε α u v
                      (q (t, ⟨0, by norm_num⟩))
                      (costaPhysicalHolePolarTraceAngle (t, ⟨0, by norm_num⟩))) := by
  obtain ⟨R, δ, ε₀, hR, hRquarter, hδ, hsmallScale, hε₀,
    hε₀δ, hε₀R, hjoin⟩ :=
    costaPhysicalHolePolarGreen_frontierToThirdCircleJoin hHM
  refine ⟨R, δ, ε₀, hR, hRquarter, hδ, hsmallScale, hε₀,
    hε₀δ, hε₀R, ?_⟩
  intro ε hε hεsmall α u v
  obtain ⟨radius, hradius, hradiusPeriod, hprofile, hprofileOuter,
    hprofileScaleBound, hprofileInterior, q, hq, hqval, hmid,
    hPcont, hBcont, hbulkCont, hannulus, hcollar⟩ :=
    hjoin ε hε hεsmall α u v
  refine ⟨radius, hradius, hradiusPeriod, hprofile, hprofileOuter,
    hprofileScaleBound, hprofileInterior, q, hq, hqval, ?_⟩
  let zero : unitInterval := ⟨0, by norm_num⟩
  let one : unitInterval := ⟨1, by norm_num⟩
  let angle : unitInterval → ℝ := fun t => 2 * Real.pi * t.1
  let P : ℝ × ℝ → ℝ :=
    costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
  let T : ℝ → ℝ := fun θ =>
    (1 / 3 : ℝ) * P (θ, 1 / 3) - (R / 2) * P (θ, R / 2)
  let A : unitInterval → ℝ := fun t =>
    (1 / 3 : ℝ) * P (angle t, 1 / 3)
  let M : unitInterval → ℝ := fun t =>
    (R / 2) * costaPhysicalHoleCarrierPolarRadialFlux hHM ε hε α u v
      (q (t, one)) (costaPhysicalHolePolarTraceAngle (t, one))
  let F : unitInterval → ℝ := fun t =>
    radius (costaPhysicalHolePolarTraceAngle (t, zero)) *
        costaPhysicalHoleCarrierPolarRadialFlux hHM ε hε α u v
          (q (t, zero)) (costaPhysicalHolePolarTraceAngle (t, zero)) -
      deriv radius (costaPhysicalHolePolarTraceAngle (t, zero)) *
        costaPhysicalHoleCarrierPolarAngularFlux hHM ε hε α u v
          (q (t, zero)) (costaPhysicalHolePolarTraceAngle (t, zero))
  have hTconvert : (2 * Real.pi) * (∫ t : unitInterval, T (angle t)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), T θ := by
    simpa [T, angle, mul_comm] using
      (costaArticle_unitInterval_affineIntegral_eq_intervalIntegral
        (0 : ℝ) (2 * Real.pi) T)
  have hpoint (t : unitInterval) : T (angle t) = A t - M t := by
    change
      (1 / 3 : ℝ) * P (angle t, 1 / 3) -
          (R / 2) * P (angle t, R / 2) =
        (1 / 3 : ℝ) * P (angle t, 1 / 3) -
          (R / 2) * costaPhysicalHoleCarrierPolarRadialFlux hHM ε hε α u v
            (q (t, one)) (costaPhysicalHolePolarTraceAngle (t, one))
    rw [hmid t]
  have hAnnulusConvert :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ r in (R / 2)..(1 / 3 : ℝ),
          costaPhysicalHolePolarRadialFluxField hHM ε hε α u v (θ, r) +
            r * (fderiv ℝ
              (costaPhysicalHolePolarRadialFluxField hHM ε hε α u v)
              (θ, r)) (0, 1) +
            (fderiv ℝ
              (costaPhysicalHolePolarAngularFluxField hHM ε hε α u v)
              (θ, r)) (1, 0)) =
      (2 * Real.pi) * (∫ t : unitInterval, A t - M t) := by
    calc
      _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), T θ := hannulus
      _ = (2 * Real.pi) * (∫ t : unitInterval, T (angle t)) := hTconvert.symm
      _ = (2 * Real.pi) * (∫ t : unitInterval, A t - M t) := by
        congr 1
        apply integral_congr_ae
        filter_upwards [] with t
        exact hpoint t
  have hOuterInterior (θ : ℝ) :
      omega + (1 / 3 : ℝ) • costaPolarUnitDirection θ ∈
        costaPhysicalHoleInteriorLift ε := by
    let z : ℂ := (1 / 3 : ℝ) • costaPolarUnitDirection θ
    have hzNorm : ‖z‖ = (1 / 3 : ℝ) := by
      have hrnorm : ‖((1 / 3 : ℝ) : ℂ)‖ = (1 / 3 : ℝ) := by
        norm_num
      calc
        ‖z‖ = ‖((1 / 3 : ℝ) : ℂ) * costaPolarUnitDirection θ‖ := by
          simp [z, Complex.real_smul]
        _ = ‖((1 / 3 : ℝ) : ℂ)‖ * ‖costaPolarUnitDirection θ‖ := norm_mul _ _
        _ = 1 / 3 := by rw [hrnorm, costaPolarUnitDirection_norm, mul_one]
    have hzCell : z ∈ costaPlaneFundamentalCell (-(1 / 2 : ℝ)) := by
      rw [costaPlaneFundamentalCell_mem]
      have hre : |z.re| ≤ (1 / 3 : ℝ) := by
        exact (Complex.abs_re_le_norm z).trans_eq hzNorm
      have him : |z.im| ≤ (1 / 3 : ℝ) := by
        exact (Complex.abs_im_le_norm z).trans_eq hzNorm
      constructor <;> constructor
      · have := (abs_le.mp hre).1
        norm_num at this ⊢
        linarith
      · have := (abs_le.mp hre).2
        norm_num at this ⊢
        linarith
      · have := (abs_le.mp him).1
        norm_num at this ⊢
        linarith
      · have := (abs_le.mp him).2
        norm_num at this ⊢
        linarith
    have hgap : δ < costaInvariantTorusSaddleScale
        (costaTorusProjection (z + omega)) := by
      by_contra hnot
      have hsmall : costaInvariantTorusSaddleScale
          (costaTorusProjection (z + omega)) ≤ δ := le_of_not_gt hnot
      have hRhalf : R < 1 / 2 := by linarith [hRquarter]
      exact (costa_saddleCenteredCell_projection_avoids_image_ball
        R hR hRhalf z hzCell
          (by rw [hzNorm]; linarith [hRquarter]))
        (hsmallScale _ hsmall)
    have hεδ : ε < δ := lt_of_lt_of_le hεsmall hε₀δ
    have hscale : ε < costaInvariantTorusSaddleScale
        (costaTorusProjection (z + omega)) := lt_trans hεδ hgap
    have hopen : IsOpen {q : CostaParameterTorus |
        ε < costaInvariantTorusSaddleScale q} :=
      isOpen_lt continuous_const costaInvariantTorusSaddleScale_continuous
    have hsubset : {q : CostaParameterTorus |
        ε < costaInvariantTorusSaddleScale q} ⊆
          interior (costaPhysicalHoleDomain ε) := by
      intro q hq
      have hU : {q : CostaParameterTorus |
          ε < costaInvariantTorusSaddleScale q} ⊆ costaPhysicalHoleDomain ε := by
        intro q hq
        change ε < costaInvariantTorusSaddleScale q at hq
        exact hq.le
      exact (hopen.subset_interior_iff.mpr hU) hq
    change costaTorusProjection (omega + z) ∈
      interior (costaPhysicalHoleDomain ε)
    apply hsubset
    change ε < costaInvariantTorusSaddleScale
      (costaTorusProjection (omega + z))
    rw [add_comm]
    exact hscale
  have hangle : Continuous angle := by
    dsimp [angle]
    exact continuous_const.mul continuous_subtype_val
  have hPouter : Continuous (fun t : unitInterval => P (angle t, (1 / 3 : ℝ))) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hPAt : ContinuousAt P (angle t, (1 / 3 : ℝ)) := by
      simpa [P] using (costaPhysicalHolePolarRadialFluxField_contDiffAt
        hHM ε hε α u v (angle t) (1 / 3) (hOuterInterior (angle t))).continuousAt
    have hcurveTendsto : Tendsto
        (fun s : unitInterval => (angle s, (1 / 3 : ℝ))) (𝓝 t)
        (𝓝 (angle t, (1 / 3 : ℝ))) :=
      (hangle.tendsto t).prodMk_nhds tendsto_const_nhds
    change Tendsto (fun s : unitInterval => P (angle s, (1 / 3 : ℝ)))
      (𝓝 t) (𝓝 (P (angle t, (1 / 3 : ℝ))))
    exact hPAt.tendsto.comp hcurveTendsto
  have hAcont : Continuous A := by
    exact continuous_const.mul (by simpa [A] using hPouter)
  have htop : Continuous (fun t : unitInterval => (t, one)) :=
    continuous_id.prodMk continuous_const
  have hMcont : Continuous M := by
    exact continuous_const.mul (hPcont.comp htop)
  let edge : unitInterval → unitInterval × unitInterval := fun t => (t, zero)
  have hedge : Continuous edge := continuous_id.prodMk continuous_const
  have hfrontP : Continuous (fun t : unitInterval =>
      costaPhysicalHoleCarrierPolarRadialFlux hHM ε hε α u v
        (q (edge t)) (costaPhysicalHolePolarTraceAngle (edge t))) :=
    hPcont.comp hedge
  have hfrontB : Continuous (fun t : unitInterval =>
      costaPhysicalHoleCarrierPolarAngularFlux hHM ε hε α u v
        (q (edge t)) (costaPhysicalHolePolarTraceAngle (edge t))) :=
    hBcont.comp hedge
  have hfrontAngle : Continuous
      (fun t : unitInterval => costaPhysicalHolePolarTraceAngle (edge t)) := by
    have heq : (fun t : unitInterval =>
        costaPhysicalHolePolarTraceAngle (edge t)) = angle := by
      funext t
      simp [edge, angle, costaPhysicalHolePolarTraceAngle]
    rw [heq]
    exact hangle
  have hradiusFront : Continuous
      (fun t : unitInterval => radius (costaPhysicalHolePolarTraceAngle (edge t))) :=
    hradius.continuous.comp hfrontAngle
  have hderivFront : Continuous
      (fun t : unitInterval => deriv radius
        (costaPhysicalHolePolarTraceAngle (edge t))) :=
    (hradius.continuous_deriv (by norm_num)).comp hfrontAngle
  have hFcont : Continuous F := by
    dsimp [F, edge]
    exact (hradiusFront.mul hfrontP).sub (hderivFront.mul hfrontB)
  have hAint : Integrable A :=
    integrableOn_univ.mp (hAcont.continuousOn.integrableOn_compact isCompact_univ)
  have hMint : Integrable M :=
    integrableOn_univ.mp (hMcont.continuousOn.integrableOn_compact isCompact_univ)
  have hFint : Integrable F :=
    integrableOn_univ.mp (hFcont.continuousOn.integrableOn_compact isCompact_univ)
  have hcancel :
      (∫ t : unitInterval, A t - M t) +
        (∫ t : unitInterval, M t - F t) =
          ∫ t : unitInterval, A t - F t := by
    calc
      _ = ∫ t : unitInterval, (A t - M t) + (M t - F t) :=
        (integral_add (hAint.sub hMint) (hMint.sub hFint)).symm
      _ = ∫ t : unitInterval, A t - F t := by
        apply integral_congr_ae
        filter_upwards [] with t
        ring
  have hcollarConvert :
      (2 * Real.pi) *
          (∫ t : unitInterval, ∫ s : unitInterval,
            (R / 2 - radius (costaPhysicalHolePolarTraceAngle (t, s))) *
              costaPhysicalHolePolarTraceRadius radius (fun _ => R) (t, s) *
              costaPhysicalHoleCarrierPolarGreenBulkDensity
                hHM ε hε α u v (q (t, s))) =
        (2 * Real.pi) * (∫ t : unitInterval, M t - F t) := by
    simpa [M, F, one, zero] using hcollar
  refine ⟨?_, ?_⟩
  · calc
      _ = (2 * Real.pi) * (∫ t : unitInterval, A t - M t) +
            (2 * Real.pi) * (∫ t : unitInterval, M t - F t) := by
              rw [hAnnulusConvert, hcollarConvert]
      _ = (2 * Real.pi) * (∫ t : unitInterval, A t - F t) := by
        rw [← hcancel]
        ring
  · constructor
    · simpa [A, angle, P] using hAint
    · simpa [F, zero] using hFint

end SteklovLean.Costa
