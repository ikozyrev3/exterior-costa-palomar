module

public import SteklovLean.Costa.PhysicalHolePolarBulkTrace

@[expose] public section

/-! Divergence balance on every inward offset of the actual physical-hole
frontier collar. The offset keeps the entire annulus in the open source domain;
the continuous closed-carrier traces are retained for taking the frontier
limit in a subsequent theorem. -/
noncomputable section
set_option maxHeartbeats 5000000
namespace SteklovLean.Costa

open MeasureTheory Set
open scoped ContDiff Topology NNReal

/-- Every strictly inward offset of the actual smooth polar frontier satisfies
the annular divergence balance. The lower radial graph is the convex
interpolation between the genuine frontier and the fixed local circle. -/
theorem costaPhysicalHolePolarGreen_positiveFrontierCollarBalance
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ R ε₀ : ℝ, 0 < R ∧ 0 < ε₀ ∧ R ≤ 1 / 4 ∧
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
              (∀ p, 0 < p.2.1 →
                (q p).val ∈ interior (costaPhysicalHoleDomain ε)) ∧
              Continuous (fun p => costaPhysicalHoleCarrierPolarRadialFlux
                hHM ε hε α u v (q p) (costaPhysicalHolePolarTraceAngle p)) ∧
              Continuous (fun p => costaPhysicalHoleCarrierPolarAngularFlux
                hHM ε hε α u v (q p) (costaPhysicalHolePolarTraceAngle p)) ∧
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
                    hHM ε hε α u v (q p)) ∧
              (∀ δ : ℝ, 0 < δ → δ < 1 →
                let ρ : ℝ → ℝ := fun θ =>
                  radius θ + δ * (R / 2 - radius θ)
                let σ : ℝ → ℝ := fun _ => R / 2
                let P : ℝ × ℝ → ℝ :=
                  costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
                let B : ℝ × ℝ → ℝ :=
                  costaPhysicalHolePolarAngularFluxField hHM ε hε α u v
                (∫ θ in (0 : ℝ)..(2 * Real.pi),
                  ∫ r in ρ θ..σ θ,
                    P (θ, r) + r *
                      (fderiv ℝ P (θ, r)) (0, 1) +
                      (fderiv ℝ B (θ, r)) (1, 0)) =
                ∫ θ in (0 : ℝ)..(2 * Real.pi),
                  σ θ * P (θ, σ θ) -
                    (ρ θ * P (θ, ρ θ) -
                      deriv ρ θ * B (θ, ρ θ))) := by
  obtain ⟨R, ε₀, hR, hε₀, hRquarter, htrace⟩ :=
    costaPhysicalHolePolarGreen_closedAnnulusBulkDensityExtension hHM
  refine ⟨R, ε₀, hR, hε₀, hRquarter, ?_⟩
  intro ε hε hεsmall α u v
  obtain ⟨radius, hradius, hradiusPeriod, hprofile, hprofileOuter,
    hprofileScaleBound,
    hprofileInterior, q, hq, hqval, hqInterior, hPcont, hBcont,
    _hPagree, _hBagree, _hfrontier, hbulkCont, hbulkAgree⟩ :=
    htrace ε hε hεsmall α u v
  refine ⟨radius, hradius, hradiusPeriod, hprofile, hprofileOuter,
    hprofileScaleBound, hprofileInterior,
    q, hq, hqval, hqInterior, hPcont, hBcont, hbulkCont, hbulkAgree,
    ?_⟩
  intro δ hδ hδone
  let ρ : ℝ → ℝ := fun θ => radius θ + δ * (R / 2 - radius θ)
  let σ : ℝ → ℝ := fun _ => R / 2
  let P : ℝ × ℝ → ℝ :=
    costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
  let B : ℝ × ℝ → ℝ :=
    costaPhysicalHolePolarAngularFluxField hHM ε hε α u v
  let Rρ : ℝ → ℝ := deriv ρ
  let Sσ : ℝ → ℝ := fun _ => 0
  have hδle : δ ≤ 1 := le_of_lt hδone
  have hrho : ContDiff ℝ ∞ ρ := by
    dsimp [ρ]
    exact hradius.add (contDiff_const.mul (contDiff_const.sub hradius))
  have hRρcont : Continuous Rρ := by
    dsimp [Rρ]
    exact hrho.continuous_deriv (by simp)
  have hSσcont : Continuous Sσ := continuous_const
  have hρ (θ : ℝ) : HasDerivAt ρ (Rρ θ) θ := by
    exact (hrho.contDiffAt (x := θ)).differentiableAt (by norm_num) |>.hasDerivAt
  have hσ (θ : ℝ) : HasDerivAt σ (Sσ θ) θ := by
    simpa [σ, Sσ] using (hasDerivAt_const θ (R / 2))
  have hρnonneg : ∀ θ, 0 ≤ ρ θ := by
    intro θ
    have hpos := (hprofile θ).1.1
    have hgap : 0 < R / 2 - radius θ := by linarith [hprofileOuter θ]
    dsimp [ρ]
    positivity
  have hρleσ : ∀ θ, ρ θ ≤ σ θ := by
    intro θ
    have hgap : 0 < R / 2 - radius θ := by linarith [hprofileOuter θ]
    have hremaining : 0 ≤ (1 - δ) * (R / 2 - radius θ) :=
      mul_nonneg (sub_nonneg.mpr hδle) hgap.le
    dsimp [ρ, σ]
    nlinarith
  have hρperiod : ρ (2 * Real.pi) = ρ 0 := by
    have hperiod := congrArg (fun x : ℝ => x + δ * (R / 2 - x))
      (hradiusPeriod 0)
    simpa [ρ] using hperiod
  have hσperiod : σ (2 * Real.pi) = σ 0 := rfl
  have hDomain : ∀ θ (s : unitInterval),
      omega + (ρ θ + s.1 * (σ θ - ρ θ)) • costaPolarUnitDirection θ ∈
        costaPhysicalHoleInteriorLift ε := by
    intro θ s
    have hgap : 0 < R / 2 - radius θ := by linarith [hprofileOuter θ]
    have hρstrict : radius θ < ρ θ := by
      dsimp [ρ]
      nlinarith [mul_pos hδ hgap]
    have hradialLower : ρ θ ≤ ρ θ + s.1 * (σ θ - ρ θ) := by
      apply le_add_of_nonneg_right
      exact mul_nonneg s.2.1 (sub_nonneg.mpr (hρleσ θ))
    have hradialUpper : ρ θ + s.1 * (σ θ - ρ θ) ≤ σ θ := by
      have hremaining := mul_nonneg (sub_nonneg.mpr s.2.2)
        (sub_nonneg.mpr (hρleσ θ))
      calc
        ρ θ + s.1 * (σ θ - ρ θ) =
            σ θ - ((1 - s.1) * (σ θ - ρ θ)) := by ring
        _ ≤ σ θ := sub_le_self _ hremaining
    have hradialPos : 0 < ρ θ + s.1 * (σ θ - ρ θ) :=
      ((hprofile θ).1.1).trans (hρstrict.trans_le hradialLower)
    have hradialLtR : ρ θ + s.1 * (σ θ - ρ θ) < R := by
      calc
        ρ θ + s.1 * (σ θ - ρ θ) ≤ σ θ := hradialUpper
        _ = R / 2 := rfl
        _ < R := by linarith [hR]
    apply hprofileInterior θ (ρ θ + s.1 * (σ θ - ρ θ))
      ⟨hradialPos, hradialLtR⟩
    exact hρstrict.trans_le hradialLower
  have hbalance := costaPhysicalHolePolarGreen_annulusDivergenceBoundaryFlux
    hHM ε hε α u v 0 (2 * Real.pi) ρ Rρ σ Sσ
    hρnonneg hρleσ hρ hσ hRρcont hSσcont hDomain
  have hdirperiod : costaPolarUnitDirection (2 * Real.pi) =
      costaPolarUnitDirection 0 := by
    simp [costaPolarUnitDirection]
  have hBperiod (r : ℝ) : B (2 * Real.pi, r) = B (0, r) := by
    dsimp [B, costaPhysicalHolePolarAngularFluxField]
    rw [hdirperiod]
  have hcut : (∫ r in ρ (2 * Real.pi)..σ (2 * Real.pi),
      B (2 * Real.pi, r)) =
      ∫ r in ρ 0..σ 0, B (0, r) := by
    rw [hρperiod, hσperiod]
    apply intervalIntegral.integral_congr
    intro r hr
    exact hBperiod r
  have hside : (∫ r in ρ (2 * Real.pi)..σ (2 * Real.pi),
        B (2 * Real.pi, r)) -
      ∫ r in ρ 0..σ 0, B (0, r) = 0 := by
    rw [hcut]
    ring
  rw [hside] at hbalance
  simp only [add_zero] at hbalance
  simpa [P, B, ρ, σ, Rρ, Sσ] using hbalance

/-! The positive-offset balances and the continuous closed-carrier traces imply
the integrated identity at the actual physical frontier. The remaining
formula is stated on the compact angle-radius parameter square; its radial
Jacobian is the actual polar radius and its inner edge uses the actual
carrier fluxes. -/

/-- The full-period collar balance holds at zero offset, with the true Costa
frontier profile and the source fluxes evaluated on the closed physical-hole
carrier. -/
theorem costaPhysicalHolePolarGreen_frontierCollarBalance
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ R ε₀ : ℝ, 0 < R ∧ 0 < ε₀ ∧ R ≤ 1 / 4 ∧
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
              Continuous (fun p => costaPhysicalHoleCarrierPolarRadialFlux
                hHM ε hε α u v (q p) (costaPhysicalHolePolarTraceAngle p)) ∧
              Continuous (fun p => costaPhysicalHoleCarrierPolarAngularFlux
                hHM ε hε α u v (q p) (costaPhysicalHolePolarTraceAngle p)) ∧
              Continuous (fun p =>
                costaPhysicalHolePolarTraceRadius radius (fun _ => R) p *
                  costaPhysicalHoleCarrierPolarGreenBulkDensity
                    hHM ε hε α u v (q p)) ∧
              (2 * Real.pi) *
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
                      (radius (costaPhysicalHolePolarTraceAngle (t, ⟨0, by norm_num⟩)) *
                          costaPhysicalHoleCarrierPolarRadialFlux hHM ε hε α u v
                            (q (t, ⟨0, by norm_num⟩))
                            (costaPhysicalHolePolarTraceAngle (t, ⟨0, by norm_num⟩)) -
                        deriv radius
                            (costaPhysicalHolePolarTraceAngle (t, ⟨0, by norm_num⟩)) *
                          costaPhysicalHoleCarrierPolarAngularFlux hHM ε hε α u v
                            (q (t, ⟨0, by norm_num⟩))
                            (costaPhysicalHolePolarTraceAngle (t, ⟨0, by norm_num⟩)))) := by
  obtain ⟨R, ε₀, hR, hε₀, hRquarter, hpositive⟩ :=
    costaPhysicalHolePolarGreen_positiveFrontierCollarBalance hHM
  refine ⟨R, ε₀, hR, hε₀, hRquarter, ?_⟩
  intro ε hε hεsmall α u v
  obtain ⟨radius, hradius, hradiusPeriod, hprofile, hprofileOuter,
    hprofileScaleBound, hprofileInterior,
    q, hq, hqval, hqInterior, hPcont, hBcont,
    hbulkCont, hbulkAgree, hpositive⟩ :=
    hpositive ε hε hεsmall α u v
  refine ⟨radius, hradius, hradiusPeriod, hprofile, hprofileOuter,
    hprofileScaleBound, hprofileInterior,
    q, hq, hqval, hPcont, hBcont, hbulkCont, ?_⟩
  let zero : unitInterval := ⟨0, by norm_num⟩
  let one : unitInterval := ⟨1, by norm_num⟩
  let angle : unitInterval → ℝ := fun t => 2 * Real.pi * t.1
  let clamp : ℝ → ℝ := fun d => min 1 (max 0 d)
  have hclampCont : Continuous clamp := by
    dsimp [clamp]
    exact continuous_const.min (continuous_const.max continuous_id)
  have hclampBounds (d : ℝ) : 0 ≤ clamp d ∧ clamp d ≤ 1 := by
    dsimp [clamp]
    exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  let tau : ℝ → unitInterval → unitInterval := fun d s =>
    ⟨clamp d + (1 - clamp d) * s.1, by
      have hc := hclampBounds d
      constructor
      · exact add_nonneg hc.1
          (mul_nonneg (sub_nonneg.mpr hc.2) s.2.1)
      · have hrest := mul_nonneg (sub_nonneg.mpr hc.2)
          (sub_nonneg.mpr s.2.2)
        have hidentity : clamp d + (1 - clamp d) * s.1 =
            1 - (1 - clamp d) * (1 - s.1) := by ring
        rw [hidentity]
        linarith⟩
  have htauCont : Continuous (fun z : ℝ × unitInterval => tau z.1 z.2) := by
    apply Continuous.subtype_mk
    ·
      exact (hclampCont.comp continuous_fst).add
        ((continuous_const.sub (hclampCont.comp continuous_fst)).mul
          (continuous_subtype_val.comp continuous_snd))
  let point : ℝ → unitInterval → unitInterval → unitInterval × unitInterval :=
    fun d t s => (t, tau d s)
  have hpointCont : Continuous
      (fun z : ℝ × (unitInterval × unitInterval) => point z.1 z.2.1 z.2.2) := by
    dsimp [point]
    exact (continuous_fst.comp continuous_snd).prodMk
      (htauCont.comp (continuous_fst.prodMk
        (continuous_snd.comp continuous_snd)))
  let Pbar : unitInterval × unitInterval → ℝ := fun p =>
    costaPhysicalHoleCarrierPolarRadialFlux hHM ε hε α u v (q p)
      (costaPhysicalHolePolarTraceAngle p)
  let Bbar : unitInterval × unitInterval → ℝ := fun p =>
    costaPhysicalHoleCarrierPolarAngularFlux hHM ε hε α u v (q p)
      (costaPhysicalHolePolarTraceAngle p)
  let bulk : unitInterval × unitInterval → ℝ := fun p =>
    costaPhysicalHolePolarTraceRadius radius (fun _ => R) p *
      costaPhysicalHoleCarrierPolarGreenBulkDensity hHM ε hε α u v (q p)
  have hPbar : Continuous Pbar := by simpa [Pbar] using hPcont
  have hBbar : Continuous Bbar := by simpa [Bbar] using hBcont
  have hbulk : Continuous bulk := by simpa [bulk] using hbulkCont
  have hangle : Continuous angle := by
    dsimp [angle]
    exact continuous_const.mul
      (continuous_subtype_val)
  have hradiusAngle : Continuous (fun t : unitInterval => radius (angle t)) :=
    hradius.continuous.comp hangle
  have hwidth : Continuous (fun t : unitInterval => R / 2 - radius (angle t)) :=
    continuous_const.sub hradiusAngle
  have hderivRadius : Continuous (fun t : unitInterval => deriv radius (angle t)) :=
    (hradius.continuous_deriv (by norm_num)).comp hangle
  let inner : ℝ × unitInterval → ℝ := fun z =>
    ∫ s : unitInterval, bulk (point z.1 z.2 s)
  have hinner : Continuous inner := by
    have hf : Continuous (Function.uncurry (fun z : ℝ × unitInterval =>
        fun s : unitInterval => bulk (point z.1 z.2 s))) := by
      exact hbulk.comp
        (hpointCont.comp (continuous_fst.fst.prodMk
          (continuous_fst.snd.prodMk continuous_snd)))
    have h := continuous_parametric_integral_of_continuous
      (μ := (volume : Measure unitInterval))
      (f := fun z : ℝ × unitInterval => fun s : unitInterval =>
        bulk (point z.1 z.2 s)) hf isCompact_univ
    simpa [inner, setIntegral_univ] using h
  let leftSide : ℝ → ℝ := fun d =>
    (2 * Real.pi) * ∫ t : unitInterval,
      (1 - clamp d) * (R / 2 - radius (angle t)) * inner (d, t)
  have hleftSide : Continuous leftSide := by
    have hf : Continuous (Function.uncurry (fun d : ℝ => fun t : unitInterval =>
        (1 - clamp d) * (R / 2 - radius (angle t)) * inner (d, t))) := by
      exact ((continuous_const.sub (hclampCont.comp continuous_fst)).mul
        (hwidth.comp continuous_snd)).mul
          (hinner.comp (continuous_fst.prodMk continuous_snd))
    have h := continuous_parametric_integral_of_continuous
      (μ := (volume : Measure unitInterval))
      (f := fun d : ℝ => fun t : unitInterval =>
        (1 - clamp d) * (R / 2 - radius (angle t)) * inner (d, t))
      hf isCompact_univ
    have h' : Continuous (fun d : ℝ => ∫ t : unitInterval,
        (1 - clamp d) * (R / 2 - radius (angle t)) * inner (d, t)) := by
      simpa only [setIntegral_univ] using h
    exact h'.const_mul (2 * Real.pi)
  let pointZero : ℝ × unitInterval → unitInterval × unitInterval :=
    fun z => (z.2, tau z.1 zero)
  have hpointZero : Continuous pointZero := by
    dsimp [pointZero]
    exact continuous_snd.prodMk
      (htauCont.comp (continuous_fst.prodMk continuous_const))
  let pointOne : unitInterval → unitInterval × unitInterval := fun t => (t, one)
  have hpointOne : Continuous pointOne := by
    dsimp [pointOne]
    exact continuous_id.prodMk continuous_const
  let offsetRadius : ℝ × unitInterval → ℝ := fun z =>
    radius (angle z.2) + clamp z.1 * (R / 2 - radius (angle z.2))
  have hoffsetRadius : Continuous offsetRadius := by
    dsimp [offsetRadius]
    exact (hradiusAngle.comp continuous_snd).add
      ((hclampCont.comp continuous_fst).mul (hwidth.comp continuous_snd))
  let rightIntegrand : ℝ × unitInterval → ℝ := fun z =>
    (R / 2) * Pbar (pointOne z.2) -
      (offsetRadius z * Pbar (pointZero z) -
        (1 - clamp z.1) * deriv radius (angle z.2) * Bbar (pointZero z))
  have hrightIntegrand : Continuous rightIntegrand := by
    dsimp [rightIntegrand]
    exact (continuous_const.mul (hPbar.comp (hpointOne.comp continuous_snd))).sub
      ((hoffsetRadius.mul (hPbar.comp hpointZero)).sub
        (((continuous_const.sub (hclampCont.comp continuous_fst)).mul
          (hderivRadius.comp continuous_snd)).mul (hBbar.comp hpointZero)))
  let rightSide : ℝ → ℝ := fun d =>
    (2 * Real.pi) * ∫ t : unitInterval, rightIntegrand (d, t)
  have hrightSide : Continuous rightSide := by
    have hf : Continuous (Function.uncurry (fun d : ℝ => fun t : unitInterval =>
        rightIntegrand (d, t))) := by
      exact hrightIntegrand
    have h := continuous_parametric_integral_of_continuous
      (μ := (volume : Measure unitInterval))
      (f := fun d : ℝ => fun t : unitInterval => rightIntegrand (d, t))
      hf isCompact_univ
    have h' : Continuous (fun d : ℝ => ∫ t : unitInterval,
        rightIntegrand (d, t)) := by
      simpa only [setIntegral_univ] using h
    exact h'.const_mul (2 * Real.pi)
  let P : ℝ × ℝ → ℝ :=
    costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
  let B : ℝ × ℝ → ℝ :=
    costaPhysicalHolePolarAngularFluxField hHM ε hε α u v
  let ρ : ℝ → ℝ → ℝ := fun d θ => radius θ + d * (R / 2 - radius θ)
  let σ : ℝ → ℝ := fun _ => R / 2
  let D : ℝ × ℝ → ℝ := fun z =>
    P z + z.2 * (fderiv ℝ P z) (0, 1) + (fderiv ℝ B z) (1, 0)
  let C : ℝ → ℝ := fun θ =>
    σ θ * P (θ, σ θ) -
      (ρ 0 θ * P (θ, ρ 0 θ) - deriv (ρ 0) θ * B (θ, ρ 0 θ))
  have hclampId (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) : clamp d = d := by
    dsimp [clamp]
    rw [max_eq_right hd0.le, min_eq_right hd1.le]
  have hfieldEq (p : unitInterval × unitInterval) (hp : 0 < p.2.1) :
      P (costaPhysicalHolePolarTraceAngle p,
          costaPhysicalHolePolarTraceRadius radius (fun _ => R) p) = Pbar p ∧
      B (costaPhysicalHolePolarTraceAngle p,
          costaPhysicalHolePolarTraceRadius radius (fun _ => R) p) = Bbar p := by
    let θ := costaPhysicalHolePolarTraceAngle p
    let r := costaPhysicalHolePolarTraceRadius radius (fun _ => R) p
    let z : ℂ := omega + r • costaPolarUnitDirection θ
    have hprojection : costaTorusProjection z = (q p).val := by
      dsimp [z, r, θ]
      exact (hqval p).symm
    have hz : z ∈ costaPhysicalHoleInteriorLift ε := by
      change costaTorusProjection z ∈ interior (costaPhysicalHoleDomain ε)
      rw [hprojection]
      exact hqInterior p hp
    let qInterior : costaPhysicalHoleInteriorLift ε := ⟨z, hz⟩
    have hreading : costaPhysicalHoleInteriorReading ε qInterior = q p := by
      apply Subtype.ext
      exact hprojection
    have hfields := costaPhysicalHolePolarGreenFluxFields_eq_carrier
      hHM ε hε α u v qInterior r θ rfl
    constructor
    · dsimp [P, θ, r]
      rw [hfields.1, hreading]
      rfl
    · dsimp [B, θ, r]
      rw [hfields.2, hreading]
      rfl
  have hnormalized (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
      leftSide d = rightSide d := by
    have hclamp : clamp d = d := hclampId d hd0 hd1
    have hτval (s : unitInterval) : (tau d s).1 = d + (1 - d) * s.1 := by
      simp [tau, hclamp]
    have hτpos (s : unitInterval) : 0 < (tau d s).1 := by
      rw [hτval]
      exact add_pos_of_pos_of_nonneg hd0
        (mul_nonneg (sub_nonneg.mpr hd1.le) s.2.1)
    have hradial (t s : unitInterval) :
        ρ d (angle t) + s.1 * (σ (angle t) - ρ d (angle t)) =
          costaPhysicalHolePolarTraceRadius radius (fun _ => R) (point d t s) := by
      dsimp [ρ, σ, angle, point, costaPhysicalHolePolarTraceRadius,
        costaPhysicalHolePolarTraceAngle]
      rw [hτval s]
      ring
    have hbulkEq (t s : unitInterval) :
        D (angle t,
            costaPhysicalHolePolarTraceRadius radius (fun _ => R) (point d t s)) =
          bulk (point d t s) := by
      let p := point d t s
      let θ := angle t
      let r := costaPhysicalHolePolarTraceRadius radius (fun _ => R) p
      let z : ℂ := omega + r • costaPolarUnitDirection θ
      have hprojection : costaTorusProjection z = (q p).val := by
        dsimp [z, r, θ, p, point, angle, costaPhysicalHolePolarTraceAngle]
        exact (hqval p).symm
      have hz : z ∈ costaPhysicalHoleInteriorLift ε := by
        change costaTorusProjection z ∈ interior (costaPhysicalHoleDomain ε)
        rw [hprojection]
        exact hqInterior p (by simpa [p, point] using hτpos s)
      have hPr : ContDiffAt ℝ 1 P (θ, r) := by
        simpa [P] using costaPhysicalHolePolarRadialFluxField_contDiffAt
          hHM ε hε α u v θ r hz
      have hBr : ContDiffAt ℝ 1 B (θ, r) := by
        simpa [B] using costaPhysicalHolePolarAngularFluxField_contDiffAt
          hHM ε hε α u v θ r hz
      have hradcurve : HasDerivAt (fun x : ℝ => (θ, x)) (0, 1) r := by
        exact (hasDerivAt_const r θ).prodMk (hasDerivAt_id r)
      have hangcurve : HasDerivAt (fun x : ℝ => (x, r)) (1, 0) θ := by
        exact (hasDerivAt_id θ).prodMk (hasDerivAt_const θ r)
      have hPrcomp := (hPr.differentiableAt (by norm_num)).hasFDerivAt
        |>.comp_hasDerivAt r hradcurve
      have hBrcomp := (hBr.differentiableAt (by norm_num)).hasFDerivAt
        |>.comp_hasDerivAt θ hangcurve
      have hPrline : deriv (fun x : ℝ => P (θ, x)) r =
          (fderiv ℝ P (θ, r)) (0, 1) := by
        simpa [P, Function.comp_def] using hPrcomp.deriv
      have hBrline : deriv (fun x : ℝ => B (x, r)) θ =
          (fderiv ℝ B (θ, r)) (1, 0) := by
        simpa [B, Function.comp_def] using hBrcomp.deriv
      have hjet := hbulkAgree p (by simpa [p, point] using hτpos s)
      have hjet' : P (angle t, r) + r * deriv (fun x : ℝ => P (angle t, x)) r +
          deriv (fun x : ℝ => B (x, r)) (angle t) = bulk p := by
        simpa [P, B, θ, r, p, point, angle,
          bulk, costaPhysicalHolePolarTraceAngle,
          costaPhysicalHolePolarTraceRadius] using hjet
      change P (angle t, r) + r * (fderiv ℝ P (angle t, r)) (0, 1) +
          (fderiv ℝ B (angle t, r)) (1, 0) = bulk p
      rw [hPrline, hBrline] at hjet'
      exact hjet'
    let ρd : ℝ → ℝ := ρ d
    let F : ℝ → ℝ := fun θ => ∫ r in ρd θ..σ θ, D (θ, r)
    let G : ℝ → ℝ := fun θ =>
      σ θ * P (θ, σ θ) -
        (ρd θ * P (θ, ρd θ) - deriv ρd θ * B (θ, ρd θ))
    have hbalance := hpositive d hd0 hd1
    have hconvertF : (2 * Real.pi) * ∫ t : unitInterval, F (angle t) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ := by
      simpa [F, ρd, σ, angle, mul_comm] using
        (costaArticle_unitInterval_affineIntegral_eq_intervalIntegral
          (0 : ℝ) (2 * Real.pi) F)
    have hconvertG : (2 * Real.pi) * ∫ t : unitInterval, G (angle t) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), G θ := by
      simpa [G, ρd, σ, angle, mul_comm] using
        (costaArticle_unitInterval_affineIntegral_eq_intervalIntegral
          (0 : ℝ) (2 * Real.pi) G)
    have hinner (t : unitInterval) : F (angle t) =
        (1 - d) * (R / 2 - radius (angle t)) * inner (d, t) := by
      let a := ρd (angle t)
      let b := σ (angle t)
      have hwidth : b - a = (1 - d) * (R / 2 - radius (angle t)) := by
        dsimp [a, b, ρd, ρ, σ]
        ring
      have hchange := costaArticle_unitInterval_affineIntegral_eq_intervalIntegral
        a b (fun r => D (angle t, r))
      calc
        F (angle t) = (b - a) *
            ∫ s : unitInterval, D (angle t, a + s.1 * (b - a)) := by
          dsimp [F, a, b]
          exact hchange.symm
        _ = (1 - d) * (R / 2 - radius (angle t)) * inner (d, t) := by
          rw [hwidth]
          dsimp [inner]
          congr 1
          apply integral_congr_ae
          filter_upwards [] with s
          have hradial' : a + s.1 * ((1 - d) *
              (R / 2 - radius (angle t))) =
              costaPhysicalHolePolarTraceRadius radius (fun _ => R)
                (point d t s) := by
            calc
              a + s.1 * ((1 - d) * (R / 2 - radius (angle t))) =
                  ρd (angle t) + s.1 * (σ (angle t) - ρd (angle t)) := by
                    dsimp [a, b]
                    rw [← hwidth]
              _ = costaPhysicalHolePolarTraceRadius radius (fun _ => R)
                    (point d t s) := hradial t s
          rw [hradial']
          exact hbulkEq t s
    have hderivρ (θ : ℝ) : deriv ρd θ = (1 - d) * deriv radius θ := by
      have hrad : HasDerivAt radius (deriv radius θ) θ :=
        (hradius.contDiffAt (x := θ)).differentiableAt (by norm_num) |>.hasDerivAt
      have hAddComm : Real.instAddCommGroup = Real.normedAddCommGroup.toAddCommGroup := by
        ext x y
        rfl
      have hgap : HasDerivAt (fun x : ℝ => R / 2 - radius x)
          (-deriv radius θ) θ := hrad.const_sub (R / 2)
      have hscaled : HasDerivAt (fun x : ℝ => d * (R / 2 - radius x))
          (d * -deriv radius θ) θ := hgap.const_mul d
      have htotal : HasDerivAt ρd (deriv radius θ + d * -deriv radius θ) θ := by
        dsimp [ρd, ρ]
        exact hrad.add hscaled
      calc
        deriv ρd θ = deriv radius θ + d * -deriv radius θ := htotal.deriv
        _ = (1 - d) * deriv radius θ := by ring
    have hboundary (t : unitInterval) : G (angle t) = rightIntegrand (d, t) := by
      let p₁ := (t, one)
      let p₀ := point d t zero
      have hp₁ : 0 < p₁.2.1 := by norm_num [p₁, one]
      have hp₀ : 0 < p₀.2.1 := by
        simpa [p₀, point] using hτpos zero
      have houter := hfieldEq p₁ hp₁
      have hinner := hfieldEq p₀ hp₀
      have hr₁ : costaPhysicalHolePolarTraceRadius radius (fun _ => R) p₁ = R / 2 := by
        change radius (angle t) + 1 * (R / 2 - radius (angle t)) = R / 2
        ring_nf
      have hτzero : (tau d zero).1 = d := by simp [tau, hclamp, zero]
      have hp₀ : p₀ = (t, ⟨d, ⟨hd0.le, hd1.le⟩⟩) := by
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          exact hτzero
      have hr₀ : costaPhysicalHolePolarTraceRadius radius (fun _ => R) p₀ = ρd (angle t) := by
        change radius (angle t) + (tau d zero).1 *
          (R / 2 - radius (angle t)) = ρd (angle t)
        rw [hτzero]
      have ha₁ : costaPhysicalHolePolarTraceAngle p₁ = angle t := by
        simp [p₁, angle, costaPhysicalHolePolarTraceAngle]
      have ha₀ : costaPhysicalHolePolarTraceAngle p₀ = angle t := by
        simp [p₀, point, angle, costaPhysicalHolePolarTraceAngle]
      have houterP : P (angle t, R / 2) = Pbar p₁ := by
        simpa [ha₁, hr₁] using houter.1
      have hinnerP : P (angle t, ρd (angle t)) = Pbar p₀ := by
        simpa [ha₀, hr₀] using hinner.1
      have hinnerB : B (angle t, ρd (angle t)) = Bbar p₀ := by
        simpa [ha₀, hr₀] using hinner.2
      have hoffset : offsetRadius (d, t) = ρd (angle t) := by
        simp [offsetRadius, ρd, ρ, hclamp, angle]
      dsimp [G, ρd, σ]
      rw [hderivρ, houterP, hinnerP, hinnerB]
      dsimp [rightIntegrand, pointOne, pointZero]
      rw [hoffset]
      simp only [hclamp, p₁, p₀, point, pointOne, pointZero]
      rfl
    have hleftConversion :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ r in ρd θ..σ θ, D (θ, r)) = leftSide d := by
      calc
        _ = (2 * Real.pi) * ∫ t : unitInterval, F (angle t) := hconvertF.symm
        _ = (2 * Real.pi) * ∫ t : unitInterval,
            (1 - d) * (R / 2 - radius (angle t)) * inner (d, t) := by
          congr 1
          apply integral_congr_ae
          filter_upwards [] with t
          exact hinner t
        _ = leftSide d := by simp [leftSide, hclamp]
    have hrightConversion :
        (∫ θ in (0 : ℝ)..(2 * Real.pi), G θ) = rightSide d := by
      calc
        _ = (2 * Real.pi) * ∫ t : unitInterval, G (angle t) := hconvertG.symm
        _ = (2 * Real.pi) * ∫ t : unitInterval, rightIntegrand (d, t) := by
          congr 1
          apply integral_congr_ae
          filter_upwards [] with t
          exact hboundary t
        _ = rightSide d := rfl
    calc
      leftSide d = (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ r in ρd θ..σ θ, D (θ, r)) := hleftConversion.symm
      _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), G θ := by
        simpa [P, B, ρd, ρ, σ, D, C] using hbalance
      _ = rightSide d := hrightConversion
  have heqOn : Set.EqOn leftSide rightSide (Set.Ioo (0 : ℝ) 1) := by
    intro d hd
    exact hnormalized d hd.1 hd.2
  have hclosure := heqOn.closure hleftSide hrightSide
  have hzero : leftSide 0 = rightSide 0 := by
    apply hclosure
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨by norm_num, by norm_num⟩
  have hleftZero : (2 * Real.pi) *
      (∫ t : unitInterval, ∫ s : unitInterval,
        (R / 2 - radius (costaPhysicalHolePolarTraceAngle (t, s))) *
          costaPhysicalHolePolarTraceRadius radius (fun _ => R) (t, s) *
          costaPhysicalHoleCarrierPolarGreenBulkDensity hHM ε hε α u v (q (t, s))) =
        leftSide 0 := by
    have hinnerZero (t : unitInterval) :
        (∫ s : unitInterval,
          (R / 2 - radius (angle t)) *
            costaPhysicalHolePolarTraceRadius radius (fun _ => R) (t, s) *
            costaPhysicalHoleCarrierPolarGreenBulkDensity hHM ε hε α u v (q (t, s))) =
          (R / 2 - radius (angle t)) * inner (0, t) := by
      calc
        _ = ∫ s : unitInterval, (R / 2 - radius (angle t)) * bulk (t, s) := by
          apply integral_congr_ae
          filter_upwards [] with s
          simp [bulk]
          ring
        _ = (R / 2 - radius (angle t)) *
              ∫ s : unitInterval, bulk (t, s) :=
          integral_const_mul _ _
        _ = (R / 2 - radius (angle t)) * inner (0, t) := by
          simp [inner, point, tau, clamp, zero]
    calc
      _ = (2 * Real.pi) * ∫ t : unitInterval,
            (R / 2 - radius (angle t)) * inner (0, t) := by
          congr 1
          apply integral_congr_ae
          filter_upwards [] with t
          exact hinnerZero t
      _ = leftSide 0 := by
        simp [leftSide, clamp, zero]
  have hrightZero : rightSide 0 =
      (2 * Real.pi) *
        (∫ t : unitInterval,
          (R / 2) * costaPhysicalHoleCarrierPolarRadialFlux hHM ε hε α u v
              (q (t, ⟨1, by norm_num⟩))
              (costaPhysicalHolePolarTraceAngle (t, ⟨1, by norm_num⟩)) -
            (radius (costaPhysicalHolePolarTraceAngle (t, ⟨0, by norm_num⟩)) *
                costaPhysicalHoleCarrierPolarRadialFlux hHM ε hε α u v
                  (q (t, ⟨0, by norm_num⟩))
                  (costaPhysicalHolePolarTraceAngle (t, ⟨0, by norm_num⟩)) -
              deriv radius (costaPhysicalHolePolarTraceAngle (t, ⟨0, by norm_num⟩)) *
                costaPhysicalHoleCarrierPolarAngularFlux hHM ε hε α u v
                  (q (t, ⟨0, by norm_num⟩))
                  (costaPhysicalHolePolarTraceAngle (t, ⟨0, by norm_num⟩)))) := by
    simp [rightSide, rightIntegrand, pointZero, pointOne, Pbar, Bbar,
      offsetRadius, tau, clamp, zero, one, angle,
      costaPhysicalHolePolarTraceAngle]
  calc
    _ = leftSide 0 := hleftZero
    _ = rightSide 0 := hzero
    _ = _ := hrightZero

end SteklovLean.Costa
