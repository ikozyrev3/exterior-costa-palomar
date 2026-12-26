module

public import SteklovLean.Costa.PhysicalHolePolarCarrierDensity
public import SteklovLean.Costa.SquareCapSectorFlux

@[expose] public section

/-! The actual square-sector divergence is rewritten using the same closed
physical-hole carrier density as the local annulus, with the exact tangent
chart angular Jacobian retained. -/

noncomputable section
set_option maxHeartbeats 5000000
namespace SteklovLean.Costa

open MeasureTheory
open scoped ContDiff NNReal

theorem costa_sector_fderiv_snd_eq_deriv
    (f : ℝ × ℝ → ℝ) (t r : ℝ)
    (hf : ContDiffAt ℝ 1 f (t, r)) :
    (fderiv ℝ f (t, r)) (0, 1) = deriv (fun s : ℝ => f (t, s)) r := by
  let line : ℝ → ℝ × ℝ := fun s => (t, s)
  have hline : HasDerivAt line (0, 1) r := by
    simpa [line] using
      (hasDerivAt_const r t).prodMk (hasDerivAt_id r)
  have hcomp := (hf.differentiableAt (by norm_num)).hasFDerivAt
    |>.comp_hasDerivAt r hline
  exact hcomp.deriv.symm

theorem costa_sector_fderiv_fst_eq_deriv
    (f : ℝ × ℝ → ℝ) (t r : ℝ)
    (hf : ContDiffAt ℝ 1 f (t, r)) :
    (fderiv ℝ f (t, r)) (1, 0) = deriv (fun s : ℝ => f (s, r)) t := by
  let line : ℝ → ℝ × ℝ := fun s => (s, r)
  have hline : HasDerivAt line (1, 0) t := by
    simpa [line] using
      (hasDerivAt_id t).prodMk (hasDerivAt_const t r)
  have hcomp := (hf.differentiableAt (by norm_num)).hasFDerivAt
    |>.comp_hasDerivAt t hline
  exact hcomp.deriv.symm

/-- Pointwise, the actual square-sector divergence is the tangent-chart
Jacobian times the actual carrier polar density. The source is read on the
physical-hole carrier through the exact open lift at this sector point. -/
theorem costaPhysicalHoleSquareSector_bulkIntegrand_eq_carrierDensity
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (j : Fin 4) (t r : ℝ)
    (hz : omega + r • costaPolarUnitDirection
      (costaSquareCapSectorAngle j t) ∈ costaPhysicalHoleInteriorLift ε) :
    costaPhysicalHoleSquareSectorRadialFluxField hHM ε hε α u v j (t, r) +
        r * (fderiv ℝ
          (costaPhysicalHoleSquareSectorRadialFluxField hHM ε hε α u v j)
          (t, r)) (0, 1) +
        (fderiv ℝ
          (costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v j)
          (t, r)) (1, 0) =
      deriv (costaSquareCapSectorAngle j) t * r *
        costaPhysicalHoleCarrierPolarGreenBulkDensity hHM ε hε α u v
          (costaPhysicalHoleInteriorReading ε ⟨
            omega + r • costaPolarUnitDirection (costaSquareCapSectorAngle j t), hz⟩) := by
  let angle : ℝ → ℝ := costaSquareCapSectorAngle j
  let rate : ℝ → ℝ := deriv angle
  let θ := angle t
  let P := costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
  let B := costaPhysicalHolePolarAngularFluxField hHM ε hε α u v
  let PS := costaPhysicalHoleSquareSectorRadialFluxField hHM ε hε α u v j
  let BS := costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v j
  let chart : ℝ × ℝ → ℝ × ℝ := fun p => (angle p.1, p.2)
  have hangle : ContDiff ℝ ∞ angle := by
    simpa [angle] using costaSquareCapSectorAngle_contDiff j
  have hrate : ContDiff ℝ ∞ (deriv angle) := by
    simpa [angle] using costaSquareCapSectorAngle_deriv_contDiff j
  have hchart : ContDiff ℝ ∞ chart := by
    dsimp [chart]
    exact (hangle.comp contDiff_fst).prodMk contDiff_snd
  have hrateOnPlane : ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv angle p.1) :=
    hrate.comp contDiff_fst
  have hchartAt : ContDiffAt ℝ 1 chart (t, r) :=
    (hchart.contDiffAt (x := (t, r))).of_le (by norm_num)
  have hPbase : ContDiffAt ℝ 1 P (θ, r) := by
    simpa [P, θ] using costaPhysicalHolePolarRadialFluxField_contDiffAt
      hHM ε hε α u v θ r hz
  have hBbase : ContDiffAt ℝ 1 B (θ, r) := by
    simpa [B, θ] using costaPhysicalHolePolarAngularFluxField_contDiffAt
      hHM ε hε α u v θ r hz
  have hPcomp : ContDiffAt ℝ 1 (P ∘ chart) (t, r) :=
    (hPbase.of_le (by norm_num)).comp (t, r) hchartAt
  have hBcomp : ContDiffAt ℝ 1 (B ∘ chart) (t, r) :=
    (hBbase.of_le (by norm_num)).comp (t, r) hchartAt
  have hrateAt : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => deriv angle p.1) (t, r) :=
    (hrateOnPlane.contDiffAt (x := (t, r))).of_le (by norm_num)
  have hPScont : ContDiffAt ℝ 1 PS (t, r) := by
    change ContDiffAt ℝ 1
      (fun p : ℝ × ℝ => deriv angle p.1 * P (chart p)) (t, r)
    exact hrateAt.mul hPcomp
  have hBScont : ContDiffAt ℝ 1 BS (t, r) := by
    change ContDiffAt ℝ 1 (B ∘ chart) (t, r)
    exact hBcomp
  have hPpolarDeriv := costaPhysicalHolePolarRadialFluxField_hasDerivAt
    hHM ε hε α u v r θ hz
  have hPSsection : HasDerivAt (fun s : ℝ => PS (t, s))
      (rate t * deriv (fun s : ℝ => P (θ, s)) r) r := by
    have hmul := hPpolarDeriv.const_mul (rate t)
    rw [← hPpolarDeriv.deriv] at hmul
    change HasDerivAt (fun s : ℝ => rate t * P (θ, s)) _ r at hmul
    change HasDerivAt (fun s : ℝ => rate t * P (θ, s)) _ r
    exact hmul
  have hPSderiv : (fderiv ℝ PS (t, r)) (0, 1) =
      rate t * deriv (fun s : ℝ => P (θ, s)) r := by
    calc
      (fderiv ℝ PS (t, r)) (0, 1) = deriv (fun s : ℝ => PS (t, s)) r :=
        costa_sector_fderiv_snd_eq_deriv PS t r hPScont
      _ = rate t * deriv (fun s : ℝ => P (θ, s)) r := hPSsection.deriv
  have hBpolarDeriv := costaPhysicalHolePolarAngularFluxField_hasDerivAt
    hHM ε hε α u v r θ hz
  have hangleAt := costaSquareCapSectorAngle_hasDerivAt j t
  have hrateValue : rate t = 1 / (1 + t ^ 2) := by
    simpa [rate, angle] using costaSquareCapSectorAngle_deriv_eq j t
  have hBSsection : HasDerivAt (fun s : ℝ => BS (s, r))
      (deriv (fun s : ℝ => B (s, r)) θ * rate t) t := by
    have hcomp := hBpolarDeriv.comp t hangleAt
    rw [← hBpolarDeriv.deriv, ← hrateValue] at hcomp
    change HasDerivAt ((fun s : ℝ => B (s, r)) ∘ angle)
      (deriv (fun s : ℝ => B (s, r)) θ * rate t) t
    exact hcomp
  have hBSderiv : (fderiv ℝ BS (t, r)) (1, 0) =
      deriv (fun s : ℝ => B (s, r)) θ * rate t := by
    calc
      (fderiv ℝ BS (t, r)) (1, 0) = deriv (fun s : ℝ => BS (s, r)) t :=
        costa_sector_fderiv_fst_eq_deriv BS t r hBScont
      _ = deriv (fun s : ℝ => B (s, r)) θ * rate t := hBSsection.deriv
  have hPSval : PS (t, r) = rate t * P (θ, r) := by
    simp [PS, costaPhysicalHoleSquareSectorRadialFluxField, rate, angle, θ, P]
  have hpolar := costaPhysicalHolePolarGreen_bulkIdentity_eq_carrierDensity
    hHM ε hε α u v r θ hz
  change P (θ, r) + r * deriv (fun s : ℝ => P (θ, s)) r +
      deriv (fun s : ℝ => B (s, r)) θ = _ at hpolar
  calc
    PS (t, r) + r * (fderiv ℝ PS (t, r)) (0, 1) +
        (fderiv ℝ BS (t, r)) (1, 0) =
      rate t * P (θ, r) +
        r * (rate t * deriv (fun s : ℝ => P (θ, s)) r) +
        (deriv (fun s : ℝ => B (s, r)) θ * rate t) := by
          rw [hPSval, hPSderiv, hBSderiv]
    _ = rate t * (P (θ, r) + r * deriv (fun s : ℝ => P (θ, s)) r +
        deriv (fun s : ℝ => B (s, r)) θ) := by ring
    _ = rate t * (r * costaPhysicalHoleCarrierPolarGreenBulkDensity
        hHM ε hε α u v
          (costaPhysicalHoleInteriorReading ε
            ⟨omega + r • costaPolarUnitDirection θ, hz⟩)) := by rw [hpolar]
    _ = deriv (costaSquareCapSectorAngle j) t * r *
        costaPhysicalHoleCarrierPolarGreenBulkDensity hHM ε hε α u v
          (costaPhysicalHoleInteriorReading ε
            ⟨omega + r • costaPolarUnitDirection (costaSquareCapSectorAngle j t), hz⟩) := by
          simp [rate, angle, θ]
          ring

/-- Each actual square-sector bulk integral is the same carrier density in
the tangent-sector coordinates, with both the radial interval Jacobian and
the angular chart Jacobian explicit. -/
theorem costaPhysicalHoleSquareSectorBulk_eq_carrierDensityIntegral
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (δ : ℝ) (j : Fin 4)
    (hDomain : ∀ t (s : unitInterval),
      omega + (1 / 3 + s.1 *
          (costaSquareCapSectorExtendedRadius δ t - 1 / 3)) •
        costaPolarUnitDirection (costaSquareCapSectorAngle j t) ∈
          costaPhysicalHoleInteriorLift ε) :
    costaPhysicalHoleSquareSectorBulk hHM ε hε α u v δ j =
      ∫ t in (-1 : ℝ)..1,
        (costaSquareCapSectorExtendedRadius δ t - 1 / 3) *
          (∫ s : unitInterval,
            deriv (costaSquareCapSectorAngle j) t *
              (1 / 3 + s.1 *
                (costaSquareCapSectorExtendedRadius δ t - 1 / 3)) *
              costaPhysicalHoleCarrierPolarGreenBulkDensity hHM ε hε α u v
                (costaPhysicalHoleInteriorReading ε
                  ⟨omega + (1 / 3 + s.1 *
                      (costaSquareCapSectorExtendedRadius δ t - 1 / 3)) •
                    costaPolarUnitDirection (costaSquareCapSectorAngle j t),
                    hDomain t s⟩)) := by
  let upper : ℝ → ℝ := costaSquareCapSectorExtendedRadius δ
  let radial : ℝ → unitInterval → ℝ := fun t s =>
    1 / 3 + s.1 * (upper t - 1 / 3)
  have hinner (t : ℝ) :
      (∫ r in (1 / 3 : ℝ)..upper t,
        costaPhysicalHoleSquareSectorRadialFluxField hHM ε hε α u v j (t, r) +
          r * (fderiv ℝ
            (costaPhysicalHoleSquareSectorRadialFluxField hHM ε hε α u v j)
            (t, r)) (0, 1) +
          (fderiv ℝ
            (costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v j)
            (t, r)) (1, 0)) =
      (upper t - 1 / 3) *
        (∫ s : unitInterval,
          deriv (costaSquareCapSectorAngle j) t * radial t s *
            costaPhysicalHoleCarrierPolarGreenBulkDensity hHM ε hε α u v
              (costaPhysicalHoleInteriorReading ε
                ⟨omega + radial t s •
                    costaPolarUnitDirection (costaSquareCapSectorAngle j t),
                    hDomain t s⟩)) := by
    let F : ℝ → ℝ := fun r =>
      costaPhysicalHoleSquareSectorRadialFluxField hHM ε hε α u v j (t, r) +
        r * (fderiv ℝ
          (costaPhysicalHoleSquareSectorRadialFluxField hHM ε hε α u v j)
          (t, r)) (0, 1) +
        (fderiv ℝ
          (costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v j)
          (t, r)) (1, 0)
    calc
      _ = (upper t - 1 / 3) * (∫ s : unitInterval,
            F (1 / 3 + s.1 * (upper t - 1 / 3)) ) := by
        simpa [F, upper] using
          (costaArticle_unitInterval_affineIntegral_eq_intervalIntegral
            (1 / 3 : ℝ) (upper t) F).symm
      _ = (upper t - 1 / 3) * (∫ s : unitInterval,
            deriv (costaSquareCapSectorAngle j) t * radial t s *
              costaPhysicalHoleCarrierPolarGreenBulkDensity hHM ε hε α u v
                (costaPhysicalHoleInteriorReading ε
                  ⟨omega + radial t s •
                      costaPolarUnitDirection (costaSquareCapSectorAngle j t),
                      hDomain t s⟩)) := by
        congr 1
        apply MeasureTheory.integral_congr_ae
        filter_upwards with s
        have hpoint := costaPhysicalHoleSquareSector_bulkIntegrand_eq_carrierDensity
          hHM ε hε α u v j t (radial t s) (by simpa [radial, upper] using hDomain t s)
        change F (radial t s) =
          deriv (costaSquareCapSectorAngle j) t * radial t s *
            costaPhysicalHoleCarrierPolarGreenBulkDensity hHM ε hε α u v
              (costaPhysicalHoleInteriorReading ε
                ⟨omega + radial t s •
                    costaPolarUnitDirection (costaSquareCapSectorAngle j t),
                    hDomain t s⟩) at hpoint
        exact hpoint
  change (∫ t in (-1 : ℝ)..1,
      ∫ r in (1 / 3 : ℝ)..upper t, _ ) = _
  apply intervalIntegral.integral_congr
  intro t _
  simpa [upper, radial] using hinner t

end SteklovLean.Costa
