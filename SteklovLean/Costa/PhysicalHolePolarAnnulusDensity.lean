module

public import SteklovLean.Costa.PhysicalHolePolarCarrierDensity

@[expose] public section

/-! Convert the actual annular divergence integrand to the actual weighted
source density on the physical-hole carrier, retaining the full local-domain
membership needed by the source jets. -/

noncomputable section
namespace SteklovLean.Costa

open MeasureTheory
open scoped ContDiff NNReal

theorem costa_fderiv_prod_snd_apply_eq_section_deriv
    (f : ℝ × ℝ → ℝ) (θ r : ℝ)
    (hf : ContDiffAt ℝ 1 f (θ, r)) :
    (fderiv ℝ f (θ, r)) (0, 1) = deriv (fun s : ℝ => f (θ, s)) r := by
  let line : ℝ → ℝ × ℝ := fun s => (θ, s)
  have hline : HasDerivAt line (0, 1) r := by
    simpa [line] using
      (hasDerivAt_const r θ).prodMk (hasDerivAt_id r)
  have hcomp := (hf.differentiableAt (by norm_num)).hasFDerivAt
    |>.comp_hasDerivAt r hline
  exact hcomp.deriv.symm

theorem costa_fderiv_prod_fst_apply_eq_section_deriv
    (f : ℝ × ℝ → ℝ) (θ r : ℝ)
    (hf : ContDiffAt ℝ 1 f (θ, r)) :
    (fderiv ℝ f (θ, r)) (1, 0) = deriv (fun t : ℝ => f (t, r)) θ := by
  let line : ℝ → ℝ × ℝ := fun t => (t, r)
  have hline : HasDerivAt line (1, 0) θ := by
    simpa [line] using
      (hasDerivAt_id θ).prodMk (hasDerivAt_const θ r)
  have hcomp := (hf.differentiableAt (by norm_num)).hasFDerivAt
    |>.comp_hasDerivAt θ hline
  exact hcomp.deriv.symm

/-- On the actual Costa annulus from `R/2` to `1/3`, the article's polar
divergence integral equals the radial-Jacobian integral of the carrier's
gradient pairing plus weighted `LaplacianParts` density. The entire annulus
is explicitly required to lift into the open physical-hole domain. -/
theorem costaPhysicalHolePolarGreen_innerAnnulus_eq_carrierDensity
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (R : ℝ)
    (hDomain : ∀ θ (s : unitInterval),
      omega + (R / 2 + s.1 * (1 / 3 - R / 2)) •
        costaPolarUnitDirection θ ∈ costaPhysicalHoleInteriorLift ε) :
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
        ((1 / 3 : ℝ) - R / 2) *
          (∫ s : unitInterval,
            (R / 2 + s.1 * ((1 / 3 : ℝ) - R / 2)) *
              costaPhysicalHoleCarrierPolarGreenBulkDensity hHM ε hε α u v
                (costaPhysicalHoleInteriorReading ε
                  ⟨omega + (R / 2 + s.1 * ((1 / 3 : ℝ) - R / 2)) •
                    costaPolarUnitDirection θ, hDomain θ s⟩)) := by
  let P := costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
  let B := costaPhysicalHolePolarAngularFluxField hHM ε hε α u v
  let width : ℝ := (1 / 3 : ℝ) - R / 2
  let radial : unitInterval → ℝ := fun s => R / 2 + s.1 * width
  have hpoint (θ : ℝ) (s : unitInterval) :
      P (θ, radial s) + radial s * (fderiv ℝ P (θ, radial s)) (0, 1) +
          (fderiv ℝ B (θ, radial s)) (1, 0) =
        radial s * costaPhysicalHoleCarrierPolarGreenBulkDensity hHM ε hε α u v
          (costaPhysicalHoleInteriorReading ε
            ⟨omega + radial s • costaPolarUnitDirection θ, hDomain θ s⟩) := by
    have hz : omega + radial s • costaPolarUnitDirection θ ∈
        costaPhysicalHoleInteriorLift ε := by
      simpa [radial, width] using hDomain θ s
    have hPcont : ContDiffAt ℝ 1 P (θ, radial s) := by
      simpa [P] using costaPhysicalHolePolarRadialFluxField_contDiffAt
        hHM ε hε α u v θ (radial s) hz
    have hBcont : ContDiffAt ℝ 1 B (θ, radial s) := by
      simpa [B] using costaPhysicalHolePolarAngularFluxField_contDiffAt
        hHM ε hε α u v θ (radial s) hz
    have hPderiv := costa_fderiv_prod_snd_apply_eq_section_deriv
      P θ (radial s) hPcont
    have hBderiv := costa_fderiv_prod_fst_apply_eq_section_deriv
      B θ (radial s) hBcont
    have hbulk := costaPhysicalHolePolarGreen_bulkIdentity_eq_carrierDensity
      hHM ε hε α u v (radial s) θ hz
    change P (θ, radial s) + radial s *
        deriv (fun x : ℝ => P (θ, x)) (radial s) +
          deriv (fun x : ℝ => B (x, radial s)) θ = _ at hbulk
    rw [← hPderiv, ← hBderiv] at hbulk
    exact hbulk
  have hinner (θ : ℝ) :
      (∫ r in (R / 2)..(1 / 3 : ℝ),
        P (θ, r) + r * (fderiv ℝ P (θ, r)) (0, 1) +
          (fderiv ℝ B (θ, r)) (1, 0)) =
        width * (∫ s : unitInterval,
          radial s * costaPhysicalHoleCarrierPolarGreenBulkDensity hHM ε hε α u v
            (costaPhysicalHoleInteriorReading ε
              ⟨omega + radial s • costaPolarUnitDirection θ, hDomain θ s⟩)) := by
    let F : ℝ → ℝ := fun r =>
      P (θ, r) + r * (fderiv ℝ P (θ, r)) (0, 1) +
        (fderiv ℝ B (θ, r)) (1, 0)
    calc
      _ = width * (∫ s : unitInterval, F (R / 2 + s.1 * width)) := by
        simpa [F, width] using
          (costaArticle_unitInterval_affineIntegral_eq_intervalIntegral
            (R / 2) (1 / 3 : ℝ) F).symm
      _ = width * (∫ s : unitInterval,
          radial s * costaPhysicalHoleCarrierPolarGreenBulkDensity hHM ε hε α u v
            (costaPhysicalHoleInteriorReading ε
              ⟨omega + radial s • costaPolarUnitDirection θ, hDomain θ s⟩)) := by
        congr 1
        apply MeasureTheory.integral_congr_ae
        filter_upwards with s
        simpa [F, radial, width] using hpoint θ s
  apply intervalIntegral.integral_congr
  intro θ _
  simpa [P, B, width, radial] using hinner θ

end SteklovLean.Costa
