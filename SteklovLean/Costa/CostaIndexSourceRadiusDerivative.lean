module

public import SteklovLean.Costa.SaddleBoundaryNormalLimit
public import SteklovLean.Costa.SmoothLogCutoff

@[expose] public section

/-! # Source-coordinate derivative bound for the smooth Costa cutoff

In the quotient-source coordinate, the actual cutoff is the smooth logarithmic
profile of the Euclidean Costa immersion radius. The immersion radius is locally
Lipschitz with a uniform constant near the saddle, so the profile derivative
gives an inverse-radius bound on its transition annulus.
-/

noncomputable section

namespace SteklovLean.Costa

open Filter Metric Set
open scoped Topology

/-- The Euclidean Costa immersion radius has a uniformly bounded derivative
on a sufficiently small source disk around the saddle. The proof uses the
local Lipschitz estimate for the actual immersion radius. -/
theorem costaEuclideanRadius_fderiv_norm_le_near_saddle :
    ∃ R : ℝ, 0 < R ∧
      ∀ z : ℂ, z ∈ ball omega R →
        ‖fderiv ℝ (fun w : ℂ ↦ ‖costaEuclideanCover w‖) z‖ ≤ 2 * Real.pi := by
  obtain ⟨R, hR, _hposition, hLipschitz⟩ :=
    costaEuclideanPositionScale_exists_local_control
  refine ⟨R, hR, ?_⟩
  intro z hz
  have heventually : ∀ᶠ t : ℂ in 𝓝 z,
      ‖‖costaEuclideanCover t‖ - ‖costaEuclideanCover z‖‖ ≤
        (2 * Real.pi) * ‖t - z‖ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with t ht
    have h := hLipschitz z hz t ht
    simpa only [Real.norm_eq_abs, abs_sub_comm, norm_sub_rev] using h
  exact norm_fderiv_le_of_lip' ℝ
    (mul_nonneg (by norm_num) (le_of_lt Real.pi_pos)) heventually

/-- Uniform local bound for the source-coordinate derivative of the smoothed
Costa logarithmic cutoff on its genuine transition annulus. The radius and
logarithmic denominator are those of the actual Euclidean immersion, and the
constant is independent of the cutoff scale. -/
theorem exists_costaIndex_smoothSourceCutoff_fderiv_norm_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ R : ℝ, 0 < R ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ z : ℂ, z ∈ ball omega R →
        z ∈ costaRegularParameters →
        δ ^ 2 < ‖costaEuclideanCover z‖ →
        ‖costaEuclideanCover z‖ < δ →
        ‖fderiv ℝ (fun w : ℂ ↦
          costaIndexSmoothLogCutoffProfile δ ‖costaEuclideanCover w‖) z‖ ≤
          (2 * Real.pi * C) /
            (‖costaEuclideanCover z‖ * Real.log (1 / δ)) := by
  obtain ⟨C, hC, htransition⟩ := exists_smoothTransition_deriv_bound
  obtain ⟨R₂, hR₂, hRadiusDerivative⟩ :=
    costaEuclideanRadius_fderiv_norm_le_near_saddle
  refine ⟨C, hC, R₂, hR₂, ?_⟩
  intro δ hδ hδone z hz hregular hinner houter
  let r : ℝ := ‖costaEuclideanCover z‖
  have hr : 0 < r := lt_trans (sq_pos_of_pos hδ) (by simpa [r] using hinner)
  let D : ℂ →L[ℝ] ℝ := (‖costaEuclideanCover z‖)⁻¹ •
    (innerSL ℝ (costaEuclideanCover z)).comp (costaEuclideanDifferential z)
  have hrad : HasFDerivAt (fun w : ℂ ↦ ‖costaEuclideanCover w‖) D z :=
    hasFDerivAt_norm_comp (hasFDerivAt_costaEuclideanCover hregular)
      (norm_pos_iff.mp (by simpa [r] using hr))
  have hradBound : ‖D‖ ≤ 2 * Real.pi := by
    rw [← hrad.fderiv]
    exact hRadiusDerivative z hz
  have hprofile := costaIndexSmoothLogCutoffProfile_hasDerivAt_on_transition
    δ r hδ hδone (by simpa [r] using hinner) (by simpa [r] using houter)
  have hcompose := hprofile.comp_hasFDerivAt z hrad
  have hprofileBound := costaIndexSmoothLogCutoffProfile_deriv_norm_bound
    δ r C hδ hδone hC htransition (by simpa [r] using hinner)
      (by simpa [r] using houter)
  have hdenom : 0 < r * Real.log (1 / δ) :=
    mul_pos hr (by
      have hrecip : 1 < δ⁻¹ := (one_lt_inv₀ hδ).2 hδone
      simpa only [one_div] using Real.log_pos hrecip)
  have hcoeff : 0 ≤ C * (1 / (r * Real.log (1 / δ))) :=
    mul_nonneg hC (le_of_lt (one_div_pos.mpr hdenom))
  have hcomposeDeriv :
      fderiv ℝ (fun w : ℂ ↦
        costaIndexSmoothLogCutoffProfile δ ‖costaEuclideanCover w‖) z =
        (deriv (costaIndexSmoothLogCutoffProfile δ) r) • D := by
    calc
      _ = fderiv ℝ (costaIndexSmoothLogCutoffProfile δ ∘
          (fun w : ℂ ↦ ‖costaEuclideanCover w‖)) z := by
            rfl
      _ = _ := by rw [hcompose.fderiv, ← hprofile.deriv]
  calc
    ‖fderiv ℝ (fun w : ℂ ↦
        costaIndexSmoothLogCutoffProfile δ ‖costaEuclideanCover w‖) z‖ =
      ‖deriv (costaIndexSmoothLogCutoffProfile δ) r‖ * ‖D‖ := by
        rw [hcomposeDeriv, norm_smul]
    _ ≤ (C * (1 / (r * Real.log (1 / δ)))) * (2 * Real.pi) :=
      mul_le_mul hprofileBound hradBound (norm_nonneg _) hcoeff
    _ = (2 * Real.pi * C) / (r * Real.log (1 / δ)) := by
      ring

end SteklovLean.Costa


