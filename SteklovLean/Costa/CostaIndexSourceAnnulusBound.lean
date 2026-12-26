module

public import SteklovLean.Costa.CostaIndexSourceRadiusDerivative

@[expose] public section

/-! # Source-coordinate annulus control for the Costa cutoff

Near the saddle, the true immersion radius is comparable to Euclidean source
distance. Combining this with the derivative estimate in terms of the true
radius gives a standard centered annulus and inverse-distance majorant.
-/

noncomputable section
namespace SteklovLean.Costa

open Metric Set

/-- On the actual transition annulus, the source-coordinate derivative of the
smoothed Costa cutoff is supported in a Euclidean annulus centered at the
saddle and has an inverse-distance majorant there. The constants are uniform
in the smoothing scale. -/
theorem exists_costaIndex_smoothSourceCutoff_displacement_annulus_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ R : ℝ, 0 < R ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ z : ℂ, z ∈ ball omega R →
        z ∈ costaRegularParameters →
        δ ^ 2 < ‖costaEuclideanCover z‖ →
        ‖costaEuclideanCover z‖ < δ →
        ((2 / (3 * Real.pi)) * δ ^ 2 < ‖z - omega‖ ∧
          ‖z - omega‖ < (2 / Real.pi) * δ) ∧
        ‖fderiv ℝ (fun w : ℂ ↦
          costaIndexSmoothLogCutoffProfile δ ‖costaEuclideanCover w‖) z‖ ≤
          (4 * C) / (‖z - omega‖ * Real.log (1 / δ)) := by
  obtain ⟨C, hC, Rd, hRd, hderiv⟩ :=
    exists_costaIndex_smoothSourceCutoff_fderiv_norm_bound
  obtain ⟨Rs, hRs, hscale⟩ := costaEuclideanPositionScale_exists_radius
  refine ⟨C, hC, min Rd Rs, lt_min hRd hRs, ?_⟩
  intro δ hδ hδone z hz hregular hinner houter
  have hzd : z ∈ ball omega Rd :=
    Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _))
  have hzs : z ∈ ball omega Rs :=
    Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right _ _))
  obtain ⟨hregScale, hradLower, hradUpper⟩ := hscale z hzs
  have hradLower' : (Real.pi / 2) * ‖z - omega‖ ≤
      ‖costaEuclideanCover z‖ := by simpa using hradLower
  have hradUpper' : ‖costaEuclideanCover z‖ ≤
      (3 * Real.pi / 2) * ‖z - omega‖ := by simpa using hradUpper
  have hreg : z ∈ costaRegularParameters := hregular
  have hderiv' := hderiv δ hδ hδone z hzd hreg hinner houter
  have hlow : (2 / (3 * Real.pi)) * δ ^ 2 < ‖z - omega‖ := by
    have hfactor : 0 < 2 / (3 * Real.pi) := by positivity
    calc
      (2 / (3 * Real.pi)) * δ ^ 2 <
          (2 / (3 * Real.pi)) * ‖costaEuclideanCover z‖ :=
            mul_lt_mul_of_pos_left hinner hfactor
      _ ≤ (2 / (3 * Real.pi)) * ((3 * Real.pi / 2) * ‖z - omega‖) :=
            mul_le_mul_of_nonneg_left hradUpper' hfactor.le
      _ = ‖z - omega‖ := by field_simp
  have hhigh : ‖z - omega‖ < (2 / Real.pi) * δ := by
    have hfactor : 0 < 2 / Real.pi := by positivity
    calc
      ‖z - omega‖ = (2 / Real.pi) * ((Real.pi / 2) * ‖z - omega‖) := by
        field_simp
      _ ≤ (2 / Real.pi) * ‖costaEuclideanCover z‖ :=
            mul_le_mul_of_nonneg_left hradLower' hfactor.le
      _ < (2 / Real.pi) * δ := mul_lt_mul_of_pos_left houter hfactor
  have hdpos : 0 < ‖z - omega‖ := by
    exact lt_trans (mul_pos (by positivity) (sq_pos_of_pos hδ)) hlow
  have hlog : 0 < Real.log (1 / δ) := by
    have hinv : 1 < 1 / δ := (one_lt_div hδ).2 hδone
    exact Real.log_pos hinv
  have hrad : 0 < ‖costaEuclideanCover z‖ :=
    lt_trans (sq_pos_of_pos hδ) hinner
  have hden : 0 < ‖costaEuclideanCover z‖ * Real.log (1 / δ) :=
    mul_pos hrad hlog
  have hdenLower :
      (Real.pi / 2 * ‖z - omega‖) * Real.log (1 / δ) ≤
        ‖costaEuclideanCover z‖ * Real.log (1 / δ) :=
    mul_le_mul_of_nonneg_right hradLower' hlog.le
  have hsourceDen :
      0 < (Real.pi / 2 * ‖z - omega‖) * Real.log (1 / δ) :=
    mul_pos (mul_pos (by positivity) hdpos) hlog
  have hnumerator : 0 ≤ 2 * Real.pi * C := by positivity
  have hdenCompare :
      (2 * Real.pi * C) /
          (‖costaEuclideanCover z‖ * Real.log (1 / δ)) ≤
        (2 * Real.pi * C) /
          ((Real.pi / 2 * ‖z - omega‖) * Real.log (1 / δ)) := by
    exact div_le_div_of_nonneg_left hnumerator hsourceDen hdenLower
  have hbound :
      ‖fderiv ℝ (fun w : ℂ ↦
          costaIndexSmoothLogCutoffProfile δ ‖costaEuclideanCover w‖) z‖ ≤
        (2 * Real.pi * C) /
          ((Real.pi / 2 * ‖z - omega‖) * Real.log (1 / δ)) :=
    le_trans hderiv' hdenCompare
  refine ⟨⟨hlow, hhigh⟩, ?_⟩
  calc
    ‖fderiv ℝ (fun w : ℂ ↦
        costaIndexSmoothLogCutoffProfile δ ‖costaEuclideanCover w‖) z‖ ≤
      (2 * Real.pi * C) /
        ((Real.pi / 2 * ‖z - omega‖) * Real.log (1 / δ)) := hbound
    _ = (4 * C) / (‖z - omega‖ * Real.log (1 / δ)) := by
      field_simp [ne_of_gt hdpos, ne_of_gt hlog]
      ring

end SteklovLean.Costa


