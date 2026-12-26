module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SteklovLean.Costa.PlaneGreenIntegration

@[expose] public section

/-! Genuine Euclidean Laplacian product rule for localizing the logarithmic kernel. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory InnerProductSpace Laplacian

def costaPlaneDerivativePair (u f : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ u z 1 * fderiv ℝ f z 1 +
    fderiv ℝ u z Complex.I * fderiv ℝ f z Complex.I

set_option backward.isDefEq.respectTransparency false in
lemma costaPlane_C2_second_direction_product (u f : ℂ → ℝ)
    (hu : ContDiff ℝ 2 u) (hf : ContDiff ℝ 2 f) (z v : ℂ) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ u x * f x) y v) z v =
      u z * fderiv ℝ (fun y ↦ fderiv ℝ f y v) z v +
      f z * fderiv ℝ (fun y ↦ fderiv ℝ u y v) z v +
      2 * (fderiv ℝ u z v * fderiv ℝ f z v) := by
  have hDu : ContDiff ℝ 1 (fun y : ℂ ↦ fderiv ℝ u y v) :=
    (hu.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hDf : ContDiff ℝ 1 (fun y : ℂ ↦ fderiv ℝ f y v) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hdu := hu.differentiable (by norm_num) z
  have hdf := hf.differentiable (by norm_num) z
  have hdDu := hDu.differentiable one_ne_zero z
  have hdDf := hDf.differentiable one_ne_zero z
  have he : (fun y ↦ fderiv ℝ (fun x ↦ u x * f x) y v) =
      (fun y ↦ u y * fderiv ℝ f y v + f y * fderiv ℝ u y v) := by
    funext y
    rw [fderiv_fun_mul (hu.differentiable (by norm_num) y) (hf.differentiable (by norm_num) y)]
    simp
  erw [he, fderiv_fun_add (hdu.mul hdDf) (hdf.mul hdDu),
    fderiv_fun_mul hdu hdDf, fderiv_fun_mul hdf hdDu]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

set_option backward.isDefEq.respectTransparency false in
lemma costaPlane_C2_laplacian_product (u f : ℂ → ℝ)
    (hu : ContDiff ℝ 2 u) (hf : ContDiff ℝ 2 f) (z : ℂ) :
    laplacian (fun y ↦ u y * f y) z = u z * laplacian f z + f z * laplacian u z +
      2 * costaPlaneDerivativePair u f z := by
  rw [costaPlane_C2_laplacian_direction_trace _ (hu.mul hf),
    costaPlane_C2_laplacian_direction_trace f hf, costaPlane_C2_laplacian_direction_trace u hu]
  dsimp only
  rw [costaPlane_C2_second_direction_product u f hu hf z 1,
    costaPlane_C2_second_direction_product u f hu hf z Complex.I]
  unfold costaPlaneDerivativePair
  ring

lemma costaPlaneDerivativePair_continuous (u f : ℂ → ℝ)
    (hu : ContDiff ℝ 1 u) (hf : ContDiff ℝ 1 f) :
    Continuous (costaPlaneDerivativePair u f) := by
  have hDu := hu.continuous_fderiv (by norm_num)
  have hDf := hf.continuous_fderiv (by norm_num)
  exact ((hDu.clm_apply continuous_const).mul (hDf.clm_apply continuous_const)).add
    ((hDu.clm_apply continuous_const).mul (hDf.clm_apply continuous_const))

lemma costaPlaneDerivativePair_hasCompactSupport (u f : ℂ → ℝ) (hf : HasCompactSupport f) :
    HasCompactSupport (costaPlaneDerivativePair u f) := by
  have h1 := (hf.fderiv_apply ℝ (1 : ℂ)).mul_left (f := fun z ↦ fderiv ℝ u z 1)
  have hI := (hf.fderiv_apply ℝ Complex.I).mul_left (f := fun z ↦ fderiv ℝ u z Complex.I)
  exact h1.add hI

end SteklovLean.Costa
