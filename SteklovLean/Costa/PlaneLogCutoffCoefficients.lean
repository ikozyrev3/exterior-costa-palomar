module

public import SteklovLean.Costa.PlaneLogLocalization

@[expose] public section

/-! Smooth compact coefficients for integrating the logarithmic cutoff error by parts. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory InnerProductSpace Laplacian Filter
open scoped Topology ContDiff

lemma costaPlaneLogPotential_contDiffAt {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ costaPlaneLogPotential z := by
  have h : ContDiffAt ℝ ∞ (fun w : ℂ ↦ (4 * Real.pi)⁻¹ * Real.log (‖w‖ ^ 2)) z :=
    ((contDiffAt_id.norm_sq ℝ).log
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))).const_smul ((4 * Real.pi)⁻¹)
  exact h

lemma costaPlaneLog_mul_contDiff_of_zero_near_pole (a : ℂ → ℝ)
    (ha : ContDiff ℝ ∞ a) (h0 : a =ᶠ[𝓝 (0 : ℂ)] 0) :
    ContDiff ℝ ∞ (fun z ↦ costaPlaneLogPotential z * a z) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [h0] with z hz
    simp only [Pi.zero_apply] at hz
    simp [hz]
  · exact (costaPlaneLogPotential_contDiffAt hz).mul ha.contDiffAt

lemma costaPlaneLogCutoff_direction_contDiff (v : ℂ) :
    ContDiff ℝ ∞ (fun z ↦ fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ) z v) :=
  ((costaPlaneLogCutoff.contDiff (n := (⊤ : ℕ∞))).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma costaPlaneLogCutoff_direction_zero_near_pole (v : ℂ) :
    (fun z ↦ fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ) z v) =ᶠ[𝓝 (0 : ℂ)] 0 := by
  filter_upwards [costaPlaneLogCutoff.eventuallyEq_one.eventuallyEq_nhds] with z hz
  rw [hz.fderiv_eq]
  simp

lemma costaPlane_Cinfty_laplacian (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (laplacian f) := by
  have hd := hf.iteratedFDeriv_right (i := 2) (m := ∞) (by simp)
  have h1 : ContDiff ℝ ∞ (fun z ↦ iteratedFDeriv ℝ 2 f z ![1, 1]) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℂ) ℝ ![1, 1]).contDiff.comp hd
  have hI : ContDiff ℝ ∞ (fun z ↦ iteratedFDeriv ℝ 2 f z ![Complex.I, Complex.I]) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℂ) ℝ ![Complex.I, Complex.I]).contDiff.comp hd
  simpa only [laplacian_eq_iteratedFDeriv_complexPlane, Pi.add_apply] using! h1.add hI

lemma costaPlaneLogCutoff_laplacian_zero_near_pole :
    laplacian (costaPlaneLogCutoff : ℂ → ℝ) =ᶠ[𝓝 (0 : ℂ)] 0 := by
  have h := laplacian_congr_nhds costaPlaneLogCutoff.eventuallyEq_one
  change laplacian (costaPlaneLogCutoff : ℂ → ℝ) =ᶠ[𝓝 (0 : ℂ)]
    laplacian (fun _ : ℂ ↦ (1 : ℝ)) at h
  simpa only [laplacian_const] using h

def costaPlaneLogCutoffDirectionCoefficient (v z : ℂ) : ℝ :=
  costaPlaneLogPotential z * fderiv ℝ (costaPlaneLogCutoff : ℂ → ℝ) z v

def costaPlaneLogCutoffLaplacianCoefficient (z : ℂ) : ℝ :=
  costaPlaneLogPotential z * laplacian (costaPlaneLogCutoff : ℂ → ℝ) z

lemma costaPlaneLogCutoffDirectionCoefficient_contDiff (v : ℂ) :
    ContDiff ℝ ∞ (costaPlaneLogCutoffDirectionCoefficient v) :=
  costaPlaneLog_mul_contDiff_of_zero_near_pole _ (costaPlaneLogCutoff_direction_contDiff v)
    (costaPlaneLogCutoff_direction_zero_near_pole v)

lemma costaPlaneLogCutoffLaplacianCoefficient_contDiff :
    ContDiff ℝ ∞ costaPlaneLogCutoffLaplacianCoefficient :=
  costaPlaneLog_mul_contDiff_of_zero_near_pole _
    (costaPlane_Cinfty_laplacian _ (costaPlaneLogCutoff.contDiff (n := (⊤ : ℕ∞))))
    costaPlaneLogCutoff_laplacian_zero_near_pole

lemma costaPlaneLogCutoffDirectionCoefficient_hasCompactSupport (v : ℂ) :
    HasCompactSupport (costaPlaneLogCutoffDirectionCoefficient v) :=
  (costaPlaneLogCutoff.hasCompactSupport.fderiv_apply ℝ v).mul_left

lemma costaPlaneLogCutoffLaplacianCoefficient_hasCompactSupport :
    HasCompactSupport costaPlaneLogCutoffLaplacianCoefficient :=
  (costaPlane_laplacian_hasCompactSupport _ costaPlaneLogCutoff.hasCompactSupport).mul_left

end SteklovLean.Costa
