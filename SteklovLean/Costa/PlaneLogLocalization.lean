module

public import SteklovLean.Costa.PlaneLaplacianProduct
public import SteklovLean.Costa.PlaneLogDensityMass

@[expose] public section

/-! Explicit weak localization formula for the genuine logarithmic potential. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory InnerProductSpace Laplacian Filter
open scoped Topology ContDiff

def costaPlaneLogLocalizationError (χ f : ℂ → ℝ) (z : ℂ) : ℝ :=
  f z * laplacian χ z + 2 * costaPlaneDerivativePair χ f z

lemma costaPlaneLogLocalizationError_continuous (χ f : ℂ → ℝ)
    (hχ : ContDiff ℝ 2 χ) (hf : ContDiff ℝ 2 f) :
    Continuous (costaPlaneLogLocalizationError χ f) :=
  (hf.continuous.mul (costaPlane_C2_laplacian_continuous χ hχ)).add
    ((costaPlaneDerivativePair_continuous χ f (hχ.of_le (by norm_num))
      (hf.of_le (by norm_num))).const_mul 2)

lemma costaPlaneLogLocalizationError_hasCompactSupport (χ f : ℂ → ℝ)
    (hf : HasCompactSupport f) : HasCompactSupport (costaPlaneLogLocalizationError χ f) := by
  have h1 := hf.mul_right (f' := laplacian χ)
  have h2 := (costaPlaneDerivativePair_hasCompactSupport χ f hf).mul_left (f := fun _ ↦ (2 : ℝ))
  exact h1.add h2

lemma costaPlaneLog_localization_weak_identity (χ f : ℂ → ℝ)
    (hχ : ContDiff ℝ 2 χ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    (∫ z : ℂ, (χ z * costaPlaneLogPotential z) * laplacian f z) +
      (∫ z : ℂ, costaPlaneLogPotential z * costaPlaneLogLocalizationError χ f z) = χ 0 * f 0 := by
  have hA : Integrable (fun z : ℂ ↦ (χ z * costaPlaneLogPotential z) * laplacian f z) volume := by
    have h := costaPlaneLogPotential_mul_test_integrable (fun z ↦ χ z * laplacian f z)
      (hχ.continuous.mul (costaPlane_C2_laplacian_continuous f hf))
      ((costaPlane_laplacian_hasCompactSupport f hfc).mul_left (f := χ))
    convert! h using 1
    funext z
    ring
  have hB := costaPlaneLogPotential_mul_test_integrable (costaPlaneLogLocalizationError χ f)
    (costaPlaneLogLocalizationError_continuous χ f hχ hf)
    (costaPlaneLogLocalizationError_hasCompactSupport χ f hfc)
  have h := costaPlaneLogPotential_distributional_laplacian (fun z ↦ χ z * f z)
    (hχ.mul hf) (hfc.mul_left (f := χ))
  have he : (∫ z : ℂ, costaPlaneLogPotential z * laplacian (fun y ↦ χ y * f y) z) =
      (∫ z : ℂ, (χ z * costaPlaneLogPotential z) * laplacian f z) +
        ∫ z : ℂ, costaPlaneLogPotential z * costaPlaneLogLocalizationError χ f z := by
    rw [← integral_add hA hB]
    apply integral_congr_ae
    exact Eventually.of_forall (fun z ↦ by
      dsimp only
      rw [costaPlane_C2_laplacian_product χ f hχ hf z]
      unfold costaPlaneLogLocalizationError
      ring)
  rw [he] at h
  exact h


def costaPlaneLogCutoff : ContDiffBump (0 : ℂ) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def costaPlaneLocalizedLogPotential (z : ℂ) : ℝ := costaPlaneLogCutoff z * costaPlaneLogPotential z

lemma costaPlaneLocalizedLogPotential_integrable : Integrable costaPlaneLocalizedLogPotential volume := by
  simpa only [costaPlaneLocalizedLogPotential, smul_eq_mul] using!
    costaPlaneLogPotential_locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      (costaPlaneLogCutoff.contDiff (n := 2)).continuous costaPlaneLogCutoff.hasCompactSupport


lemma costaPlaneLocalizedLogPotential_zero_outside (z : ℂ) (hz : 1 / 4 ≤ ‖z‖) :
    costaPlaneLocalizedLogPotential z = 0 := by
  have h : costaPlaneLogCutoff z = 0 := costaPlaneLogCutoff.zero_of_le_dist
    (by simpa only [costaPlaneLogCutoff, dist_zero_right] using hz)
  simp [costaPlaneLocalizedLogPotential, h]


lemma costaPlaneLocalizedLogPotential_weak_identity (f : ℂ → ℝ)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    (∫ z : ℂ, costaPlaneLocalizedLogPotential z * laplacian f z) +
      (∫ z : ℂ, costaPlaneLogPotential z * costaPlaneLogLocalizationError costaPlaneLogCutoff f z) = f 0 := by
  have h := costaPlaneLog_localization_weak_identity costaPlaneLogCutoff f
    costaPlaneLogCutoff.contDiff hf hfc
  have h0 : costaPlaneLogCutoff (0 : ℂ) = 1 := costaPlaneLogCutoff.one_of_mem_closedBall (by
    simp only [Metric.mem_closedBall, dist_self]
    exact costaPlaneLogCutoff.rIn_pos.le)
  simpa only [costaPlaneLocalizedLogPotential, h0, one_mul] using h


end SteklovLean.Costa
