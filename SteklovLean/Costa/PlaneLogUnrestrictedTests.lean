module

public import SteklovLean.Costa.PlaneLogResidual

@[expose] public section

/-! The local parametrix identity for arbitrary C2 plane tests, with no support restriction. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory InnerProductSpace Laplacian Filter
open scoped Topology ContDiff

lemma costaPlaneLocalizedLogPotential_mul_continuous_integrable (f : ℂ → ℝ) (hf : Continuous f) :
    Integrable (fun z ↦ costaPlaneLocalizedLogPotential z * f z) volume := by
  have h := costaPlaneLogPotential_mul_test_integrable (fun z ↦ costaPlaneLogCutoff z * f z)
    ((costaPlaneLogCutoff.contDiff (n := 2)).continuous.mul hf)
    (costaPlaneLogCutoff.hasCompactSupport.mul_right (f' := f))
  convert! h using 1
  funext z
  dsimp [costaPlaneLocalizedLogPotential]
  ring

lemma costaPlaneLogResidual_mul_continuous_integrable (f : ℂ → ℝ) (hf : Continuous f) :
    Integrable (fun z ↦ costaPlaneLogResidual z * f z) volume :=
  (costaPlaneLogResidual_contDiff.continuous.mul hf).integrable_of_hasCompactSupport
    (costaPlaneLogResidual_hasCompactSupport.mul_right (f' := f))

lemma costaPlaneLocalizedLogPotential_unrestricted_test (f : ℂ → ℝ) (hf : ContDiff ℝ 2 f) :
    (∫ z : ℂ, costaPlaneLocalizedLogPotential z * laplacian f z) =
      f 0 + ∫ z : ℂ, costaPlaneLogResidual z * f z := by
  let b : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb0 : b (0 : ℂ) = 1 := b.one_of_mem_closedBall (by
    simp only [Metric.mem_closedBall, dist_self]
    exact b.rIn_pos.le)
  have hb1 (z : ℂ) (hz : ‖z‖ ≤ 1 / 4) : b z = 1 := by
    apply b.one_of_mem_closedBall
    simp only [Metric.mem_closedBall, dist_zero_right]
    change ‖z‖ ≤ 1 / 2
    linarith
  have hLb (z : ℂ) (hz : ‖z‖ ≤ 1 / 4) :
      laplacian (fun y ↦ b y * f y) z = laplacian f z := by
    have he : (fun y ↦ b y * f y) =ᶠ[𝓝 z] f := by
      filter_upwards [b.eventuallyEq_one_of_mem_ball (x := z) (by
        simp only [Metric.mem_ball, dist_zero_right]
        change ‖z‖ < 1 / 2
        linarith)] with w hw
      change b w = 1 at hw
      rw [hw, one_mul]
    exact (laplacian_congr_nhds he).eq_of_nhds
  have hLeft : (∫ z : ℂ, costaPlaneLocalizedLogPotential z * laplacian (fun y ↦ b y * f y) z) =
      ∫ z : ℂ, costaPlaneLocalizedLogPotential z * laplacian f z := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun z ↦ by
      dsimp only
      by_cases hz : ‖z‖ ≤ 1 / 4
      · rw [hLb z hz]
      · rw [costaPlaneLocalizedLogPotential_zero_outside z (lt_of_not_ge hz).le, zero_mul, zero_mul])
  have hRight : (∫ z : ℂ, costaPlaneLogResidual z * (b z * f z)) =
      ∫ z : ℂ, costaPlaneLogResidual z * f z := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun z ↦ by
      dsimp only
      by_cases hz : ‖z‖ ≤ 1 / 4
      · rw [hb1 z hz, one_mul]
      · rw [costaPlaneLogResidual_zero_outside z (lt_of_not_ge hz), zero_mul, zero_mul])
  have h := costaPlaneLocalizedLogPotential_distributional_laplacian (fun z ↦ b z * f z)
    (b.contDiff.mul hf) (b.hasCompactSupport.mul_right (f' := f))
  rw [hLeft, hRight, hb0, one_mul] at h
  exact h

end SteklovLean.Costa
