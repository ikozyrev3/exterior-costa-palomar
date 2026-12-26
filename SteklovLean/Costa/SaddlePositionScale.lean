module

public import SteklovLean.Costa.EuclideanParametrization

@[expose] public section

/-! Actual Euclidean position scale near the Costa saddle, before the global
cutoff weight and the geometric shrinking-hole domain are assembled. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set
open scoped Topology ContDiff

lemma costaEuclideanDifferential_omega_apply (v : ℂ) :
    costaEuclideanDifferential omega v = WithLp.toLp 2 ![Real.pi*v.re, Real.pi*v.im, 0] := by
  change costaAmbientCoordinates (saddleRealDifferential omega v) = _
  rw [saddleRealDifferential_omega_apply]
  rfl

lemma costaEuclideanDifferential_omega_norm (v : ℂ) :
    ‖costaEuclideanDifferential omega v‖ = Real.pi*‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg Real.pi_pos.le (norm_nonneg v))).mp
  rw [costaEuclideanDifferential_omega_apply]
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, mul_pow,
    Complex.sq_norm, Complex.normSq_apply]
  ring

lemma costaEuclideanDifferential_omega_opNorm_le : ‖costaEuclideanDifferential omega‖ ≤ Real.pi := by
  exact ContinuousLinearMap.opNorm_le_bound (costaEuclideanDifferential omega) Real.pi_pos.le
    (fun v ↦ (costaEuclideanDifferential_omega_norm v).le)

lemma costaEuclideanPositionScale_eventually_bounds :
    ∀ᶠ z in 𝓝 omega,
      (Real.pi/2)*‖z-omega‖ ≤ ‖costaEuclideanCover z‖ ∧
        ‖costaEuclideanCover z‖ ≤ (3*Real.pi/2)*‖z-omega‖ := by
  have h := (hasFDerivAt_costaEuclideanCover omega_mem_costaRegularParameters).isLittleO.bound
    (show 0 < Real.pi/2 by positivity)
  simp only [costaEuclideanCover_omega, sub_zero] at h
  filter_upwards [h] with z hz
  have hl := norm_le_norm_sub_add (costaEuclideanDifferential omega (z-omega)) (costaEuclideanCover z)
  have hu := norm_le_norm_sub_add (costaEuclideanCover z) (costaEuclideanDifferential omega (z-omega))
  have hn := costaEuclideanDifferential_omega_norm (z-omega)
  rw [norm_sub_rev] at hl
  constructor <;> linarith

lemma costaEuclideanPositionScale_exists_radius :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ ball omega R,
      z ∈ costaRegularParameters ∧
      (Real.pi/2)*‖z-omega‖ ≤ ‖costaEuclideanCover z‖ ∧
        ‖costaEuclideanCover z‖ ≤ (3*Real.pi/2)*‖z-omega‖ := by
  have h := costaEuclideanPositionScale_eventually_bounds.and
    (isOpen_costaRegularParameters.mem_nhds omega_mem_costaRegularParameters)
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨R, hR, fun z hz ↦ ?_⟩
  have hp := hball (by simpa only [Metric.mem_ball] using hz)
  exact ⟨hp.2, hp.1⟩


lemma costaEuclideanPositionScale_exists_local_control :
    ∃ R : ℝ, 0 < R ∧
      (∀ z ∈ ball omega R, z ∈ costaRegularParameters ∧
        (Real.pi/2)*‖z-omega‖ ≤ ‖costaEuclideanCover z‖ ∧
          ‖costaEuclideanCover z‖ ≤ (3*Real.pi/2)*‖z-omega‖) ∧
      (∀ z ∈ ball omega R, ∀ t ∈ ball omega R,
        |‖costaEuclideanCover z‖-‖costaEuclideanCover t‖| ≤ 2*Real.pi*‖z-t‖) := by
  have hc : ContinuousAt (fun z ↦ ‖fderiv ℝ costaEuclideanCover z‖) omega :=
    ((contDiffAt_costaEuclideanCover omega_mem_costaRegularParameters).continuousAt_fderiv (by norm_num)).norm
  have hD0 : ‖fderiv ℝ costaEuclideanCover omega‖ < 2*Real.pi := by
    rw [fderiv_costaEuclideanCover omega_mem_costaRegularParameters]
    linarith [costaEuclideanDifferential_omega_opNorm_le, Real.pi_pos]
  have hD : ∀ᶠ z in 𝓝 omega, ‖fderiv ℝ costaEuclideanCover z‖ ≤ 2*Real.pi :=
    (hc.eventually (gt_mem_nhds hD0)).mono (fun _ h ↦ h.le)
  have hreg : ∀ᶠ z in 𝓝 omega, z ∈ costaRegularParameters :=
    isOpen_costaRegularParameters.mem_nhds omega_mem_costaRegularParameters
  obtain ⟨R, hR, hb⟩ := Metric.eventually_nhds_iff.mp
    (hD.and (costaEuclideanPositionScale_eventually_bounds.and hreg))
  have hball (z : ℂ) (hz : z ∈ ball omega R) := hb (by simpa only [Metric.mem_ball] using hz)
  refine ⟨R, hR, fun z hz ↦ ⟨(hball z hz).2.2, (hball z hz).2.1⟩, ?_⟩
  intro z hz t ht
  calc
    _ ≤ ‖costaEuclideanCover z-costaEuclideanCover t‖ := abs_norm_sub_norm_le _ _
    _ ≤ _ := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun y hy ↦ (hasFDerivAt_costaEuclideanCover (hball y hy).2.2).differentiableAt)
      (fun y hy ↦ (hball y hy).1) (convex_ball omega R) ht hz


end SteklovLean.Costa
