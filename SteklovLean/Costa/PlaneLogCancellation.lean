module

public import SteklovLean.Costa.PlaneLogPotential

@[expose] public section

/-! Scaling and genuine annular cancellation for the local Euclidean Hessian.
The bridge to the periodic Green kernel is not assumed. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace ContDiff

lemma costaPlaneQuarterTurn_inner_identity (z v w : ℂ) :
    inner ℝ (Complex.I * z) v * inner ℝ (Complex.I * z) w +
      inner ℝ z v * inner ℝ z w = ‖z‖ ^ 2 * inner ℝ v w := by
  rw [Complex.sq_norm]
  simp [Complex.inner, Complex.normSq_apply]
  ring

lemma costaPlaneLogHessian_quarterTurn {z : ℂ} (hz : z ≠ 0) :
    costaPlaneLogHessian (Complex.I * z) = -costaPlaneLogHessian z := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  have hi : Complex.I * z ≠ 0 := mul_ne_zero Complex.I_ne_zero hz
  change costaPlaneLogHessian (Complex.I * z) v w = -(costaPlaneLogHessian z v w)
  rw [costaPlaneLogHessian_apply hi, costaPlaneLogHessian_apply hz,
    norm_mul, Complex.norm_I, one_mul]
  have h := costaPlaneQuarterTurn_inner_identity z v w
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  field_simp [hn]
  nlinarith [h]


lemma costaPlaneLogHessian_continuousAt {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt costaPlaneLogHessian z := by
  have hd : ContDiffAt ℝ 1 costaPlaneLogGradient z := by
    change ContDiffAt ℝ 1 (fun w : ℂ ↦ (2 * Real.pi)⁻¹ • ((‖w‖ ^ 2)⁻¹ • innerSL ℝ w)) z
    exact (((contDiffAt_id.norm_sq ℝ).inv
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))).smul (innerSL ℝ).contDiff.contDiffAt).const_smul _
  exact (hd.fderiv_right (m := 0) (by norm_num)).continuousAt

def costaPlaneQuarterTurnIsometry : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := Complex.I * z
  invFun z := -Complex.I * z
  map_add' z w := by ring
  map_smul' c z := by simp [Algebra.smul_def]; ring
  left_inv z := by simp [← mul_assoc, Complex.I_mul_I]
  right_inv z := by simp [← mul_assoc, Complex.I_mul_I]
  norm_map' z := by
    change ‖Complex.I * z‖ = ‖z‖
    rw [norm_mul, Complex.norm_I, one_mul]

set_option backward.isDefEq.respectTransparency false in
local instance costaPlaneHessianNormedGroup : NormedAddCommGroup (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

def costaPlaneAnnulus (ρ R : ℝ) : Set ℂ := {z | ρ ≤ ‖z‖ ∧ ‖z‖ ≤ R}

lemma costaPlaneAnnulus_isCompact (ρ R : ℝ) : IsCompact (costaPlaneAnnulus ρ R) := by
  have he : costaPlaneAnnulus ρ R = Metric.closedBall (0 : ℂ) R \ Metric.ball 0 ρ := by
    ext z
    simp only [costaPlaneAnnulus, Set.mem_setOf_eq, Set.mem_diff, Metric.mem_closedBall,
      Metric.mem_ball, dist_zero_right, not_lt]
    exact and_comm
  rw [he]
  exact (isCompact_closedBall (0 : ℂ) R).diff Metric.isOpen_ball

lemma costaPlaneLogHessian_annulus_integrable (ρ R : ℝ) (hρ : 0 < ρ) :
    Integrable ((costaPlaneAnnulus ρ R).indicator costaPlaneLogHessian) volume := by
  have hc : ContinuousOn costaPlaneLogHessian (costaPlaneAnnulus ρ R) := by
    intro z hz
    have hz0 : z ≠ 0 := by intro h; subst z; exact (lt_irrefl (0 : ℝ)) (by simpa only [norm_zero] using hρ.trans_le hz.1)
    exact (costaPlaneLogHessian_continuousAt hz0).continuousWithinAt
  exact (integrable_indicator_iff (costaPlaneAnnulus_isCompact ρ R).isClosed.measurableSet).mpr
    (ContinuousOn.integrableOn_compact (costaPlaneAnnulus_isCompact ρ R) hc)

lemma costaPlaneLogHessian_annulus_quarterTurn (ρ R : ℝ) (hρ : 0 < ρ) :
    (fun z ↦ (costaPlaneAnnulus ρ R).indicator costaPlaneLogHessian (costaPlaneQuarterTurnIsometry z)) =
      -(costaPlaneAnnulus ρ R).indicator costaPlaneLogHessian := by
  funext z
  have hm : costaPlaneQuarterTurnIsometry z ∈ costaPlaneAnnulus ρ R ↔ z ∈ costaPlaneAnnulus ρ R := by
    simp only [costaPlaneAnnulus, Set.mem_setOf_eq, costaPlaneQuarterTurnIsometry.norm_map]
  by_cases hz : z ∈ costaPlaneAnnulus ρ R
  · have hz0 : z ≠ 0 := by intro h; subst z; exact (lt_irrefl (0 : ℝ)) (by simpa only [norm_zero] using hρ.trans_le hz.1)
    rw [Set.indicator_of_mem (hm.mpr hz), Pi.neg_apply, Set.indicator_of_mem hz]
    exact costaPlaneLogHessian_quarterTurn hz0
  · rw [Set.indicator_of_notMem (not_iff_not.mpr hm |>.mpr hz), Pi.neg_apply,
      Set.indicator_of_notMem hz]
    exact (neg_zero : -(0 : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) = 0).symm

lemma costaPlaneLogHessian_annulus_integral_zero (ρ R : ℝ) (hρ : 0 < ρ) :
    ∫ z, (costaPlaneAnnulus ρ R).indicator costaPlaneLogHessian z ∂volume = 0 := by
  let F := (costaPlaneAnnulus ρ R).indicator costaPlaneLogHessian
  have hI := costaPlaneQuarterTurnIsometry.measurePreserving.integral_comp
    costaPlaneQuarterTurnIsometry.toHomeomorph.measurableEmbedding F
  have he := costaPlaneLogHessian_annulus_quarterTurn ρ R hρ
  have hneg : (∫ z, F (costaPlaneQuarterTurnIsometry z) ∂volume) = -(∫ z, F z ∂volume) := by
    rw [show (fun z ↦ F (costaPlaneQuarterTurnIsometry z)) = -F from he]
    exact integral_neg F
  have hh := eq_neg_iff_add_eq_zero.mp (hI.symm.trans hneg)
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  have h := congrArg (fun A : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) ↦ A v w) hh
  change (∫ z, F z ∂volume) v w + (∫ z, F z ∂volume) v w = 0 at h
  change (∫ z, F z ∂volume) v w = 0
  linarith

end SteklovLean.Costa
