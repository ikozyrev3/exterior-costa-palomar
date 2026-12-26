module

public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import SteklovLean.Costa.PlaneLogCancellation
public import SteklovLean.Costa.PlaneLogDensityMass

@[expose] public section

/-! Actual smooth logarithmic Hessian and its trace-free/isotropic splitting. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory InnerProductSpace Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal

set_option backward.isDefEq.respectTransparency false in
local instance costaRegularizedHessianNormedGroup : NormedAddCommGroup (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

set_option backward.isDefEq.respectTransparency false in
local instance costaRegularizedHessianNormedSpace : NormedSpace ℝ (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

def costaPlaneRegularizedLogHessian (t : ℝ) (z : ℂ) : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  fderiv ℝ (costaPlaneRegularizedLogGradient t) z

set_option backward.isDefEq.respectTransparency false in
def costaPlaneRegularizedLogTracelessHessian (t : ℝ) (z : ℂ) : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  costaPlaneRegularizedLogHessian t z - (costaPlaneLogDensity t z / 2) • (show ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) from innerSL ℝ)

lemma costaPlaneRegularizedLogHessian_continuous (t : ℝ) (ht : 0 < t) :
    Continuous (costaPlaneRegularizedLogHessian t) := by
  have hG : ContDiff ℝ 1 (costaPlaneRegularizedLogGradient t) := by
    rw [← costaPlaneRegularizedLogPotential_fderiv t ht]
    exact (costaPlaneRegularizedLogPotential_contDiff t ht).fderiv_right (by simp)
  exact hG.continuous_fderiv (by norm_num)

lemma costaPlaneRegularizedLogTracelessHessian_continuous (t : ℝ) (ht : 0 < t) :
    Continuous (costaPlaneRegularizedLogTracelessHessian t) := by
  have hρ : Continuous (costaPlaneLogDensity t) := by
    unfold costaPlaneLogDensity
    have hn : ∀ z : ℂ, (t + ‖z‖ ^ 2) ^ 2 ≠ 0 := fun z ↦ pow_ne_zero 2
      (ne_of_gt (add_pos_of_pos_of_nonneg ht (sq_nonneg ‖z‖)))
    fun_prop
  exact (costaPlaneRegularizedLogHessian_continuous t ht).sub ((hρ.div_const 2).smul continuous_const)

lemma costaPlaneRegularizedLogTracelessHessian_apply (t : ℝ) (ht : 0 < t) (z v w : ℂ) :
    costaPlaneRegularizedLogTracelessHessian t z v w = (2 * Real.pi)⁻¹ *
      ((‖z‖ ^ 2) * (t + ‖z‖ ^ 2)⁻¹ ^ 2 * inner ℝ v w -
        2 * (t + ‖z‖ ^ 2)⁻¹ ^ 2 * inner ℝ z v * inner ℝ z w) := by
  have hs : t + ‖z‖ ^ 2 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg ht (sq_nonneg ‖z‖))
  change fderiv ℝ (costaPlaneRegularizedLogGradient t) z v w -
    (costaPlaneLogDensity t z / 2) * inner ℝ v w = _
  rw [costaPlaneRegularizedLogHessian_apply t ht]
  unfold costaPlaneLogDensity
  field_simp
  ring

lemma costaPlaneRegularizedLogTracelessHessian_quarterTurn (t : ℝ) (ht : 0 < t) (z : ℂ) :
    costaPlaneRegularizedLogTracelessHessian t (Complex.I * z) =
      -costaPlaneRegularizedLogTracelessHessian t z := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change costaPlaneRegularizedLogTracelessHessian t (Complex.I * z) v w =
    -costaPlaneRegularizedLogTracelessHessian t z v w
  rw [costaPlaneRegularizedLogTracelessHessian_apply t ht, costaPlaneRegularizedLogTracelessHessian_apply t ht]
  have hn : ‖Complex.I * z‖ = ‖z‖ := by simp
  rw [hn]
  have hQ := costaPlaneQuarterTurn_inner_identity z v w
  linear_combination -2 * (2 * Real.pi)⁻¹ * (t + ‖z‖ ^ 2)⁻¹ ^ 2 * hQ


lemma costaPlaneRegularizedLogTracelessHessian_radial_factor (t : ℝ) (ht : 0 < t) {z : ℂ} (hz : z ≠ 0) :
    costaPlaneRegularizedLogTracelessHessian t z =
      (‖z‖ ^ 4 / (t + ‖z‖ ^ 2) ^ 2) • costaPlaneLogHessian z := by
  ext v w
  change costaPlaneRegularizedLogTracelessHessian t z v w =
    (‖z‖ ^ 4 / (t + ‖z‖ ^ 2) ^ 2) * costaPlaneLogHessian z v w
  rw [costaPlaneRegularizedLogTracelessHessian_apply t ht, costaPlaneLogHessian_apply hz]
  field_simp

lemma costaPlaneRegularizedLogTracelessHessian_factor_bounds (t : ℝ) (ht : 0 < t) (z : ℂ) :
    0 ≤ ‖z‖ ^ 4 / (t + ‖z‖ ^ 2) ^ 2 ∧ ‖z‖ ^ 4 / (t + ‖z‖ ^ 2) ^ 2 ≤ 1 := by
  have hs : 0 < (t + ‖z‖ ^ 2) ^ 2 := sq_pos_of_pos (add_pos_of_pos_of_nonneg ht (sq_nonneg ‖z‖))
  constructor
  · positivity
  · apply (div_le_one hs).mpr
    nlinarith [sq_nonneg ‖z‖, sq_nonneg t]


lemma costaPlaneRegularizedLogTracelessHessian_closedBall_integral_zero
    (t : ℝ) (ht : 0 < t) (R : ℝ) :
    ∫ z in Metric.closedBall (0 : ℂ) R, costaPlaneRegularizedLogTracelessHessian t z = 0 := by
  let F := (Metric.closedBall (0 : ℂ) R).indicator (costaPlaneRegularizedLogTracelessHessian t)
  have hI := costaPlaneQuarterTurnIsometry.measurePreserving.integral_comp
    costaPlaneQuarterTurnIsometry.toHomeomorph.measurableEmbedding F
  have he : (fun z ↦ F (costaPlaneQuarterTurnIsometry z)) = -F := by
    funext z
    have hm : costaPlaneQuarterTurnIsometry z ∈ Metric.closedBall (0 : ℂ) R ↔
        z ∈ Metric.closedBall (0 : ℂ) R := by
      simp only [Metric.mem_closedBall, dist_zero_right, costaPlaneQuarterTurnIsometry.norm_map]
    by_cases hz : z ∈ Metric.closedBall (0 : ℂ) R
    · change (Metric.closedBall (0 : ℂ) R).indicator _ _ = -F z
      rw [Set.indicator_of_mem (hm.mpr hz)]
      change costaPlaneRegularizedLogTracelessHessian t (Complex.I * z) =
        -(Metric.closedBall (0 : ℂ) R).indicator _ z
      rw [Set.indicator_of_mem hz]
      exact costaPlaneRegularizedLogTracelessHessian_quarterTurn t ht z
    · change (Metric.closedBall (0 : ℂ) R).indicator _ _ =
        -(Metric.closedBall (0 : ℂ) R).indicator _ z
      rw [Set.indicator_of_notMem (not_iff_not.mpr hm |>.mpr hz), Set.indicator_of_notMem hz, neg_zero]
  have hneg : (∫ z, F (costaPlaneQuarterTurnIsometry z)) = -(∫ z, F z) := by
    rw [he]
    exact integral_neg F
  have hh := eq_neg_iff_add_eq_zero.mp (hI.symm.trans hneg)
  rw [← integral_indicator measurableSet_closedBall]
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  have h := congrArg (fun A : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) ↦ A v w) hh
  change (∫ z, F z) v w + (∫ z, F z) v w = 0 at h
  change (∫ z, F z) v w = 0
  linarith

lemma costaPlaneRegularizedLogTracelessHessian_tendsto {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun t : ℝ ↦ costaPlaneRegularizedLogTracelessHessian t z)
      (𝓝[>] 0) (𝓝 (costaPlaneLogHessian z)) := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hc : ContinuousAt (fun t : ℝ ↦ ‖z‖ ^ 4 / (t + ‖z‖ ^ 2) ^ 2) 0 := by
    fun_prop (disch := positivity)
  have hv : ‖z‖ ^ 4 / ((0 : ℝ) + ‖z‖ ^ 2) ^ 2 = 1 := by
    simp only [zero_add, ← pow_mul]
    exact div_self (pow_ne_zero 4 hn)
  have hc' : Tendsto (fun t : ℝ ↦ ‖z‖ ^ 4 / (t + ‖z‖ ^ 2) ^ 2) (𝓝[>] 0)
      (𝓝 (‖z‖ ^ 4 / ((0 : ℝ) + ‖z‖ ^ 2) ^ 2)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  have h := hc'.smul_const (costaPlaneLogHessian z)
  rw [hv, one_smul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (costaPlaneRegularizedLogTracelessHessian_radial_factor t ht hz).symm


lemma costaPlaneRegularizedLogTracelessHessian_integral_eq_compensated
    (f : ℂ → ℝ) (hf : Continuous f) (x : ℂ) (t : ℝ) (ht : 0 < t) (R : ℝ) :
    (∫ z in Metric.closedBall (0 : ℂ) R,
      f (x-z) • costaPlaneRegularizedLogTracelessHessian t z) =
    ∫ z in Metric.closedBall (0 : ℂ) R,
      (f (x-z) - f x) • costaPlaneRegularizedLogTracelessHessian t z := by
  have hi : IntegrableOn (fun z : ℂ ↦ f (x-z) • costaPlaneRegularizedLogTracelessHessian t z)
      (Metric.closedBall (0 : ℂ) R) :=
    (((hf.comp (continuous_const.sub continuous_id)).smul
      (costaPlaneRegularizedLogTracelessHessian_continuous t ht)).continuousOn).integrableOn_compact
      (isCompact_closedBall 0 R)
  have hj : IntegrableOn (fun z : ℂ ↦ (f x) • costaPlaneRegularizedLogTracelessHessian t z)
      (Metric.closedBall (0 : ℂ) R) :=
    ((continuous_const : Continuous (fun _ : ℂ ↦ f x)).smul (costaPlaneRegularizedLogTracelessHessian_continuous t ht)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)
  simp_rw [sub_smul]
  rw [integral_sub hi hj, integral_smul,
    costaPlaneRegularizedLogTracelessHessian_closedBall_integral_zero t ht R, smul_zero, sub_zero]


end SteklovLean.Costa
