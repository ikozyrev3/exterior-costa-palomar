module

public import SteklovLean.Costa.PrincipalHessianAnnularSplit
public import SteklovLean.Costa.ShiftedHessianNearField

@[expose] public section

/-! Actual thin-annulus control of the boundary error in a shifted truncated Hessian. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter
open scoped Topology Classical

set_option backward.isDefEq.respectTransparency false in
local instance costaBoundaryHessianNormedGroup : NormedAddCommGroup (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

set_option backward.isDefEq.respectTransparency false in
local instance costaBoundaryHessianNormedSpace : NormedSpace ℝ (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

lemma costaPlaneAnnulus_real_volume (ρ R : ℝ) (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) :
    volume.real (costaPlaneAnnulus ρ R) = Real.pi * (R^2-ρ^2) := by
  have hR : 0 ≤ R := hρ.trans hρR
  have hsub : Metric.ball (0 : ℂ) ρ ⊆ Metric.closedBall 0 R :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hρR)
  have hfin : volume (Metric.closedBall (0 : ℂ) R) ≠ ⊤ :=
    (isCompact_closedBall (0 : ℂ) R).measure_lt_top.ne
  rw [costaPlaneAnnulus_eq_closedBall_sdiff_ball, measureReal_sdiff hsub measurableSet_ball hfin]
  simp only [Measure.real, Complex.volume_closedBall, Complex.volume_ball, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hR, ENNReal.toReal_ofReal hρ, ENNReal.coe_toReal, NNReal.coe_real_pi]
  ring

lemma costaPlaneBoundaryAnnulus_real_volume (R δ : ℝ) (hδ : 0 ≤ δ) (hRδ : δ ≤ R) :
    volume.real (costaPlaneAnnulus (R-δ) (R+δ)) = 4 * Real.pi * R * δ := by
  rw [costaPlaneAnnulus_real_volume (R-δ) (R+δ) (by linarith) (by linarith)]
  ring

lemma costaPlaneTruncationMismatch_geometry (R : ℝ) (h z : ℂ)
    (hm : ¬(z ∈ Metric.ball (0 : ℂ) R ↔ z-h ∈ Metric.ball (0 : ℂ) R)) :
    R-‖h‖ ≤ ‖z‖ ∧ ‖z‖ ≤ R+‖h‖ ∧ R-‖h‖ ≤ ‖z-h‖ := by
  have ht₁ := norm_sub_le z h
  have ht₂ := norm_le_norm_sub_add z h
  by_cases hz : z ∈ Metric.ball (0 : ℂ) R
  · have hw : z-h ∉ Metric.ball (0 : ℂ) R := by tauto
    have hn : ‖z‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    have hw' : R ≤ ‖z-h‖ := by simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hw
    constructor
    · linarith
    · constructor <;> linarith [norm_nonneg h]
  · have hw : z-h ∈ Metric.ball (0 : ℂ) R := by tauto
    have hn : R ≤ ‖z‖ := by simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hz
    have hw' : ‖z-h‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hw
    constructor
    · linarith [norm_nonneg h]
    · constructor <;> linarith

def costaPlaneTruncationBoundaryKernel (R : ℝ) (h z : ℂ) : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (Metric.ball (0 : ℂ) R).indicator (fun z ↦ costaPlaneLogHessian (z-h)) z -
    costaPlaneTruncatedLogHessian R (z-h)

lemma costaPlaneTruncationBoundaryKernel_norm (R : ℝ) (h z : ℂ) :
    ‖costaPlaneTruncationBoundaryKernel R h z‖ =
      if z ∈ Metric.ball (0 : ℂ) R ↔ z-h ∈ Metric.ball (0 : ℂ) R then 0 else ‖costaPlaneLogHessian (z-h)‖ := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) R <;> by_cases hw : z-h ∈ Metric.ball (0 : ℂ) R <;>
    simp [costaPlaneTruncationBoundaryKernel, costaPlaneTruncatedLogHessian, hz, hw]

lemma costaPlaneTruncationBoundaryKernel_stronglyMeasurable (R : ℝ) (h : ℂ) :
    StronglyMeasurable (costaPlaneTruncationBoundaryKernel R h) := by
  have hs : StronglyMeasurable (fun z : ℂ ↦ costaPlaneLogHessian (z-h)) :=
    costaPlaneLogHessian_stronglyMeasurable.comp_measurable (measurable_id.sub measurable_const)
  exact (hs.indicator measurableSet_ball).sub
    ((costaPlaneLogHessian_stronglyMeasurable.indicator measurableSet_ball).comp_measurable
      (measurable_id.sub measurable_const))

lemma costaPlaneLogHessian_norm_bound_away (R : ℝ) (hR : 0 < R) (w : ℂ) (hw : R/2 ≤ ‖w‖) :
    ‖costaPlaneLogHessian w‖ ≤ 12 * (2 * Real.pi)⁻¹ / R^2 := by
  have hp : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hw
  have hi : ‖w‖⁻¹ ≤ 2 / R := by
    have h := one_div_le_one_div_of_le (show 0 < R/2 by positivity) hw
    simpa [one_div, inv_div, div_eq_mul_inv] using h
  calc
    _ ≤ 3 * (2 * Real.pi)⁻¹ * (‖w‖^2)⁻¹ := costaPlaneLogHessian_norm_le (norm_pos_iff.mp hp)
    _ ≤ 3 * (2 * Real.pi)⁻¹ * (2/R)^2 := by
      rw [← inv_pow]
      gcongr
    _ = _ := by ring

lemma costaPlaneTruncationBoundaryKernel_norm_le (R : ℝ) (hR : 0 < R)
    (h z : ℂ) (hh : ‖h‖ ≤ R/2) :
    ‖costaPlaneTruncationBoundaryKernel R h z‖ ≤
      (costaPlaneAnnulus (R-‖h‖) (R+‖h‖)).indicator
        (fun _ ↦ 12 * (2 * Real.pi)⁻¹ / R^2) z := by
  rw [costaPlaneTruncationBoundaryKernel_norm]
  split_ifs with hm
  · exact Set.indicator_nonneg (fun _ _ ↦ by positivity) z
  · have hg := costaPlaneTruncationMismatch_geometry R h z hm
    have hz : z ∈ costaPlaneAnnulus (R-‖h‖) (R+‖h‖) := ⟨hg.1, hg.2.1⟩
    rw [Set.indicator_of_mem hz]
    exact costaPlaneLogHessian_norm_bound_away R hR (z-h) (by linarith [hg.2.2])

lemma costaPlaneBoundaryAnnulus_majorant_integrable (R : ℝ) (h : ℂ) :
    Integrable ((costaPlaneAnnulus (R-‖h‖) (R+‖h‖)).indicator
      (fun _ : ℂ ↦ 12 * (2 * Real.pi)⁻¹ / R^2)) := by
  have hc := costaPlaneAnnulus_isCompact (R-‖h‖) (R+‖h‖)
  exact (integrable_indicator_iff hc.measurableSet).mpr
    (continuous_const.continuousOn.integrableOn_compact hc)

lemma costaPlaneTruncationBoundaryKernel_integrable (R : ℝ) (hR : 0 < R)
    (h : ℂ) (hh : ‖h‖ ≤ R/2) : Integrable (costaPlaneTruncationBoundaryKernel R h) := by
  exact (costaPlaneBoundaryAnnulus_majorant_integrable R h).mono'
    (costaPlaneTruncationBoundaryKernel_stronglyMeasurable R h).aestronglyMeasurable
    (Filter.Eventually.of_forall (costaPlaneTruncationBoundaryKernel_norm_le R hR h · hh))

lemma costaPlaneTruncationBoundaryKernel_integral_norm_le (R : ℝ) (hR : 0 < R)
    (h : ℂ) (hh : ‖h‖ ≤ R/2) :
    (∫ z : ℂ, ‖costaPlaneTruncationBoundaryKernel R h z‖) ≤ 24 * ‖h‖ / R := by
  have hc := costaPlaneAnnulus_isCompact (R-‖h‖) (R+‖h‖)
  calc
    _ ≤ ∫ z : ℂ, (costaPlaneAnnulus (R-‖h‖) (R+‖h‖)).indicator
        (fun _ : ℂ ↦ 12 * (2 * Real.pi)⁻¹ / R^2) z :=
      integral_mono_ae (costaPlaneTruncationBoundaryKernel_integrable R hR h hh).norm
        (costaPlaneBoundaryAnnulus_majorant_integrable R h)
        (Filter.Eventually.of_forall (costaPlaneTruncationBoundaryKernel_norm_le R hR h · hh))
    _ = _ := by
      rw [integral_indicator_const _ hc.measurableSet,
        costaPlaneBoundaryAnnulus_real_volume R ‖h‖ (norm_nonneg h) (by linarith)]
      simp only [smul_eq_mul]
      field_simp <;> ring

end SteklovLean.Costa
