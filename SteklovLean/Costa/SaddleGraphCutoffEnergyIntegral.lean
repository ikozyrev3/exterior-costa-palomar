module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import SteklovLean.Costa.LocalGraphC2Immersion
public import SteklovLean.Costa.SaddleGraphIntrinsicRadiusGradient
public import SteklovLean.ImmersionPullbackMetric

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.ImmersionCoordinateGradient
end SteklovLean.ImmersionCoordinateGradient

@[expose] public section

/-!
# Coordinate energy of the Costa logarithmic cutoff

The intrinsic cutoff energy is expressed here using the inverse of the actual
graph metric matrix. This makes its coordinate representative measurable and
allows the pointwise annular estimate to be integrated against the canonical
induced area measure.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open Bundle Manifold
open SteklovLean.ImmersionCoordinateGradient
open SteklovLean.ImmersionPullbackMetric
open scoped Manifold RealInnerProductSpace Topology

namespace SteklovLean.Costa

local notation "J" => 𝓘(ℝ, ℂ)


/-- On a smaller actual saddle-graph disk, both the slope and height are at
most half the horizontal scale. These strict margins make ambient-radius
levels regular away from the saddle. -/
theorem costaIndex_saddleGraph_small_slope_height_bounds :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ ball (0 : ℂ) R,
      DifferentiableAt ℝ saddleGraphHeight z ∧
      ‖fderiv ℝ saddleGraphHeight z‖ ≤ (1 / 2 : ℝ) ∧
      |saddleGraphHeight z| ≤ (1 / 2 : ℝ) * ‖z‖ := by
  have hgradCont : ContinuousAt (fun z : ℂ ↦ fderiv ℝ saddleGraphHeight z) 0 :=
    (contDiffAt_saddleGraphHeight 2).continuousAt_fderiv (by norm_num)
  have hnormCont : ContinuousAt (fun z : ℂ ↦ ‖fderiv ℝ saddleGraphHeight z‖) 0 :=
    hgradCont.norm
  have hzero : ‖fderiv ℝ saddleGraphHeight 0‖ < (1 / 2 : ℝ) := by
    rw [fderiv_saddleGraphHeight_zero]
    norm_num
  have hsmall : ∀ᶠ z : ℂ in 𝓝 0,
      ‖fderiv ℝ saddleGraphHeight z‖ ≤ (1 / 2 : ℝ) :=
    (hnormCont.eventually (gt_mem_nhds hzero)).mono fun _ h ↦ h.le
  have hdifferentiable : ∀ᶠ z : ℂ in 𝓝 0,
      DifferentiableAt ℝ saddleGraphHeight z := by
    filter_upwards [analyticAt_saddleGraphHeight.eventually_analyticAt] with z hz
    exact hz.differentiableAt
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.mp
    (hsmall.and hdifferentiable)
  refine ⟨R, hR, fun z hz ↦ ?_⟩
  have hdata := hball (by simpa only [Metric.mem_ball] using hz)
  have hdiff := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun w hw ↦ (hball (by simpa only [Metric.mem_ball] using hw)).2)
    (fun w hw ↦ (hball (by simpa only [Metric.mem_ball] using hw)).1)
    (convex_ball (0 : ℂ) R) (mem_ball_self hR) hz
  have hheight : |saddleGraphHeight z| ≤ (1 / 2 : ℝ) * ‖z‖ := by
    simpa [saddleGraphHeight_zero, Real.norm_eq_abs] using hdiff
  exact ⟨hdata.2, hdata.1, hheight⟩

/-- The actual ambient radius on the Costa graph increases strictly along
every ray from the saddle inside the small disk. The derivative calculation
uses the genuine graph immersion and the local slope and height bounds. -/
theorem costaIndex_saddleGraph_ambientRadius_deriv_ray_pos
    {R : ℝ}
    (hlocal : ∀ z ∈ ball (0 : ℂ) R,
      DifferentiableAt ℝ saddleGraphHeight z ∧
      ‖fderiv ℝ saddleGraphHeight z‖ ≤ (1 / 2 : ℝ) ∧
      |saddleGraphHeight z| ≤ (1 / 2 : ℝ) * ‖z‖)
    (z e : ℂ) (t : ℝ) (hz : z = t • e) (he : ‖e‖ = 1)
    (ht : 0 < t) (hzball : z ∈ ball (0 : ℂ) R) :
    0 < fderiv ℝ (fun w : ℂ ↦ ‖saddleGraphEuclideanPosition w‖) z e := by
  have hnormz : ‖z‖ = t := by
    rw [hz, norm_smul, Real.norm_eq_abs, abs_of_pos ht, he]
    simp
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hnormz
    have htzero : 0 = t := by simpa using hnormz
    exact (ne_of_gt ht) htzero.symm
  have hdiff := (hlocal z hzball).1
  have hrad := hasFDerivAt_saddleGraphAmbientRadius z hz0 hdiff
  have hEval := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L e) hrad.fderiv
  have hformula :
      fderiv ℝ (fun w : ℂ ↦ ‖saddleGraphEuclideanPosition w‖) z e =
        ‖saddleGraphEuclideanPosition z‖⁻¹ *
          (z.re * e.re + z.im * e.im +
            saddleGraphHeight z * fderiv ℝ saddleGraphHeight z e) := by
    calc
      _ = ‖saddleGraphEuclideanPosition z‖⁻¹ *
          inner ℝ (saddleGraphEuclideanPosition z)
            (graphAmbientEquiv (e, fderiv ℝ saddleGraphHeight z e)) := by
        simpa [openGraphDifferential, saddleGraphEuclideanPosition,
          ContinuousLinearMap.comp_apply, innerSL_apply_apply] using hEval
      _ = _ := by rw [saddleGraphEuclideanPosition, inner_graphAmbientEquiv]
  have hradial : z.re * e.re + z.im * e.im = t := by
    have hinner : inner ℝ z e = z.re * e.re + z.im * e.im := by
      rw [Complex.inner]
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    calc
      z.re * e.re + z.im * e.im = inner ℝ z e := hinner.symm
      _ = inner ℝ (t • e) e := by rw [hz]
      _ = t := by rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
  have hgrad := (hlocal z hzball).2.1
  have hderiv_abs : |fderiv ℝ saddleGraphHeight z e| ≤ (1 / 2 : ℝ) := by
    calc
      |fderiv ℝ saddleGraphHeight z e| = ‖fderiv ℝ saddleGraphHeight z e‖ :=
        (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ saddleGraphHeight z‖ * ‖e‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (1 / 2 : ℝ) := by simpa [he] using hgrad
  have hheight := (hlocal z hzball).2.2
  have hprod :
      -(t / 4 : ℝ) ≤ saddleGraphHeight z * fderiv ℝ saddleGraphHeight z e := by
    have hprod_abs :
        |saddleGraphHeight z * fderiv ℝ saddleGraphHeight z e| ≤ t / 4 := by
      rw [abs_mul]
      calc
        |saddleGraphHeight z| * |fderiv ℝ saddleGraphHeight z e| ≤
            (t / 2) * (1 / 2) := by gcongr; nlinarith [hheight, hnormz]
        _ = t / 4 := by ring
    exact (abs_le.mp hprod_abs).1
  have hnum :
      0 < z.re * e.re + z.im * e.im +
        saddleGraphHeight z * fderiv ℝ saddleGraphHeight z e := by
    rw [hradial]
    linarith
  have hpos : 0 < ‖saddleGraphEuclideanPosition z‖ := by
    exact norm_pos_iff.mpr
      (saddleGraphEuclideanPosition_ne_zero_of_ne_zero z hz0)
  rw [hformula]
  exact mul_pos (inv_pos.mpr hpos) hnum

/-- Along each unit ray, the ambient radius of the actual graph is strictly
increasing on the whole small disk. Consequently an ambient-radius level can
meet a ray at most once there. -/
theorem costaIndex_saddleGraph_ambientRadius_strictMonoOn_ray
    {R : ℝ}
    (hlocal : ∀ z ∈ ball (0 : ℂ) R,
      DifferentiableAt ℝ saddleGraphHeight z ∧
      ‖fderiv ℝ saddleGraphHeight z‖ ≤ (1 / 2 : ℝ) ∧
      |saddleGraphHeight z| ≤ (1 / 2 : ℝ) * ‖z‖)
    (e : ℂ) (he : ‖e‖ = 1) :
    StrictMonoOn (fun t : ℝ ↦ ‖saddleGraphEuclideanPosition (t • e)‖)
      (Ioo 0 R) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 R)
  · intro t ht
    have ht' : t ∈ Ioo 0 R := ht
    let z : ℂ := t • e
    have hzt : ‖z‖ = t := by simp [z, Real.norm_eq_abs, he, abs_of_pos ht'.1]
    have hzball : z ∈ ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right, hzt]
      exact ht'.2
    have hz0 : z ≠ 0 := by
      intro hz
      have htzero : 0 = t := by simpa [hz] using hzt
      exact (ne_of_gt ht'.1) htzero.symm
    have hrad := hasFDerivAt_saddleGraphAmbientRadius z hz0 (hlocal z hzball).1
    have hradcont := hrad.continuousAt
    have hlinecont : ContinuousAt (fun s : ℝ ↦ s • e) t := by fun_prop
    have hzline : (fun s : ℝ ↦ s • e) t = z := by rfl
    exact ContinuousAt.continuousWithinAt (s := Ioo 0 R)
      (hradcont.comp_of_eq hlinecont hzline)
  · intro t ht
    have ht' : t ∈ Ioo 0 R := interior_subset ht
    let z : ℂ := t • e
    have hzt : ‖z‖ = t := by simp [z, Real.norm_eq_abs, he, abs_of_pos ht'.1]
    have hzball : z ∈ ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right, hzt]
      exact ht'.2
    have hderiv := costaIndex_saddleGraph_ambientRadius_deriv_ray_pos
      hlocal z e t (by dsimp [z]) he ht'.1 hzball
    have hz0 : z ≠ 0 := by
      intro hz
      have htzero : 0 = t := by simpa [hz] using hzt
      exact (ne_of_gt ht'.1) htzero.symm
    have hline : HasDerivAt (fun s : ℝ ↦ s • e) e t := by
      simpa using (hasDerivAt_id t).smul_const e
    have hrad := hasFDerivAt_saddleGraphAmbientRadius z hz0 (hlocal z hzball).1
    have hcomp := hrad.comp_hasDerivAt t hline
    have hEval := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L e) hrad.fderiv
    have hcurve : HasDerivAt (fun s : ℝ ↦
        ‖saddleGraphEuclideanPosition (s • e)‖)
        (fderiv ℝ (fun w : ℂ ↦ ‖saddleGraphEuclideanPosition w‖) z e) t := by
      apply hcomp.congr_deriv
      simpa [z] using hEval.symm
    rw [hcurve.deriv]
    exact hderiv


local instance saddleGraphRiemannianBundleForCutoffIntegral :
    RiemannianBundle (fun q : saddleGraphDomain => TangentSpace J q) := by
  let g := SteklovLean.ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric
    saddleGraphC2Immersion
  exact ⟨g.toRiemannianMetric⟩

local instance saddleGraphContinuousRiemannianBundleForCutoffIntegral :
    IsContinuousRiemannianBundle ℂ (fun q : saddleGraphDomain => TangentSpace J q) := by
  let g := SteklovLean.ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric
    saddleGraphC2Immersion
  exact ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩


end SteklovLean.Costa


