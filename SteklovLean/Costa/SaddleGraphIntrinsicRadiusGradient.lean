module

public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import SteklovLean.Costa.OpenGraphSecondFundamental
public import SteklovLean.Costa.SaddleSphereGradientField

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.ImmersionCoordinateGradient
end SteklovLean.ImmersionCoordinateGradient
namespace SteklovLean.ImmersionInducedMetric
end SteklovLean.ImmersionInducedMetric
namespace SteklovLean.ImmersionNormalProjection
end SteklovLean.ImmersionNormalProjection
namespace SteklovLean.ImmersionPullbackMetric
end SteklovLean.ImmersionPullbackMetric

@[expose] public section

/-!
# The intrinsic gradient of ambient radius on the Costa saddle graph

The ambient-radius function has a genuine Riemannian gradient for the pullback metric of the
actual graph immersion. It is the lift of the tangential projection of the ambient radial unit
vector, so its intrinsic norm is at most one.
-/

noncomputable section

namespace SteklovLean.Costa

open Manifold
open SteklovLean.ImmersionCoordinateGradient
open SteklovLean.ImmersionInducedMetric
open SteklovLean.ImmersionNormalProjection
open SteklovLean.ImmersionPullbackMetric
open scoped Manifold RealInnerProductSpace

lemma saddleGraphEuclideanPosition_ne_zero_of_ne_zero
    (q : ℂ) (hq : q ≠ 0) : saddleGraphEuclideanPosition q ≠ 0 := by
  intro hz
  have hmapped : graphAmbientEquiv (q, saddleGraphHeight q) = graphAmbientEquiv (0, 0) := by
    simpa [saddleGraphEuclideanPosition] using hz
  have hp := graphAmbientEquiv.injective hmapped
  exact hq (congrArg Prod.fst hp)

/-- The derivative of ambient radius along the actual saddle graph, written as
pairing with the unit ambient radial vector. -/
theorem hasFDerivAt_saddleGraphAmbientRadius
    (q : ℂ) (hq : q ≠ 0)
    (hdiff : DifferentiableAt ℝ saddleGraphHeight q) :
    HasFDerivAt (fun z : ℂ => ‖saddleGraphEuclideanPosition z‖)
      (‖saddleGraphEuclideanPosition q‖⁻¹ •
        (innerSL ℝ (saddleGraphEuclideanPosition q)).comp
          (openGraphDifferential (fderiv ℝ saddleGraphHeight q))) q := by
  have hposition : HasFDerivAt (fun z : ℂ => saddleGraphEuclideanPosition z)
      (openGraphDifferential (fderiv ℝ saddleGraphHeight q)) q := by
    simpa [saddleGraphEuclideanPosition] using hasFDerivAt_openGraphReading hdiff
  have hposition_ne := saddleGraphEuclideanPosition_ne_zero_of_ne_zero q hq
  have hposition_pos : 0 < ‖saddleGraphEuclideanPosition q‖ :=
    norm_pos_iff.mpr hposition_ne
  have hroot := hposition.norm_sq.sqrt
    (ne_of_gt (sq_pos_of_pos hposition_pos))
  have heq : (fun z : ℂ => Real.sqrt (‖saddleGraphEuclideanPosition z‖ ^ 2)) =
      (fun z => ‖saddleGraphEuclideanPosition z‖) := by
    funext z
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have h' := hroot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z =>
    (congrFun heq z).symm)
  have hroot_value : Real.sqrt (‖saddleGraphEuclideanPosition q‖ ^ 2) =
      ‖saddleGraphEuclideanPosition q‖ := by
    rw [Real.sqrt_sq_eq_abs, abs_of_pos hposition_pos]
  rw [hroot_value] at h'
  have hcoeff :
      (1 / (2 * ‖saddleGraphEuclideanPosition q‖)) •
          (2 • ((innerSL ℝ (saddleGraphEuclideanPosition q)).comp
            (openGraphDifferential (fderiv ℝ saddleGraphHeight q)))) =
        ‖saddleGraphEuclideanPosition q‖⁻¹ •
          ((innerSL ℝ (saddleGraphEuclideanPosition q)).comp
            (openGraphDifferential (fderiv ℝ saddleGraphHeight q))) := by
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    field_simp [ne_of_gt hposition_pos]
    ring
  exact h'.congr_fderiv hcoeff


end SteklovLean.Costa


