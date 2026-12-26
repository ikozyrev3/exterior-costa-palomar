module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import SteklovLean.Costa.LocalGraphC2Immersion
public import SteklovLean.ImmersionPullbackMetric

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.ImmersionCoordinateGradient
end SteklovLean.ImmersionCoordinateGradient

@[expose] public section

noncomputable section
open MeasureTheory Set Metric Filter
open Bundle
open Manifold
open scoped Topology
namespace SteklovLean.Costa

/-- The inverse-square radial weight is integrable on every planar annulus
whose inner radius is positive. -/
theorem costaIndex_inv_norm_sq_integrableOn_annulus
    (a b : ℝ) (ha : 0 < a) :
    IntegrableOn (fun z : ℂ => (‖z‖ ^ 2)⁻¹)
      {z | a < ‖z‖ ∧ ‖z‖ < b} (volume : Measure ℂ) := by
  let A : Set ℂ := {z | a < ‖z‖ ∧ ‖z‖ < b}
  have hA : MeasurableSet A := by
    dsimp [A]
    exact (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hfinite : volume A ≠ ⊤ := by
    apply ne_of_lt
    calc
      volume A ≤ volume (ball (0 : ℂ) (b + 1)) := by
        apply measure_mono
        intro z hz
        have hb : ‖z‖ < b := hz.2
        simpa only [Metric.mem_ball, dist_zero_right] using
          lt_trans hb (by linarith : b < b + 1)
      _ < ⊤ := measure_ball_lt_top
  have hmeas : Measurable (fun z : ℂ => (‖z‖ ^ 2)⁻¹) := by fun_prop
  apply Measure.integrableOn_of_bounded hfinite hmeas.aestronglyMeasurable
    (M := (a ^ 2)⁻¹)
  filter_upwards [ae_restrict_mem hA] with z hz
  have hnorm : 0 ≤ ‖z‖ := norm_nonneg z
  have hsquare : a ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [hz.1]
  have hden : 0 < a ^ 2 := sq_pos_of_pos ha
  have hbound : (‖z‖ ^ 2)⁻¹ ≤ (a ^ 2)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hden hsquare
  have hnonneg : 0 ≤ (‖z‖ ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hbound


open SteklovLean.ImmersionPullbackMetric
open SteklovLean.ImmersionCoordinateGradient
open scoped Bundle Manifold RealInnerProductSpace
local notation "J" => 𝓘(ℝ, ℂ)
local notation "b" => Complex.basisOneI

local instance saddleGraphRiemannianBundleForIntegrated :
    RiemannianBundle (fun q : saddleGraphDomain => TangentSpace J q) := by
  let g := SteklovLean.ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric saddleGraphC2Immersion
  exact ⟨g.toRiemannianMetric⟩

local instance saddleGraphContinuousRiemannianBundleForIntegrated :
    IsContinuousRiemannianBundle ℂ (fun q : saddleGraphDomain => TangentSpace J q) := by
  let g := SteklovLean.ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric saddleGraphC2Immersion
  exact ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩


end SteklovLean.Costa


