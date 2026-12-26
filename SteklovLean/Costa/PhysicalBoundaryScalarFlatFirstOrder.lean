module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import SteklovLean.Costa.ActualGTRobinPhysicalCurve

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Bundle
open scoped Topology ContDiff Manifold Bundle NNReal RealInnerProductSpace
set_option maxHeartbeats 4000000

/-- A first-order Hölder estimate along a smooth boundary curve transfers
to any of its genuine tangent flattening charts with uniform constants. -/
theorem costaBoundaryScalar_firstOrder_tangent_chart
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (hsecond : ∀ t, ‖deriv (deriv γ) t‖ ≤ 2)
    (t₀ : ℝ) (hspeed : (1/2 : ℝ) ≤ ‖deriv γ t₀‖)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (α : ℝ≥0) (hα : α ≤ 1)
    (hγholder : ∀ s t, ‖deriv γ s - deriv γ t‖ ≤ 4*|s-t|^(α:ℝ))
    (b : ℝ → ℝ) (hb : ContDiff ℝ 1 b) (M R : ℝ) (hR : 0 ≤ R)
    (hvalue : ∀ t, |b t| ≤ M)
    (hderiv : ∀ t, |deriv b t| ≤ 2*R)
    (hholder : ∀ s t, |deriv b s - deriv b t| ≤ 8*R*|s-t|^(α:ℝ)) :
    ContDiffOn ℝ 1 (fun x => b (c.parameterChart.symm x)) c.parameterChart.target ∧
    (∀ x ∈ costaGTBoundaryInterval, |b (c.parameterChart.symm x)| ≤ M) ∧
    (∀ x ∈ costaGTBoundaryInterval,
      |deriv (fun x => b (c.parameterChart.symm x)) x| ≤ 4*R) ∧
    HolderOnWith (Real.toNNReal (160*R)) α
      (deriv (fun x => b (c.parameterChart.symm x))) costaGTBoundaryInterval := by
  have hbChart : ContDiffOn ℝ 1 (fun x => b (c.parameterChart.symm x)) c.parameterChart.target := by
    intro x hx
    have hinverse : ContDiffAt ℝ 1 c.parameterChart.symm x :=
      ((c.parameter_inverse_smooth x hx).contDiffAt
        (c.parameterChart.open_target.mem_nhds hx)).of_le (by norm_num)
    exact (hb.contDiffAt.comp x hinverse).contDiffWithinAt
  have hball (x : ℝ) (hx : x ∈ costaGTBoundaryInterval) : x ∈ closedBall 0 (1/32 : ℝ) := by
    have hh : x ∈ Icc (-(1/32 : ℝ)) (1/32) := by simpa [costaGTBoundaryInterval] using hx
    simpa [Metric.mem_closedBall,dist_eq_norm,Real.norm_eq_abs] using abs_le.mpr hh
  have ht := costaActualRobinBoundaryData_tangent_chart_derivative_transport
    γ hγ hsecond t₀ hspeed c α hα hγholder b hb
    (2*R) (8*R) (by positivity) (by positivity) hderiv hholder
  have hchartHolder : ∀ x ∈ closedBall 0 (1/32 : ℝ), ∀ y ∈ closedBall 0 (1/32 : ℝ),
      |deriv (fun x => b (c.parameterChart.symm x)) x -
        deriv (fun x => b (c.parameterChart.symm x)) y| ≤ 160*R*|x-y|^(α:ℝ) := by
    intro x hx y hy
    have hh := ht.2 x hx y hy
    convert hh using 1 <;> ring
  have hHolderOn : HolderOnWith (Real.toNNReal (160*R)) α
      (deriv (fun x => b (c.parameterChart.symm x))) costaGTBoundaryInterval := by
    intro x hx y hy
    rw [edist_dist,edist_dist,ENNReal.ofNNReal_toNNReal,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Real.dist_eq] using hchartHolder x (hball x hx) y (hball y hy))
  refine ⟨hbChart,?_,?_,hHolderOn⟩
  · intro x hx; exact hvalue (c.parameterChart.symm x)
  · intro x hx
    simpa only [show 2*(2*R) = 4*R by ring] using ht.1 x (hball x hx)

end SteklovLean.Costa
