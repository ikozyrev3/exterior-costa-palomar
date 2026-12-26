module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric
open scoped ContDiff Topology NNReal
set_option maxHeartbeats 3000000

/-- On the fixed positive normalization interval, the derivative of the
reciprocal has a uniform value bound and Lipschitz constant. -/
theorem costaPositiveInverse_slope_uniform :
    ∃ B > 0, ∃ L : ℝ≥0, ∀ x ∈ Icc (1/2:ℝ) (3/2), ∀ y ∈ Icc (1/2:ℝ) (3/2),
      |-(x⁻¹)^2| ≤ B ∧ |-(x⁻¹)^2 - (-(y⁻¹)^2)| ≤ (L:ℝ)*|x-y| := by
  let S : Set ℝ := Icc (1/2:ℝ) (3/2)
  let G : ℝ → ℝ := fun x => -(x⁻¹)^2
  have hS : IsCompact S := isCompact_Icc
  have hreg (x : ℝ) (hx : x ∈ S) : ContDiffAt ℝ 1 G x := by
    have hxpos : 0 < x := by dsimp [S] at hx; linarith [hx.1]
    exact ((contDiffAt_inv ℝ (ne_of_gt hxpos)).pow 2).neg
  have hcont : ContinuousOn G S := fun x hx => (hreg x hx).continuousAt.continuousWithinAt
  have hlocal : LocallyLipschitzOn S G := by
    intro x hx
    obtain ⟨L,T,hT,hL⟩ := (hreg x hx).exists_lipschitzOnWith
    exact ⟨L,T,mem_nhdsWithin_of_mem_nhds hT,hL⟩
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn hcont
  obtain ⟨L,hL⟩ := hlocal.exists_lipschitzOnWith_of_compact hS
  refine ⟨|M|+1,by positivity,L,?_⟩
  intro x hx y hy
  constructor
  · have hh := hM x hx
    simpa [G,Real.norm_eq_abs] using hh.trans (by linarith [le_abs_self M])
  · have hh := hL.norm_sub_le hx hy
    simpa [G,Real.norm_eq_abs] using hh

end SteklovLean.Costa
