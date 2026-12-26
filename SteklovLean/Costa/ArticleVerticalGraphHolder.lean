module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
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
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Costa.HessianComposition

@[expose] public section

set_option maxHeartbeats 4000000

/-! Holder transport for the scalar vertical meridian kernel after inserting
an actual scalar speed with controlled C²,α jet. -/

noncomputable section
namespace SteklovLean.Costa

open scoped NNReal Topology

/-- Exact second-derivative chain rule for a composition at one point. -/
theorem iteratedFDeriv_two_comp_chain_rule
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : F → G) (g : E → F) (x : E)
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) :
    iteratedFDeriv ℝ 2 (f ∘ g) x =
      (iteratedFDeriv ℝ 2 f (g x)).compContinuousLinearMap
          (fun _ ↦ fderiv ℝ g x) +
        (fderiv ℝ f (g x)).compContinuousMultilinearMap
          (iteratedFDeriv ℝ 2 g x) := by
  apply ContinuousMultilinearMap.ext
  intro m
  let v : E := m 0
  let w : E := m 1
  have hm : (m : Fin 2 → E) = ![v, w] := by
    funext i
    fin_cases i <;> simp [v, w]
  have hchain := fderiv_hessian_slice_comp
    (f := f) (g := g) (x := x) hf hg w v
  have hcomp := hessian_slice_eq_iteratedFDeriv_two (hf.comp x hg) v w
  have houter := hessian_slice_eq_iteratedFDeriv_two hf
    (fderiv ℝ g x v) (fderiv ℝ g x w)
  have hinner := hessian_slice_eq_iteratedFDeriv_two hg v w
  rw [hm]
  calc
    iteratedFDeriv ℝ 2 (f ∘ g) x ![v, w] = _ := by
      rw [← hcomp, hchain, houter, hinner]
    _ = ((iteratedFDeriv ℝ 2 f (g x)).compContinuousLinearMap
          (fun _ ↦ fderiv ℝ g x) +
        (fderiv ℝ f (g x)).compContinuousMultilinearMap
          (iteratedFDeriv ℝ 2 g x)) ![v, w] := by
      have houterValue :
          ((iteratedFDeriv ℝ 2 f (g x)).compContinuousLinearMap
            (fun _ ↦ fderiv ℝ g x)) ![v, w] =
          iteratedFDeriv ℝ 2 f (g x) ![fderiv ℝ g x v, fderiv ℝ g x w] := by
        simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
        congr 1
        funext i
        fin_cases i <;> simp
      have hinnerValue :
          ((fderiv ℝ f (g x)).compContinuousMultilinearMap
            (iteratedFDeriv ℝ 2 g x)) ![v, w] =
          fderiv ℝ f (g x) (iteratedFDeriv ℝ 2 g x ![v, w]) := by
        rfl
      rw [add_apply, houterValue, hinnerValue]


end SteklovLean.Costa


