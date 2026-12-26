module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Costa.SaddleSphereGradientField
public import SteklovLean.Costa.SphericalMeridianField

@[expose] public section

/-! Finite-time sphere preservation for the actual Costa hole boundary. -/
noncomputable section
namespace SteklovLean.Costa

open Set
open scoped Topology RealInnerProductSpace

/-- The two local descriptions of the article's uncut spherical field agree
on the actual Costa graph, under the literal Euclidean coordinate
identifications used by the parametrization and graph charts. -/
theorem costaSphericalMeridianField_saddleGraphPosition (q : ℂ) :
    costaSphericalMeridianField (saddleGraphEuclideanPosition q) =
      saddleGraphSphereGradientField q := by
  have hvertical : costaVerticalUnitDirection = saddleGraphVerticalUnit := by
    ext j
    fin_cases j <;>
      simp [costaVerticalUnitDirection, saddleGraphVerticalUnit,
        costaAmbientCoordinates, graphAmbientEquiv, graphLinearEquiv]
  have hheight : (saddleGraphEuclideanPosition q) 2 = saddleGraphHeight q := by
    simp [saddleGraphEuclideanPosition, graphAmbientEquiv, graphLinearEquiv]
  rw [costaSphericalMeridianField, saddleGraphSphereGradientField,
    hvertical, hheight]


end SteklovLean.Costa


