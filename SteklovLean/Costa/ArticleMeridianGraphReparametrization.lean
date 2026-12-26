module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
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

/-! A parameter-dependent inverse-function adapter for finite-time graph
reparameterizations of the Costa article's meridian deformation. -/

noncomputable section
namespace SteklovLean.Costa

open Filter
open scoped ContDiff Topology


/-- The actual Costa graph position is nonzero away from its horizontal
saddle coordinate. -/
theorem saddleGraphEuclideanPosition_ne_zero
    (q : ℂ) (hq : q ≠ 0) : saddleGraphEuclideanPosition q ≠ 0 := by
  intro h
  have hq' := congrArg (fun x : GraphAmbient => (graphAmbientEquiv.symm x).1) h
  apply hq
  simpa [saddleGraphEuclideanPosition] using hq'


/-- The horizontal coordinates of the explicit ambient meridian flow are
multiplied by its actual scalar horizontal scale. -/
theorem costaSphericalMeridianPath_graphHorizontal (x : CostaAmbient) (t : ℝ) :
    (graphAmbientEquiv.symm (costaSphericalMeridianPath x t)).1 =
      costaMeridianHorizontalScale x t • (graphAmbientEquiv.symm x).1 := by
  by_cases hx : x = 0
  · subst x
    simp [graphAmbientEquiv, graphLinearEquiv,
      costaSphericalMeridianPath_horizontal₀,
      costaSphericalMeridianPath_horizontal₁,
      costaMeridianHorizontalScale]
  · have hd : costaMeridianDenominator x t ≠ 0 :=
      (costaMeridianDenominator_pos x hx t).ne'
    have hcoords (z : CostaAmbient) :
        ((graphAmbientEquiv.symm z).1).re = z 0 ∧
          ((graphAmbientEquiv.symm z).1).im = z 1 := by
      constructor <;> simp [graphAmbientEquiv, graphLinearEquiv]
    have h₀ : (costaSphericalMeridianPath x t) 0 =
        costaMeridianHorizontalScale x t * x 0 := by
      rw [costaSphericalMeridianPath_horizontal₀, costaMeridianHorizontalScale]
      field_simp [hd]
    have h₁ : (costaSphericalMeridianPath x t) 1 =
        costaMeridianHorizontalScale x t * x 1 := by
      rw [costaSphericalMeridianPath_horizontal₁, costaMeridianHorizontalScale]
      field_simp [hd]
    apply Complex.ext
    · rw [hcoords (costaSphericalMeridianPath x t) |>.1, h₀,
        Complex.smul_re, hcoords x |>.1]
      simp
    · rw [hcoords (costaSphericalMeridianPath x t) |>.2, h₁,
        Complex.smul_im, hcoords x |>.2]
      simp


/- The material slope identity can be bundled as a derivative in the space of
continuous linear functionals.  This lets the normal map act on the actual
moving tangent plane, rather than differentiating a collection of unrelated
scalar readings. -/


end SteklovLean.Costa


