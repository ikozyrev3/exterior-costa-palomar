module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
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
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Costa.EuclideanParametrization

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Pointwise
end SteklovLean.Pointwise

@[expose] public section

/-! Scaling the area Hessian of an actual ambient variation. -/
noncomputable section
open scoped Pointwise
namespace SteklovLean.Costa
open Set MeasureTheory Manifold
open scoped Topology ContDiff NNReal Manifold

/-- The area of a varied rescaled patch is the original varied area
multiplied by the square of the length scale, with rescaled time. -/
theorem costaIndex_scaled_area (ε : ℝ) (hε : 0 < ε)
    (W : CostaAmbient → CostaAmbient) (S : Set CostaAmbient) (t : ℝ) :
    ((Measure.euclideanHausdorffMeasure 2)
      ((fun x : CostaAmbient ↦ x + t • W x) '' ((fun x : CostaAmbient ↦ ε⁻¹ • x) '' S))).toReal =
      ε⁻¹^2 * ((Measure.euclideanHausdorffMeasure 2)
        ((fun x : CostaAmbient ↦ x + (ε*t) • W (ε⁻¹ • x)) '' S)).toReal := by
  have he : (fun x : CostaAmbient ↦ x + t • W x) '' ((fun x : CostaAmbient ↦ ε⁻¹ • x) '' S) =
      ε⁻¹ • ((fun x : CostaAmbient ↦ x + (ε*t) • W (ε⁻¹ • x)) '' S) := by
    rw [← Set.image_smul, Set.image_image, Set.image_image]
    congr 1
    funext x
    simp only [smul_add, smul_smul]
    rw [show ε⁻¹ * (ε * t) = t by field_simp]
  rw [he, Measure.euclideanHausdorffMeasure_smul₀ 2 (inv_ne_zero hε.ne'),
    ENNReal.toReal_smul]
  simp [NNReal.smul_def, Real.norm_eq_abs, abs_of_pos hε, smul_eq_mul]

/-- Rescaling area and time leaves the second derivative unchanged. -/
theorem index_scaled_hessian (ε : ℝ) (hε : ε ≠ 0) (f : ℝ → ℝ) :
    deriv (deriv (fun t : ℝ ↦ ε⁻¹^2 * f (ε*t))) 0 = deriv (deriv f) 0 := by
  have h (g : ℝ → ℝ) (t : ℝ) :
      deriv (fun s : ℝ ↦ ε⁻¹^2 * g (ε*s)) t = ε⁻¹^2 * (ε * deriv g (ε*t)) := by
    rw [deriv_const_mul_field, deriv_comp_mul_left]
    rfl
  have he : deriv (fun s : ℝ ↦ ε⁻¹^2 * f (ε*s)) =
      (fun t ↦ (ε⁻¹^2 * ε) * deriv f (ε*t)) := by
    funext t
    rw [h]
    ring
  rw [he, deriv_const_mul_field, deriv_comp_mul_left]
  simp only [mul_zero, smul_eq_mul]
  field_simp


end SteklovLean.Costa
