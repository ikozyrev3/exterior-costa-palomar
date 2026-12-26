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

@[expose] public section

/-! Small smooth ambient variations of the actual embedded Costa carrier. -/
noncomputable section
namespace SteklovLean.Costa
open Set Filter MeasureTheory Manifold
open scoped Topology ContDiff NNReal

/-- A small multiple of a Lipschitz field added to the identity is injective. -/
theorem indexField_injective (W : CostaAmbient → CostaAmbient) (K : ℝ≥0)
    (hW : LipschitzWith K W) (t : ℝ) (ht : |t| * K < 1) :
    Function.Injective (fun x ↦ x + t • W x) := by
  intro x y he
  have he' : x - y = -(t • (W x - W y)) := by
    rw [smul_sub]
    apply eq_neg_of_add_eq_zero_left
    calc
      x - y + (t • W x - t • W y) = (x + t • W x) - (y + t • W y) := by abel
      _ = 0 := sub_eq_zero.mpr he
  have hb := (lipschitzWith_iff_norm_sub_le.mp hW) x y
  have hn : ‖x - y‖ ≤ (|t| * (K : ℝ)) * ‖x - y‖ := by
    calc
      ‖x - y‖ = ‖t • (W x - W y)‖ := by rw [he', norm_neg]
      _ = |t| * ‖W x - W y‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have hz : ‖x - y‖ = 0 := by
    have := norm_nonneg (x - y)
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- The differential of the ambient variation is injective at every
point for the same small-time bound. -/
theorem indexField_deriv_injective (W : CostaAmbient → CostaAmbient) (K : ℝ≥0)
    (hW : LipschitzWith K W) (hd : Differentiable ℝ W)
    (t : ℝ) (ht : |t| * K < 1) (x : CostaAmbient) :
    Function.Injective (fderiv ℝ (fun y : CostaAmbient ↦ y + t • W y) x) := by
  have he : fderiv ℝ (fun y : CostaAmbient ↦ y + t • W y) x =
      ContinuousLinearMap.id ℝ CostaAmbient + t • fderiv ℝ W x := by
    exact ((hasFDerivAt_id x).add ((hd x).hasFDerivAt.const_smul t)).fderiv
  rw [he]
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  change v + t • fderiv ℝ W x v = 0 at hv
  have he' : v = -(t • fderiv ℝ W x v) := eq_neg_of_add_eq_zero_left hv
  have hb := (fderiv ℝ W x).le_opNorm v
  have hn := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hW
  have hh : ‖v‖ ≤ (|t| * (K : ℝ)) * ‖v‖ := by
    calc
      ‖v‖ = ‖t • fderiv ℝ W x v‖ := (congrArg norm he').trans (norm_neg _)
      _ = |t| * ‖fderiv ℝ W x v‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |t| * (‖fderiv ℝ W x‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc]
        gcongr
  have hz : ‖v‖ = 0 := by
    have := norm_nonneg v
    nlinarith
  exact norm_eq_zero.mp hz


end SteklovLean.Costa
