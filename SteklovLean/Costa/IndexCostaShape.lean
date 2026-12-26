module

public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Costa.IntrinsicCompleteness
public import SteklovLean.Costa.TorusHaarSymmetry

@[expose] public section

/-! The shape coefficients in the index calculation on the actual Costa
immersion, taken in its induced orthonormal frame. -/
noncomputable section
namespace SteklovLean.Costa
open Manifold Bundle
open SteklovLean.ImmersionMinimalCoordinates
open scoped Manifold ContDiff

set_option backward.isDefEq.respectTransparency false in
/-- The genuine ambient second fundamental form has zero trace in the
orthonormal frame used to define the mean-curvature vector. -/
theorem costaIndex_shape_trace
    (q : costaRegularTorusOpen) :
    letI := costaIntrinsicRiemannianBundle
    let b := SteklovLean.SecondOrderPre.pointwiseOrthonormalBasisFin2
      𝓘(ℝ, ℂ) Complex.finrank_real_complex q
    let B := ambientPointwiseSecondFundamentalForm costaTorusC2Immersion q
    B (b 0) (b 0) + B (b 1) (b 1) = 0 := by
  let := costaIntrinsicRiemannianBundle
  have hm := pointwiseMeanCurvature_costaTorus_zero q
  unfold pointwiseMeanCurvature at hm
  change (1 / 2 : ℝ) • (∑ i : Fin 2,
    ambientPointwiseSecondFundamentalForm costaTorusC2Immersion q
      ((SteklovLean.SecondOrderPre.pointwiseOrthonormalBasisFin2
        𝓘(ℝ, ℂ) Complex.finrank_real_complex q) i)
      ((SteklovLean.SecondOrderPre.pointwiseOrthonormalBasisFin2
        𝓘(ℝ, ℂ) Complex.finrank_real_complex q) i)) = 0 at hm
  have ht : (∑ i : Fin 2,
    ambientPointwiseSecondFundamentalForm costaTorusC2Immersion q
      ((SteklovLean.SecondOrderPre.pointwiseOrthonormalBasisFin2
        𝓘(ℝ, ℂ) Complex.finrank_real_complex q) i)
      ((SteklovLean.SecondOrderPre.pointwiseOrthonormalBasisFin2
        𝓘(ℝ, ℂ) Complex.finrank_real_complex q) i)) = 0 :=
    (smul_eq_zero.mp hm).resolve_left (by norm_num)
  simpa only [Fin.sum_univ_two] using ht

/-- Symmetry of the same ambient-valued form. -/
theorem costaIndex_shape_symm (q : costaRegularTorusOpen)
    (v w : TangentSpace 𝓘(ℝ, ℂ) q) :
    letI := costaIntrinsicRiemannianBundle
    let B := ambientPointwiseSecondFundamentalForm costaTorusC2Immersion q
    B v w = B w v := by
  let := costaIntrinsicRiemannianBundle
  simp only [ambientPointwiseSecondFundamentalForm_apply]
  exact congrArg Subtype.val
    (SteklovLean.ImmersionSecondFundamentalFormSymmetry.pointwiseSecondFundamentalForm_symm
      costaTorusC2Immersion q w v)

/-- Scalar second fundamental form in the chosen actual unit normal. -/
def costaIndexScalarShape (q : costaRegularTorusOpen)
    (v w : TangentSpace 𝓘(ℝ, ℂ) q) : ℝ :=
  letI := costaIntrinsicRiemannianBundle
  inner ℝ (costaUnitNormal q)
    (ambientPointwiseSecondFundamentalForm costaTorusC2Immersion q v w)

theorem costaIndex_scalarShape_symm (q : costaRegularTorusOpen)
    (v w : TangentSpace 𝓘(ℝ, ℂ) q) :
    costaIndexScalarShape q v w = costaIndexScalarShape q w v := by
  let := costaIntrinsicRiemannianBundle
  unfold costaIndexScalarShape
  rw [costaIndex_shape_symm q v w]


end SteklovLean.Costa


