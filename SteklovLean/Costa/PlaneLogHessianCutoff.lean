module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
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
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

/-! Smooth mixed-derivative cutoff coefficients for the actual logarithmic kernel. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter
open scoped Topology ContDiff

set_option backward.isDefEq.respectTransparency false in
local instance costaCutoffHessianNormedGroup : NormedAddCommGroup (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

set_option backward.isDefEq.respectTransparency false in
local instance costaCutoffHessianNormedSpace : NormedSpace ℝ (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  exact ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ) (F := ℂ →L[ℝ] ℝ)

set_option backward.isDefEq.respectTransparency false in
lemma costaPlane_C2_mixed_product (u f : ℂ → ℝ)
    (hu : ContDiff ℝ 2 u) (hf : ContDiff ℝ 2 f) (z v w : ℂ) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ u x * f x) y w) z v =
      u z * fderiv ℝ (fun y ↦ fderiv ℝ f y w) z v +
      f z * fderiv ℝ (fun y ↦ fderiv ℝ u y w) z v +
      fderiv ℝ u z w * fderiv ℝ f z v + fderiv ℝ u z v * fderiv ℝ f z w := by
  have hDu : ContDiff ℝ 1 (fun y : ℂ ↦ fderiv ℝ u y w) :=
    (hu.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hDf : ContDiff ℝ 1 (fun y : ℂ ↦ fderiv ℝ f y w) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hdu := hu.differentiable (by norm_num) z
  have hdf := hf.differentiable (by norm_num) z
  have hdDu := hDu.differentiable one_ne_zero z
  have hdDf := hDf.differentiable one_ne_zero z
  have he : (fun y ↦ fderiv ℝ (fun x ↦ u x * f x) y w) =
      (fun y ↦ u y * fderiv ℝ f y w + f y * fderiv ℝ u y w) := by
    funext y
    rw [fderiv_fun_mul (hu.differentiable (by norm_num) y) (hf.differentiable (by norm_num) y)]
    simp
  erw [he, fderiv_fun_add (hdu.mul hdDf) (hdf.mul hdDu),
    fderiv_fun_mul hdu hdDf, fderiv_fun_mul hdf hdDu]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring


end SteklovLean.Costa
