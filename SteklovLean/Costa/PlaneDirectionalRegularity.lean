module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star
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
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Complex Filter
open scoped ContDiff

theorem costaComplexLinearField_contDiffAt (H : ℂ → ℂ →L[ℝ] ℝ) (x : ℂ) (n : ℕ∞ω)
    (h1 : ContDiffAt ℝ n (fun y => H y 1) x)
    (hI : ContDiffAt ℝ n (fun y => H y I) x) :
    ContDiffAt ℝ n H x := by
  have he : H = fun y => Complex.reCLM.smulRight (H y 1) + Complex.imCLM.smulRight (H y I) := by
    funext y
    apply ContinuousLinearMap.ext
    intro v
    have hv : v = v.re • (1:ℂ) + v.im • I := by simp [Complex.real_smul,Complex.re_add_im]
    conv_lhs => rw [hv]
    simp only [map_add,map_smul,add_apply,ContinuousLinearMap.smulRight_apply,
      Complex.reCLM_apply,Complex.imCLM_apply]
  rw [he]
  exact (((ContinuousLinearMap.smulRightL ℝ _ _ Complex.reCLM).contDiff.contDiffAt.comp x h1).add
    ((ContinuousLinearMap.smulRightL ℝ _ _ Complex.imCLM).contDiff.contDiffAt.comp x hI))

theorem costaHeight_succ_contDiffAt_of_directional (n : ℕ) (f : ℂ → ℝ) (x : ℂ)
    (hf : ContDiffAt ℝ 1 f x)
    (h1 : ContDiffAt ℝ n (fun y => fderiv ℝ f y 1) x)
    (hI : ContDiffAt ℝ n (fun y => fderiv ℝ f y I) x) :
    ContDiffAt ℝ (n+1) f x := by
  have hD : ContDiffAt ℝ n (fderiv ℝ f) x :=
    costaComplexLinearField_contDiffAt _ _ n h1 hI
  rw [contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fderiv ℝ f,?_,hD⟩
  apply Filter.eventually_iff_exists_mem.mp
  filter_upwards [hf.eventually (by norm_num)] with y hy
  exact (hy.differentiableAt (by norm_num)).hasFDerivAt

end SteklovLean.Costa
