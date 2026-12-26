module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Extend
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

/-! Derivative of a covector paired with a moving vector on a real manifold. -/
noncomputable section
namespace SteklovLean.Costa
open Manifold
open scoped Topology ContDiff Manifold

lemma mvfderiv_boundary_covector_pairing
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℝ M] [IsManifold 𝓘(ℝ, ℝ) 1 M]
    {D : M → ℂ →L[ℝ] ℝ} {N : M → ℂ} {q : M}
    (hD : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ →L[ℝ] ℝ) D q)
    (hN : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) N q)
    (v : TangentSpace 𝓘(ℝ, ℝ) q) :
    mvfderiv 𝓘(ℝ, ℝ) (fun p => D p (N p)) q v =
      (mvfderiv 𝓘(ℝ, ℝ) D q v) (N q) + D q (mvfderiv 𝓘(ℝ, ℝ) N q v) := by
  let P : (ℂ →L[ℝ] ℝ) × ℂ := (D q, N q)
  have hE := (hasFDerivAt_fst (𝕜 := ℝ) (p := P)).clm_apply (hasFDerivAt_snd (𝕜 := ℝ) (p := P))
  have hp : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, (ℂ →L[ℝ] ℝ) × ℂ)
      (fun p => (D p, N p)) q
      ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ →L[ℝ] ℝ) D q).prod
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) N q)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hD.hasMFDerivAt.prodMk hN.hasMFDerivAt
  have he := (hE.hasMFDerivAt.comp q hp).mfderiv
  have hev := congrArg (fun A => (show ℝ from A v)) he
  change mvfderiv 𝓘(ℝ, ℝ) (fun p => D p (N p)) q v = _ at hev
  change mvfderiv 𝓘(ℝ, ℝ) (fun p => D p (N p)) q v =
    D q (mvfderiv 𝓘(ℝ, ℝ) N q v) + (mvfderiv 𝓘(ℝ, ℝ) D q v) (N q) at hev
  exact hev.trans (add_comm _ _)


end SteklovLean.Costa
