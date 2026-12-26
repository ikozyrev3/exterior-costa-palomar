module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric
open scoped ContDiff NNReal Topology
set_option maxHeartbeats 4000000

/-- A smooth profile has a uniform first-jet bound and Lipschitz first jet
on the fixed parameter disk used for the article's moving boundaries. -/
theorem costaSmoothProfile_uniform_first_jet
    (P : ℝ × ℂ → ℂ) (hP : ContDiff ℝ ∞ P) :
    ∃ A > 0, ∃ B : ℝ≥0, ∀ s ∈ Icc (0:ℝ) 1,
      ∀ z ∈ closedBall (0:ℂ) 2, ∀ w ∈ closedBall (0:ℂ) 2,
        ‖P (s,z)‖ ≤ A ∧ ‖fderiv ℝ P (s,z)‖ ≤ A ∧
        ‖fderiv ℝ P (s,z) - fderiv ℝ P (s,w)‖ ≤ (B:ℝ)*‖z-w‖ := by
  let K : Set (ℝ × ℂ) := Icc (0:ℝ) 1 ×ˢ closedBall (0:ℂ) 2
  have hK : IsCompact K := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_closedBall (0:ℂ) 2)
  have hDP : ContDiff ℝ ∞ (fderiv ℝ P) := hP.fderiv_right (by simp)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hP.continuous.continuousOn
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn hDP.continuous.continuousOn
  have hDP1 : ContDiff ℝ 1 (fderiv ℝ P) := hDP.of_le (by simp)
  have hlocal : LocallyLipschitzOn K (fderiv ℝ P) := by
    intro p hp
    obtain ⟨L,T,hT,hL⟩ := (hDP1.contDiffAt (x := p)).exists_lipschitzOnWith
    exact ⟨L,T,mem_nhdsWithin_of_mem_nhds hT,hL⟩
  obtain ⟨B,hB⟩ := hlocal.exists_lipschitzOnWith_of_compact hK
  refine ⟨|C|+|D|+1,by positivity,B,?_⟩
  intro s hs z hz w hw
  have hzK : (s,z) ∈ K := ⟨hs,hz⟩
  have hwK : (s,w) ∈ K := ⟨hs,hw⟩
  refine ⟨(hC _ hzK).trans (by linarith [le_abs_self C,abs_nonneg D]),
    (hD _ hzK).trans (by linarith [le_abs_self D,abs_nonneg C]),?_⟩
  have hh := hB.norm_sub_le hzK hwK
  simpa [Prod.norm_def] using hh

end SteklovLean.Costa
