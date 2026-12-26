module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.ExternalObliqueSchauder

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.style.haveILetI false

/-- Replace only the boundary equation of an existing flat GT problem. The
interior operator, actual solution jets, and interior data are preserved. -/
theorem costaGTFlatObliqueProblem_replace_boundary
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (β₁ β₂ F dF : ℝ → ℝ) (B L : ℝ≥0)
    (hbb : ∀ x ∈ costaGTBoundaryInterval, |β₁ x| ≤ B ∧ |β₂ x| ≤ B ∧ (1/24:ℝ) ≤ β₂ x)
    (hb1 : HolderOnWith B K.alpha β₁ costaGTBoundaryInterval)
    (hb2 : HolderOnWith B K.alpha β₂ costaGTBoundaryInterval)
    (hreg : ContDiffOn ℝ 1 F costaGTBoundaryIntervalInterior)
    (hcont : ContinuousOn F costaGTBoundaryInterval)
    (hdcont : ContinuousOn dF costaGTBoundaryInterval)
    (hdf : ∀ x ∈ costaGTBoundaryIntervalInterior, dF x = deriv F x)
    (hf : ∀ x ∈ costaGTBoundaryInterval, |F x| ≤ L ∧ |dF x| ≤ L)
    (hfH : HolderOnWith L K.alpha dF costaGTBoundaryInterval)
    (hrobin : ∀ x ∈ costaGTBoundaryInterval,
      β₁ x * P.solutionGradient (x,0) (1,0) +
        β₂ x * P.solutionGradient (x,0) (0,1) + P.solution (x,0) = F x) :
    let K' : CostaGTFlatObliqueControls := { K with
      obliqueLower := 1/24
      obliqueLower_pos := by norm_num
      boundaryVectorBound := B
      boundaryVectorHolder := B }
    ∃ Q : CostaGTFlatObliqueProblem K',
      Q.beta1 = β₁ ∧ Q.beta2 = β₂ ∧
      Q.solution = P.solution ∧ Q.solutionGradient = P.solutionGradient ∧
      Q.solutionHessian = P.solutionHessian ∧
      Q.solutionSup = P.solutionSup ∧ Q.sourceSup = P.sourceSup ∧
      Q.sourceHolder = P.sourceHolder ∧
      Q.boundarySup = L ∧ Q.boundaryDerivativeSup = L ∧ Q.boundaryDerivativeHolder = L := by
  intro K'
  let Q : CostaGTFlatObliqueProblem K' := {
    a11 := P.a11, a12 := P.a12, a22 := P.a22
    b1 := P.b1, b2 := P.b2, c := P.c
    beta1 := β₁, beta2 := β₂
    solution := P.solution, solutionGradient := P.solutionGradient, solutionHessian := P.solutionHessian
    source := P.source, boundaryData := F, boundaryDerivative := dF
    solutionSup := P.solutionSup, sourceSup := P.sourceSup, sourceHolder := P.sourceHolder
    boundarySup := L, boundaryDerivativeSup := L, boundaryDerivativeHolder := L
    solution_regular_interior := P.solution_regular_interior
    solution_continuous := P.solution_continuous
    solution_gradient_continuous := P.solution_gradient_continuous
    solution_hessian_continuous := P.solution_hessian_continuous
    solution_hessian_holder := P.solution_hessian_holder
    solution_gradient_eq_fderiv := P.solution_gradient_eq_fderiv
    solution_hessian_eq_iteratedFDeriv := P.solution_hessian_eq_iteratedFDeriv
    a11_bound := P.a11_bound, a12_bound := P.a12_bound, a22_bound := P.a22_bound
    b1_bound := P.b1_bound, b2_bound := P.b2_bound, c_bound := P.c_bound
    a11_holder := P.a11_holder, a12_holder := P.a12_holder, a22_holder := P.a22_holder
    b1_holder := P.b1_holder, b2_holder := P.b2_holder, c_holder := P.c_holder
    elliptic := P.elliptic
    beta1_bound := by intro x hx; simpa [Real.norm_eq_abs] using (hbb x hx).1
    beta2_bound := by intro x hx; simpa [Real.norm_eq_abs] using (hbb x hx).2.1
    beta1_holder := hb1, beta2_holder := hb2
    oblique := fun x hx => (hbb x hx).2.2
    solution_bound := P.solution_bound
    source_bound := P.source_bound, source_holder := P.source_holder
    boundary_regular_interior := hreg, boundary_continuous := hcont
    boundary_derivative_continuous := hdcont, boundary_derivative_eq_deriv := hdf
    boundary_bound := by intro x hx; simpa [Real.norm_eq_abs] using (hf x hx).1
    boundary_derivative_bound := by intro x hx; simpa [Real.norm_eq_abs] using (hf x hx).2
    boundary_derivative_holder := hfH
    equation := P.equation, robin_boundary := hrobin }
  exact ⟨Q,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end SteklovLean.Costa
