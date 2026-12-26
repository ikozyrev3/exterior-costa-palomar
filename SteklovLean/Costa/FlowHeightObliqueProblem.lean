module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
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
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.C2HolderClass

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1200000

def costaHeightObliqueControls (α : ℝ≥0) (hα : 0 < α) (hα1 : (α:ℝ) < 1)
    (c C : ℝ) (hc : 0 < c) (hC : 0 < C) (M L : ℝ≥0) :
    CostaGTFlatObliqueControls where
  alpha := α
  alpha_pos := hα
  alpha_lt_one := hα1
  ellipticityLower := c
  ellipticityLower_pos := hc
  ellipticityUpper := C
  ellipticityUpper_pos := hC
  coefficientBound := M
  coefficientHolder := L
  obliqueLower := 1
  obliqueLower_pos := by norm_num
  boundaryVectorBound := 1
  boundaryVectorHolder := 0

def costaHeightObliqueProblem (α : ℝ≥0) (hα : 0 < α) (hα1 : (α:ℝ) < 1)
    (c C : ℝ) (hc : 0 < c) (hC : 0 < C) (M L : ℝ≥0)
    (q : CostaGTPlane → ℝ × ℝ × ℝ) (v : CostaGTPlane → ℝ)
    (S F G : ℝ≥0)
    (hv : C2Holder α v costaGTOuterHalfSquare)
    (hq1 : ∀ z ∈ costaGTOuterHalfSquare, ‖(q z).1‖ ≤ M)
    (hq2 : ∀ z ∈ costaGTOuterHalfSquare, ‖(q z).2.1‖ ≤ M)
    (hq3 : ∀ z ∈ costaGTOuterHalfSquare, ‖(q z).2.2‖ ≤ M)
    (hl1 : HolderOnWith L α (fun z => (q z).1) costaGTOuterHalfSquare)
    (hl2 : HolderOnWith L α (fun z => (q z).2.1) costaGTOuterHalfSquare)
    (hl3 : HolderOnWith L α (fun z => (q z).2.2) costaGTOuterHalfSquare)
    (hell : ∀ z ∈ costaGTOuterHalfSquare, ∀ ξ : CostaGTPlane,
      c*(ξ.1^2+ξ.2^2) ≤ (q z).1*ξ.1^2+2*(q z).2.1*ξ.1*ξ.2+(q z).2.2*ξ.2^2 ∧
      (q z).1*ξ.1^2+2*(q z).2.1*ξ.1*ξ.2+(q z).2.2*ξ.2^2 ≤ C*(ξ.1^2+ξ.2^2))
    (hs : ∀ z ∈ costaGTOuterHalfSquare, ‖v z‖ ≤ S)
    (hsource : ∀ z ∈ costaGTOuterHalfSquare,
      ‖costaGTFlatOperator (fun y => (q y).1) (fun y => (q y).2.1)
        (fun y => (q y).2.2) 0 0 0 v z‖ ≤ F)
    (hholder : HolderOnWith G α (costaGTFlatOperator (fun y => (q y).1)
      (fun y => (q y).2.1) (fun y => (q y).2.2) 0 0 0 v) costaGTOuterHalfSquare)
    (hrobin : ∀ t : ℝ, fderiv ℝ v (t,0) (0,1) + v (t,0) = 0) :
    CostaGTFlatObliqueProblem (costaHeightObliqueControls α hα hα1 c C hc hC M L) where
  a11 := fun z => (q z).1
  a12 := fun z => (q z).2.1
  a22 := fun z => (q z).2.2
  b1 := 0
  b2 := 0
  c := 0
  beta1 := 0
  beta2 := 1
  solution := v
  solutionGradient := fderiv ℝ v
  solutionHessian := iteratedFDeriv ℝ 2 v
  source := costaGTFlatOperator (fun y => (q y).1) (fun y => (q y).2.1) (fun y => (q y).2.2) 0 0 0 v
  boundaryData := 0
  boundaryDerivative := 0
  solutionSup := S
  sourceSup := F
  sourceHolder := G
  boundarySup := 0
  boundaryDerivativeSup := 0
  boundaryDerivativeHolder := 0
  solution_regular_interior := by
    intro z hz
    exact (hv.1 z (interior_subset hz)).contDiffWithinAt
  solution_continuous := fun z hz => (hv.1 z hz).continuousAt.continuousWithinAt
  solution_gradient_continuous := fun z hz =>
    ((hv.1 z hz).fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  solution_hessian_continuous := fun z hz =>
    ((hv.1 z hz).continuousAt_iteratedFDeriv (by norm_num)).continuousWithinAt
  solution_hessian_holder := hv.iterated.holder
  solution_gradient_eq_fderiv := by intros; rfl
  solution_hessian_eq_iteratedFDeriv := by intros; rfl
  a11_bound := hq1
  a12_bound := hq2
  a22_bound := hq3
  b1_bound := by simp
  b2_bound := by simp
  c_bound := by simp
  a11_holder := hl1
  a12_holder := hl2
  a22_holder := hl3
  b1_holder := by simp [HolderOnWith]
  b2_holder := by simp [HolderOnWith]
  c_holder := by simp [HolderOnWith]
  elliptic := hell
  beta1_bound := by simp
  beta2_bound := by simp [costaHeightObliqueControls]
  beta1_holder := by simp [HolderOnWith]
  beta2_holder := by simp [HolderOnWith]
  oblique := by simp [costaHeightObliqueControls]
  solution_bound := hs
  source_bound := hsource
  source_holder := hholder
  boundary_regular_interior := contDiffOn_const
  boundary_continuous := by fun_prop
  boundary_derivative_continuous := by fun_prop
  boundary_derivative_eq_deriv := by simp
  boundary_bound := by simp
  boundary_derivative_bound := by simp
  boundary_derivative_holder := by simp [HolderOnWith]
  equation := by intros; rfl
  robin_boundary := by intro t ht; simpa using hrobin t

end SteklovLean.Costa
