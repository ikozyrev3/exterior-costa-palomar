module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import SteklovLean.Costa.BoundaryQuarterFirstOrderControls

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 20000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false

/-- A homogeneous auxiliary problem carries the quarter-scaled operator and
boundary vector, with no new assumptions on the original problem. -/
theorem costaGTQuarter_homogeneous_coefficient_problem
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (B H : ℝ≥0) (hP : CostaGTBoundaryVectorFirstOrderControls K P B H) :
    ∃ Q : CostaGTFlatObliqueProblem (costaGTQuarterControls K),
      Q.a11 = costaGTScaledA11 (1/4) P.a11 ∧
      Q.a12 = costaGTScaledA12 (1/4) P.a12 ∧
      Q.a22 = costaGTScaledA22 (1/4) P.a22 ∧
      Q.b1 = costaGTScaledB1 (1/4) P.b1 ∧
      Q.b2 = costaGTScaledB2 (1/4) P.b2 ∧
      Q.c = costaGTScaledC (1/4) P.c ∧
      Q.beta1 = costaGTScaledBeta1 (1/4) P.beta1 ∧
      Q.beta2 = costaGTScaledBeta2 (1/4) P.beta2 ∧
      CostaGTBoundaryVectorFirstOrderControls (costaGTQuarterControls K) Q B H := by
  obtain ⟨hA11,hA12,hA22,hB1,hB2,hC⟩ := costaGTQuarter_scaled_coefficients_holder K P
  obtain ⟨hcoeff,helliptic⟩ := costaGTQuarter_scaled_coefficients_bounds_ellipticity K P
  obtain ⟨hbeta1,hbeta2,hrobin⟩ := costaGTQuarter_scaled_robin_controls K P
  let Q : CostaGTFlatObliqueProblem (costaGTQuarterControls K) := {
    a11 := costaGTScaledA11 (1/4) P.a11
    a12 := costaGTScaledA12 (1/4) P.a12
    a22 := costaGTScaledA22 (1/4) P.a22
    b1 := costaGTScaledB1 (1/4) P.b1
    b2 := costaGTScaledB2 (1/4) P.b2
    c := costaGTScaledC (1/4) P.c
    beta1 := costaGTScaledBeta1 (1/4) P.beta1
    beta2 := costaGTScaledBeta2 (1/4) P.beta2
    solution := 0
    solutionGradient := 0
    solutionHessian := 0
    source := 0
    boundaryData := 0
    boundaryDerivative := 0
    solutionSup := 0
    sourceSup := 0
    sourceHolder := 0
    boundarySup := 0
    boundaryDerivativeSup := 0
    boundaryDerivativeHolder := 0
    solution_regular_interior := contDiffOn_const
    solution_continuous := by fun_prop
    solution_gradient_continuous := by fun_prop
    solution_hessian_continuous := by fun_prop
    solution_hessian_holder := ⟨0,by simp [HolderOnWith]⟩
    solution_gradient_eq_fderiv := by simp
    solution_hessian_eq_iteratedFDeriv := by simp
    a11_bound := fun z hz => (hcoeff z hz).1
    a12_bound := fun z hz => (hcoeff z hz).2.1
    a22_bound := fun z hz => (hcoeff z hz).2.2.1
    b1_bound := fun z hz => (hcoeff z hz).2.2.2.1
    b2_bound := fun z hz => (hcoeff z hz).2.2.2.2.1
    c_bound := fun z hz => (hcoeff z hz).2.2.2.2.2
    a11_holder := hA11
    a12_holder := hA12
    a22_holder := hA22
    b1_holder := hB1
    b2_holder := hB2
    c_holder := hC
    elliptic := helliptic
    beta1_bound := fun x hx => (hrobin x hx).1
    beta2_bound := fun x hx => (hrobin x hx).2.1
    beta1_holder := hbeta1
    beta2_holder := hbeta2
    oblique := fun x hx => (hrobin x hx).2.2
    solution_bound := by simp
    source_bound := by simp
    source_holder := by simp [HolderOnWith]
    boundary_regular_interior := contDiffOn_const
    boundary_continuous := by fun_prop
    boundary_derivative_continuous := by fun_prop
    boundary_derivative_eq_deriv := by simp
    boundary_bound := by simp
    boundary_derivative_bound := by simp
    boundary_derivative_holder := by simp [HolderOnWith]
    equation := by simp [costaGTFlatOperator]
    robin_boundary := by simp }
  exact ⟨Q,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    costaGTQuarter_boundary_firstOrderControls K P Q B H hP rfl rfl⟩

end SteklovLean.Costa
