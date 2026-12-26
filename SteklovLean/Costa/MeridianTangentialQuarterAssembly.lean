module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import SteklovLean.Costa.ActualGTBoundaryPullback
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

/-- Assemble a quarter-scaled principal operator with genuine one-sided jets,
Hölder bulk source and C¹,α boundary data into the corrected GT problem. -/
theorem costaGTQuarter_assemble_zeroLowerOrder_problem
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (B H : ℝ≥0) (hP : CostaGTBoundaryVectorFirstOrderControls K P B H)
    (V : CostaGTPlane → ℝ) (J : CostaGTClosedOneSidedJets V)
    (hJ : ∃ A : ℝ≥0, HolderOnWith A K.alpha J.hessian costaGTOuterHalfSquare)
    (F : CostaGTPlane → ℝ) (CF : ℝ≥0)
    (hF : HolderOnWith CF K.alpha F costaGTOuterHalfSquare)
    (g dg : ℝ → ℝ) (CG : ℝ≥0)
    (hg : ∀ x ∈ costaGTBoundaryInterval, HasDerivAt g (dg x) x)
    (hdg : HolderOnWith CG K.alpha dg costaGTBoundaryInterval)
    (heq : ∀ z ∈ costaGTOuterHalfSquareInterior,
      costaGTScaledA11 (1/4) P.a11 z * J.hessian z ![(1,0),(1,0)] +
      costaGTScaledA12 (1/4) P.a12 z * (J.hessian z ![(1,0),(0,1)] + J.hessian z ![(0,1),(1,0)]) +
      costaGTScaledA22 (1/4) P.a22 z * J.hessian z ![(0,1),(0,1)] = F z)
    (hrobin : ∀ x ∈ costaGTBoundaryInterval,
      costaGTScaledBeta1 (1/4) P.beta1 x * J.gradient (x,0) (1,0) +
      costaGTScaledBeta2 (1/4) P.beta2 x * J.gradient (x,0) (0,1) + V (x,0) = g x) :
    ∃ Q : CostaGTFlatObliqueProblem (costaGTQuarterControls K),
      Q.a11 = costaGTScaledA11 (1/4) P.a11 ∧
      Q.a12 = costaGTScaledA12 (1/4) P.a12 ∧
      Q.a22 = costaGTScaledA22 (1/4) P.a22 ∧
      Q.b1 = 0 ∧ Q.b2 = 0 ∧ Q.c = 0 ∧
      Q.beta1 = costaGTScaledBeta1 (1/4) P.beta1 ∧
      Q.beta2 = costaGTScaledBeta2 (1/4) P.beta2 ∧
      Q.solution = V ∧ Q.solutionGradient = J.gradient ∧ Q.solutionHessian = J.hessian ∧
      Q.source = F ∧ Q.boundaryData = g ∧ Q.boundaryDerivative = dg ∧
      CostaGTBoundaryVectorFirstOrderControls (costaGTQuarterControls K) Q B H := by
  have hVcompact : IsCompact costaGTOuterHalfSquare := isCompact_Icc.prod isCompact_Icc
  have hGcompact : IsCompact costaGTBoundaryInterval := isCompact_Icc
  have hFcont := hF.continuousOn K.alpha_pos
  have hGcont : ContinuousOn g costaGTBoundaryInterval :=
    fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hdcont : ContinuousOn dg costaGTBoundaryInterval := hdg.continuousOn K.alpha_pos
  obtain ⟨UV,hUV⟩ := hVcompact.exists_bound_of_continuousOn J.solution_continuous
  obtain ⟨UF,hUF⟩ := hVcompact.exists_bound_of_continuousOn hFcont
  obtain ⟨UG,hUG⟩ := hGcompact.exists_bound_of_continuousOn hGcont
  obtain ⟨UD,hUD⟩ := hGcompact.exists_bound_of_continuousOn hdcont
  let u : ℝ≥0 := (max UV 0).toNNReal
  let f : ℝ≥0 := (max UF 0).toNNReal
  let b : ℝ≥0 := (max UG 0).toNNReal
  let d : ℝ≥0 := (max UD 0).toNNReal
  have hVbound : ∀ z ∈ costaGTOuterHalfSquare, ‖V z‖ ≤ (u:ℝ) := by
    intro z hz
    change ‖V z‖ ≤ ((max UV 0).toNNReal : ℝ)
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    exact (hUV z hz).trans (le_max_left UV 0)
  have hFbound : ∀ z ∈ costaGTOuterHalfSquare, ‖F z‖ ≤ (f:ℝ) := by
    intro z hz
    change ‖F z‖ ≤ ((max UF 0).toNNReal : ℝ)
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    exact (hUF z hz).trans (le_max_left UF 0)
  have hGbound : ∀ x ∈ costaGTBoundaryInterval, ‖g x‖ ≤ (b:ℝ) := by
    intro x hx
    change ‖g x‖ ≤ ((max UG 0).toNNReal : ℝ)
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    exact (hUG x hx).trans (le_max_left UG 0)
  have hDbound : ∀ x ∈ costaGTBoundaryInterval, ‖dg x‖ ≤ (d:ℝ) := by
    intro x hx
    change ‖dg x‖ ≤ ((max UD 0).toNNReal : ℝ)
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    exact (hUD x hx).trans (le_max_left UD 0)
  have hGdiff : DifferentiableOn ℝ g costaGTBoundaryInterval :=
    fun x hx => (hg x hx).differentiableAt.differentiableWithinAt
  have hGderiv (x : ℝ) (hx : x ∈ costaGTBoundaryInterval) : deriv g x = dg x := (hg x hx).deriv
  have hGregular : ContDiffOn ℝ 1 g costaGTBoundaryIntervalInterior := by
    have hopen : IsOpen costaGTBoundaryIntervalInterior := isOpen_interior
    have hsub : costaGTBoundaryIntervalInterior ⊆ costaGTBoundaryInterval := interior_subset
    rw [show (1 : ℕ∞ω) = 0+1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hopen]
    refine ⟨hGdiff.mono hsub,by simp,?_⟩
    rw [contDiffOn_zero]
    exact (hdcont.mono hsub).congr (fun x hx => hGderiv x (hsub hx))
  obtain ⟨hA11,hA12,hA22,hB1,hB2,hC⟩ := costaGTQuarter_scaled_coefficients_holder K P
  obtain ⟨hcoeff,helliptic⟩ := costaGTQuarter_scaled_coefficients_bounds_ellipticity K P
  obtain ⟨hbeta1,hbeta2,hbeta⟩ := costaGTQuarter_scaled_robin_controls K P
  let Q : CostaGTFlatObliqueProblem (costaGTQuarterControls K) := {
    a11 := costaGTScaledA11 (1/4) P.a11
    a12 := costaGTScaledA12 (1/4) P.a12
    a22 := costaGTScaledA22 (1/4) P.a22
    b1 := 0
    b2 := 0
    c := 0
    beta1 := costaGTScaledBeta1 (1/4) P.beta1
    beta2 := costaGTScaledBeta2 (1/4) P.beta2
    solution := V
    solutionGradient := J.gradient
    solutionHessian := J.hessian
    source := F
    boundaryData := g
    boundaryDerivative := dg
    solutionSup := u
    sourceSup := f
    sourceHolder := CF
    boundarySup := b
    boundaryDerivativeSup := d
    boundaryDerivativeHolder := CG
    solution_regular_interior := J.regular_interior
    solution_continuous := J.solution_continuous
    solution_gradient_continuous := J.gradient_continuous
    solution_hessian_continuous := J.hessian_continuous
    solution_hessian_holder := hJ
    solution_gradient_eq_fderiv := J.gradient_eq_fderiv
    solution_hessian_eq_iteratedFDeriv := J.hessian_eq_iteratedFDeriv
    a11_bound := fun z hz => (hcoeff z hz).1
    a12_bound := fun z hz => (hcoeff z hz).2.1
    a22_bound := fun z hz => (hcoeff z hz).2.2.1
    b1_bound := by simp
    b2_bound := by simp
    c_bound := by simp
    a11_holder := hA11
    a12_holder := hA12
    a22_holder := hA22
    b1_holder := by simp [HolderOnWith]
    b2_holder := by simp [HolderOnWith]
    c_holder := by simp [HolderOnWith]
    elliptic := helliptic
    beta1_bound := fun x hx => (hbeta x hx).1
    beta2_bound := fun x hx => (hbeta x hx).2.1
    beta1_holder := hbeta1
    beta2_holder := hbeta2
    oblique := fun x hx => (hbeta x hx).2.2
    solution_bound := hVbound
    source_bound := hFbound
    source_holder := hF
    boundary_regular_interior := hGregular
    boundary_continuous := hGcont
    boundary_derivative_continuous := hdcont
    boundary_derivative_eq_deriv := fun x hx => (hGderiv x (interior_subset hx)).symm
    boundary_bound := hGbound
    boundary_derivative_bound := hDbound
    boundary_derivative_holder := hdg
    equation := by
      intro z hz
      simpa [costaGTFlatOperator,← J.hessian_eq_iteratedFDeriv z hz] using heq z hz
    robin_boundary := hrobin }
  exact ⟨Q,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    costaGTQuarter_boundary_firstOrderControls K P Q B H hP rfl rfl⟩

end SteklovLean.Costa
