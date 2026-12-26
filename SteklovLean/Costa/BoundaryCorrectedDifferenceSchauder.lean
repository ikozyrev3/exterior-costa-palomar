module

public import SteklovLean.Costa.BoundaryDifferenceBoundaryHolder
public import SteklovLean.Costa.BoundaryDifferenceQuarterTraces
public import SteklovLean.Costa.BoundaryQuarterCoefficient

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric Filter
open scoped NNReal Topology ContDiff
set_option maxHeartbeats 12000000

theorem costaGTQuarter_normalized_problem_of_bounds_corrected
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (h : ℝ) (hs : |h| ≤ 1/128)
    (U F FH G D DH : ℝ≥0)
    (hU : ∀ z ∈ costaGTOuterHalfSquare, ‖costaGTQuarterRescaledDifferenceValue K P h z‖ ≤ (U:ℝ))
    (hF : costaGTRealHolderBound costaGTOuterHalfSquare K.alpha F FH
      (costaGTScaledSource (1/4) (costaGTTangentialDifferenceSource K P h)))
    (hG : ∀ x ∈ costaGTBoundaryInterval,
      ‖costaGTScaledBoundaryData (1/4) (costaGTTangentialDifferenceBoundarySource K P h) x‖ ≤ (G:ℝ) ∧
      HasDerivAt (costaGTScaledBoundaryData (1/4) (costaGTTangentialDifferenceBoundarySource K P h))
        ((1/4:ℝ)*costaGTTangentialDifferenceBoundaryDerivative K P h ((1/4:ℝ)*x)) x)
    (hD : costaGTRealHolderBound costaGTBoundaryInterval K.alpha D DH
      (fun x => (1/4:ℝ)*costaGTTangentialDifferenceBoundaryDerivative K P h ((1/4:ℝ)*x))) :
    ∃ Q : CostaGTFlatObliqueProblem (costaGTQuarterControls K),
      Q.solution = costaGTQuarterRescaledDifferenceValue K P h ∧
      Q.solutionGradient = costaGTQuarterRescaledDifferenceGradient K P h ∧
      Q.solutionHessian = costaGTQuarterRescaledDifferenceHessian K P h ∧
      Q.source = costaGTScaledSource (1/4) (costaGTTangentialDifferenceSource K P h) ∧
      Q.boundaryData = costaGTScaledBoundaryData (1/4) (costaGTTangentialDifferenceBoundarySource K P h) ∧
      Q.solutionSup = U ∧ Q.sourceSup = F ∧ Q.sourceHolder = FH ∧
      Q.boundarySup = G ∧ Q.boundaryDerivativeSup = D ∧ Q.boundaryDerivativeHolder = DH ∧
      Q.beta1 = costaGTScaledBeta1 (1/4) P.beta1 ∧
      Q.beta2 = costaGTScaledBeta2 (1/4) P.beta2 := by
  let f := costaGTScaledSource (1/4) (costaGTTangentialDifferenceSource K P h)
  let g := costaGTScaledBoundaryData (1/4) (costaGTTangentialDifferenceBoundarySource K P h)
  let d := fun x => (1/4:ℝ)*costaGTTangentialDifferenceBoundaryDerivative K P h ((1/4:ℝ)*x)
  have hFholder : HolderOnWith FH K.alpha f costaGTOuterHalfSquare := by
    have he := costaHolderOnWith_of_dist_bound costaGTOuterHalfSquare K.alpha FH f hF.2
    simpa using he
  have hDholder : HolderOnWith DH K.alpha d costaGTBoundaryInterval := by
    have he := costaHolderOnWith_of_dist_bound costaGTBoundaryInterval K.alpha DH d hD.2
    simpa using he
  have hDcont : ContinuousOn d costaGTBoundaryInterval := hDholder.continuousOn K.alpha_pos
  have hGcont : ContinuousOn g costaGTBoundaryInterval :=
    fun x hx => (hG x hx).2.continuousAt.continuousWithinAt
  have hGdiff : DifferentiableOn ℝ g costaGTBoundaryInterval :=
    fun x hx => (hG x hx).2.differentiableAt.differentiableWithinAt
  have hGderiv (x : ℝ) (hx : x ∈ costaGTBoundaryInterval) : deriv g x = d x := (hG x hx).2.deriv
  have hGregular : ContDiffOn ℝ 1 g costaGTBoundaryIntervalInterior := by
    have hopen : IsOpen costaGTBoundaryIntervalInterior := isOpen_interior
    have hsub : costaGTBoundaryIntervalInterior ⊆ costaGTBoundaryInterval := interior_subset
    rw [show (1 : ℕ∞ω) = 0+1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hopen]
    refine ⟨hGdiff.mono hsub,by simp,?_⟩
    rw [contDiffOn_zero]
    exact (hDcont.mono hsub).congr (fun x hx => (hGderiv x (hsub hx)))
  obtain ⟨hA11,hA12,hA22,hB1,hB2,hC⟩ := costaGTQuarter_scaled_coefficients_holder K P
  obtain ⟨hcoeff,helliptic⟩ := costaGTQuarter_scaled_coefficients_bounds_ellipticity K P
  obtain ⟨hbeta1,hbeta2,hrobin⟩ := costaGTQuarter_scaled_robin_controls K P
  obtain ⟨hv,hgrad,hhess⟩ := costaGTQuarterRescaledDifference_traces_continuous K P h hs
  let Q : CostaGTFlatObliqueProblem (costaGTQuarterControls K) := {
    a11 := costaGTScaledA11 (1/4) P.a11
    a12 := costaGTScaledA12 (1/4) P.a12
    a22 := costaGTScaledA22 (1/4) P.a22
    b1 := costaGTScaledB1 (1/4) P.b1
    b2 := costaGTScaledB2 (1/4) P.b2
    c := costaGTScaledC (1/4) P.c
    beta1 := costaGTScaledBeta1 (1/4) P.beta1
    beta2 := costaGTScaledBeta2 (1/4) P.beta2
    solution := costaGTQuarterRescaledDifferenceValue K P h
    solutionGradient := costaGTQuarterRescaledDifferenceGradient K P h
    solutionHessian := costaGTQuarterRescaledDifferenceHessian K P h
    source := f
    boundaryData := g
    boundaryDerivative := d
    solutionSup := U
    sourceSup := F
    sourceHolder := FH
    boundarySup := G
    boundaryDerivativeSup := D
    boundaryDerivativeHolder := DH
    solution_regular_interior := costaGTQuarterRescaledDifference_contDiffOn_interior K P h hs
    solution_continuous := hv
    solution_gradient_continuous := hgrad
    solution_hessian_continuous := hhess
    solution_hessian_holder := costaGTQuarterRescaledDifference_hessian_holder K P h hs
    solution_gradient_eq_fderiv := fun z hz => (costaGTQuarterRescaledDifference_gradient_eq_fderiv K P h hs z hz).symm
    solution_hessian_eq_iteratedFDeriv := fun z hz => (costaGTQuarterRescaledDifference_hessian_eq_iteratedFDeriv K P h hs z hz).symm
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
    solution_bound := hU
    source_bound := hF.1
    source_holder := hFholder
    boundary_regular_interior := hGregular
    boundary_continuous := hGcont
    boundary_derivative_continuous := hDcont
    boundary_derivative_eq_deriv := fun x hx => (hGderiv x (interior_subset hx)).symm
    boundary_bound := fun x hx => (hG x hx).1
    boundary_derivative_bound := hD.1
    boundary_derivative_holder := hDholder
    equation := costaGTQuarterRescaledDifference_interior_equation K P h hs
    robin_boundary := costaGTQuarterRescaledDifference_boundary_equation K P h hs }
  exact ⟨Q,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩


end SteklovLean.Costa
