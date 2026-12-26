module

public import SteklovLean.Costa.ExternalObliqueSchauder

@[expose] public section

/-! Tangential difference quotients of a flat oblique boundary problem.
The boundary identity only uses the actual continuous one-sided traces in
`CostaGTFlatObliqueProblem`; no extension across the boundary is assumed. -/
noncomputable section
namespace SteklovLean.Costa
open Set Filter
open scoped ContDiff Topology

/-- Tangential translation in the fixed flat boundary chart. -/
def costaGTTangentialShift (h : ℝ) (z : CostaGTPlane) : CostaGTPlane := z + (h,0)

/-- The scalar tangential difference quotient on the boundary. -/
def costaGTBoundaryDifference (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  h⁻¹ * (f (x+h) - f x)

/-- The corresponding difference quotient in the half-plane. -/
def costaGTTangentialDifference (h : ℝ) (f : CostaGTPlane → ℝ) (z : CostaGTPlane) : ℝ :=
  h⁻¹ * (f (costaGTTangentialShift h z) - f z)

/-- Exact oblique boundary equation for tangential difference quotients.
The source term records the coefficient differences against the shifted
actual gradient trace. -/
theorem costaGTFlatObliqueProblem_boundary_tangentialDifference
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (h x : ℝ) (hx : x ∈ costaGTBoundaryInterval)
    (hxh : x+h ∈ costaGTBoundaryInterval) :
    let d := costaGTBoundaryDifference h
    P.beta1 x * d (fun t => P.solutionGradient (t,0) (1,0)) x +
      P.beta2 x * d (fun t => P.solutionGradient (t,0) (0,1)) x +
      d (fun t => P.solution (t,0)) x =
      d P.boundaryData x -
        d P.beta1 x * P.solutionGradient (x+h,0) (1,0) -
        d P.beta2 x * P.solutionGradient (x+h,0) (0,1) := by
  have h0 := P.robin_boundary x hx
  have h1 := P.robin_boundary (x+h) hxh
  dsimp [costaGTBoundaryDifference]
  have h0' := congrArg (fun t : ℝ => h⁻¹ * t) h0
  have h1' := congrArg (fun t : ℝ => h⁻¹ * t) h1
  nlinarith [h0',h1']

/-- At interior points whose translate is interior, the derivative of the
quotient is exactly the difference of the two recorded gradient traces. -/
theorem costaGTFlatObliqueProblem_tangentialDifference_fderiv
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (h : ℝ) (z : CostaGTPlane)
    (hz : z ∈ costaGTOuterHalfSquareInterior)
    (hz' : costaGTTangentialShift h z ∈ costaGTOuterHalfSquareInterior) :
    fderiv ℝ (costaGTTangentialDifference h P.solution) z =
      h⁻¹ • (P.solutionGradient (costaGTTangentialShift h z) - P.solutionGradient z) := by
  have hopen : IsOpen costaGTOuterHalfSquareInterior := isOpen_interior
  have hd0 : DifferentiableAt ℝ P.solution z :=
    (P.solution_regular_interior.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by norm_num)
  have hd1 : DifferentiableAt ℝ P.solution (costaGTTangentialShift h z) :=
    (P.solution_regular_interior.contDiffAt (hopen.mem_nhds hz')).differentiableAt (by norm_num)
  have hs : HasFDerivAt (costaGTTangentialShift h) (ContinuousLinearMap.id ℝ CostaGTPlane) z := by
    change HasFDerivAt (fun y : CostaGTPlane => y + (h,0)) _ z
    exact (hasFDerivAt_id (𝕜 := ℝ) z).add_const ((h,0) : CostaGTPlane)
  have hd := ((hd1.hasFDerivAt.comp z hs).sub hd0.hasFDerivAt).const_mul h⁻¹
  rw [← P.solution_gradient_eq_fderiv _ hz, ← P.solution_gradient_eq_fderiv _ hz'] at hd
  have hlin : (P.solutionGradient (costaGTTangentialShift h z)).comp
      (ContinuousLinearMap.id ℝ CostaGTPlane) - P.solutionGradient z =
      P.solutionGradient (costaGTTangentialShift h z) - P.solutionGradient z := by simp
  rw [hlin] at hd
  exact hd.fderiv

/-- The natural continuous one-sided gradient trace of a tangential quotient. -/
def costaGTTangentialDifferenceGradient (h : ℝ) (G : CostaGTPlane → CostaGTPlane →L[ℝ] ℝ)
    (z : CostaGTPlane) : CostaGTPlane →L[ℝ] ℝ :=
  h⁻¹ • (G (costaGTTangentialShift h z) - G z)

/-- The natural continuous one-sided Hessian trace of a tangential quotient. -/
def costaGTTangentialDifferenceHessian (h : ℝ)
    (H : CostaGTPlane → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ)
    (z : CostaGTPlane) : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ :=
  h⁻¹ • (H (costaGTTangentialShift h z) - H z)

/-- The quotient's traces remain continuous on the overlap of the closed
half-square and its tangential translate. -/
theorem costaGTFlatObliqueProblem_tangentialDifference_traces_continuous
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K) (h : ℝ) :
    let overlap := costaGTOuterHalfSquare ∩ (costaGTTangentialShift h) ⁻¹' costaGTOuterHalfSquare
    ContinuousOn (costaGTTangentialDifference h P.solution) overlap ∧
    ContinuousOn (costaGTTangentialDifferenceGradient h P.solutionGradient) overlap ∧
    ContinuousOn (costaGTTangentialDifferenceHessian h P.solutionHessian) overlap := by
  let A := costaGTOuterHalfSquare ∩ (costaGTTangentialShift h) ⁻¹' costaGTOuterHalfSquare
  have hshift : Continuous (costaGTTangentialShift h) := by
    unfold costaGTTangentialShift
    fun_prop
  have hm : MapsTo (costaGTTangentialShift h) A costaGTOuterHalfSquare := fun _ hz => hz.2
  have h0 : ContinuousOn P.solution A := P.solution_continuous.mono inter_subset_left
  have h1 : ContinuousOn (P.solution ∘ costaGTTangentialShift h) A :=
    P.solution_continuous.comp hshift.continuousOn hm
  have g0 : ContinuousOn P.solutionGradient A := P.solution_gradient_continuous.mono inter_subset_left
  have g1 : ContinuousOn (P.solutionGradient ∘ costaGTTangentialShift h) A :=
    P.solution_gradient_continuous.comp hshift.continuousOn hm
  have j0 : ContinuousOn P.solutionHessian A := P.solution_hessian_continuous.mono inter_subset_left
  have j1 : ContinuousOn (P.solutionHessian ∘ costaGTTangentialShift h) A :=
    P.solution_hessian_continuous.comp hshift.continuousOn hm
  constructor
  · change ContinuousOn (fun z => h⁻¹ * ((P.solution ∘ costaGTTangentialShift h) z - P.solution z)) A
    exact continuousOn_const.mul (h1.sub h0)
  constructor
  · change ContinuousOn (fun z => h⁻¹ • ((P.solutionGradient ∘ costaGTTangentialShift h) z - P.solutionGradient z)) A
    exact (g1.sub g0).const_smul h⁻¹
  · change ContinuousOn (fun z => h⁻¹ • ((P.solutionHessian ∘ costaGTTangentialShift h) z - P.solutionHessian z)) A
    exact (j1.sub j0).const_smul h⁻¹

/-- On the interior overlap, the quotient Hessian trace agrees with its
actual second Fréchet derivative. -/
theorem costaGTFlatObliqueProblem_tangentialDifference_hessian
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (h : ℝ) (z : CostaGTPlane)
    (hz : z ∈ costaGTOuterHalfSquareInterior)
    (hz' : costaGTTangentialShift h z ∈ costaGTOuterHalfSquareInterior) :
    iteratedFDeriv ℝ 2 (costaGTTangentialDifference h P.solution) z =
      costaGTTangentialDifferenceHessian h P.solutionHessian z := by
  have hopen : IsOpen costaGTOuterHalfSquareInterior := isOpen_interior
  have h0 : ContDiffAt ℝ 2 P.solution z := P.solution_regular_interior.contDiffAt (hopen.mem_nhds hz)
  have h1 : ContDiffAt ℝ 2 P.solution (costaGTTangentialShift h z) :=
    P.solution_regular_interior.contDiffAt (hopen.mem_nhds hz')
  have hs : ContDiffAt ℝ 2 (costaGTTangentialShift h) z := by
    unfold costaGTTangentialShift
    fun_prop
  have hc : ContDiffAt ℝ 2 (P.solution ∘ costaGTTangentialShift h) z := h1.comp z hs
  have hsub : ContDiffAt ℝ 2 ((P.solution ∘ costaGTTangentialShift h) - P.solution) z := hc.sub h0
  change iteratedFDeriv ℝ 2 (h⁻¹ • ((P.solution ∘ costaGTTangentialShift h) - P.solution)) z = _
  rw [iteratedFDeriv_const_smul_apply hsub,iteratedFDeriv_sub_apply hc h0]
  have he : iteratedFDeriv ℝ 2 (P.solution ∘ costaGTTangentialShift h) z =
      iteratedFDeriv ℝ 2 P.solution (costaGTTangentialShift h z) := by
    exact iteratedFDeriv_comp_add_right 2 (h,0) z
  rw [he, ← P.solution_hessian_eq_iteratedFDeriv _ hz', ← P.solution_hessian_eq_iteratedFDeriv _ hz]
  rfl

/-- Exact interior equation for the tangential quotient with the original
coefficients. The error contains all six coefficient differences against the
actual shifted jet; no coefficient is silently frozen. -/
theorem costaGTFlatObliqueProblem_tangentialDifference_equation
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (h : ℝ) (z : CostaGTPlane)
    (hz : z ∈ costaGTOuterHalfSquareInterior)
    (hz' : costaGTTangentialShift h z ∈ costaGTOuterHalfSquareInterior) :
    let d := costaGTTangentialDifference h
    let z' := costaGTTangentialShift h z
    costaGTFlatOperator P.a11 P.a12 P.a22 P.b1 P.b2 P.c (d P.solution) z =
      d P.source z -
      d P.a11 z * P.solutionHessian z' ![(1,0),(1,0)] -
      d P.a12 z * (P.solutionHessian z' ![(1,0),(0,1)] + P.solutionHessian z' ![(0,1),(1,0)]) -
      d P.a22 z * P.solutionHessian z' ![(0,1),(0,1)] -
      d P.b1 z * P.solutionGradient z' (1,0) -
      d P.b2 z * P.solutionGradient z' (0,1) -
      d P.c z * P.solution z' := by
  have h0 := P.equation z hz
  have h1 := P.equation (costaGTTangentialShift h z) hz'
  rw [costaGTFlatOperator_eq_jet, ← P.solution_gradient_eq_fderiv _ hz,
    ← P.solution_hessian_eq_iteratedFDeriv _ hz] at h0
  rw [costaGTFlatOperator_eq_jet, ← P.solution_gradient_eq_fderiv _ hz',
    ← P.solution_hessian_eq_iteratedFDeriv _ hz'] at h1
  dsimp only
  rw [costaGTFlatOperator_eq_jet,
    costaGTFlatObliqueProblem_tangentialDifference_fderiv K P h z hz hz',
    costaGTFlatObliqueProblem_tangentialDifference_hessian K P h z hz hz']
  have h0' := congrArg (fun t : ℝ => h⁻¹ * t) h0
  have h1' := congrArg (fun t : ℝ => h⁻¹ * t) h1
  dsimp [costaGTFlatOperatorJet,costaGTTangentialDifference,
    costaGTTangentialDifferenceHessian] at *
  simp only [smul_apply,sub_apply,smul_eq_mul] at *
  nlinarith [h0',h1']

/-- On the flat boundary, the quotient traces satisfy the oblique condition
in the same jet form used by the Schauder problem structure. -/
theorem costaGTFlatObliqueProblem_tangentialDifference_boundary_jet
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (h x : ℝ) (hx : x ∈ costaGTBoundaryInterval)
    (hxh : x+h ∈ costaGTBoundaryInterval) :
    P.beta1 x * costaGTTangentialDifferenceGradient h P.solutionGradient (x,0) (1,0) +
      P.beta2 x * costaGTTangentialDifferenceGradient h P.solutionGradient (x,0) (0,1) +
      costaGTTangentialDifference h P.solution (x,0) =
      costaGTBoundaryDifference h P.boundaryData x -
        costaGTBoundaryDifference h P.beta1 x * P.solutionGradient (x+h,0) (1,0) -
        costaGTBoundaryDifference h P.beta2 x * P.solutionGradient (x+h,0) (0,1) := by
  have he := costaGTFlatObliqueProblem_boundary_tangentialDifference K P h x hx hxh
  simpa [costaGTTangentialDifferenceGradient,costaGTTangentialDifference,
    costaGTTangentialShift,costaGTBoundaryDifference,smul_apply,sub_apply,smul_eq_mul] using he

end SteklovLean.Costa
