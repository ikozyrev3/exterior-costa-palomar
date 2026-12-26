module

public import SteklovLean.Costa.BoundaryTangentialDifference

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set

/-- A fixed inner half-square survives every sufficiently small tangential
translation, including its boundary segment. -/
theorem costaGTInnerHalfSquare_tangential_overlap (h : ℝ) (hh : |h| ≤ 1 / 128) :
    costaGTInnerHalfSquare ⊆ costaGTOuterHalfSquare ∩
      (costaGTTangentialShift h) ⁻¹' costaGTOuterHalfSquare := by
  have hh' := abs_le.mp hh
  intro z hz
  rcases hz with ⟨hzx,hzy⟩
  rcases hzx with ⟨hl,hr⟩
  rcases hzy with ⟨hb,ht⟩
  constructor
  · exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,ht⟩⟩
  · change z + (h,0) ∈ costaGTOuterHalfSquare
    simp only [costaGTOuterHalfSquare,mem_prod,mem_Icc,Prod.fst_add,Prod.snd_add,add_zero]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,ht⟩⟩

/-- Interior points of that fixed half-square remain interior after the
same translations, so their Fréchet derivatives are the intrinsic ones. -/
theorem costaGTInnerHalfSquareInterior_tangential_overlap (h : ℝ) (hh : |h| ≤ 1 / 128) :
    interior costaGTInnerHalfSquare ⊆ costaGTOuterHalfSquareInterior ∩
      (costaGTTangentialShift h) ⁻¹' costaGTOuterHalfSquareInterior := by
  have hh' := abs_le.mp hh
  intro z hz
  simp only [costaGTInnerHalfSquare,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo] at hz
  rcases hz with ⟨⟨hl,hr⟩,hb,ht⟩
  change z ∈ interior costaGTOuterHalfSquare ∧
    costaGTTangentialShift h z ∈ interior costaGTOuterHalfSquare
  simp only [costaGTOuterHalfSquare,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo,
    costaGTTangentialShift,Prod.fst_add,Prod.snd_add,add_zero]
  constructor
  · constructor
    · constructor <;> linarith
    · constructor <;> linarith
  · constructor
    · constructor <;> linarith
    · constructor <;> linarith

/-- The inner boundary segment stays in the domain of both one-sided
boundary equations for every permitted shift. -/
theorem costaGTInnerBoundary_tangential_overlap (h x : ℝ) (hh : |h| ≤ 1 / 128)
    (hx : x ∈ Icc (-(1/64:ℝ)) (1/64)) :
    x ∈ costaGTBoundaryInterval ∧ x+h ∈ costaGTBoundaryInterval := by
  have hh' := abs_le.mp hh
  rcases hx with ⟨hl,hr⟩
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

/-- The exact bulk forcing of a tangential difference quotient. -/
def costaGTTangentialDifferenceSource (K : CostaGTFlatObliqueControls)
    (P : CostaGTFlatObliqueProblem K) (h : ℝ) (z : CostaGTPlane) : ℝ :=
  let d := costaGTTangentialDifference h
  let z' := costaGTTangentialShift h z
  d P.source z -
    d P.a11 z * P.solutionHessian z' ![(1,0),(1,0)] -
    d P.a12 z * (P.solutionHessian z' ![(1,0),(0,1)] + P.solutionHessian z' ![(0,1),(1,0)]) -
    d P.a22 z * P.solutionHessian z' ![(0,1),(0,1)] -
    d P.b1 z * P.solutionGradient z' (1,0) -
    d P.b2 z * P.solutionGradient z' (0,1) -
    d P.c z * P.solution z'

/-- The exact one-sided boundary forcing of a tangential difference quotient. -/
def costaGTTangentialDifferenceBoundarySource (K : CostaGTFlatObliqueControls)
    (P : CostaGTFlatObliqueProblem K) (h x : ℝ) : ℝ :=
  costaGTBoundaryDifference h P.boundaryData x -
    costaGTBoundaryDifference h P.beta1 x * P.solutionGradient (x+h,0) (1,0) -
    costaGTBoundaryDifference h P.beta2 x * P.solutionGradient (x+h,0) (0,1)

/-- On a fixed half-square, independent of the step, the quotient solves the
exact differentiated interior and boundary problems and carries continuous
one-sided value, gradient and Hessian traces. -/
theorem costaGTFlatObliqueProblem_fixed_tangentialDifference
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (h : ℝ) (hh : |h| ≤ 1 / 128) :
    ContinuousOn (costaGTTangentialDifference h P.solution) costaGTInnerHalfSquare ∧
    ContinuousOn (costaGTTangentialDifferenceGradient h P.solutionGradient) costaGTInnerHalfSquare ∧
    ContinuousOn (costaGTTangentialDifferenceHessian h P.solutionHessian) costaGTInnerHalfSquare ∧
    (∀ z ∈ interior costaGTInnerHalfSquare,
      fderiv ℝ (costaGTTangentialDifference h P.solution) z =
        costaGTTangentialDifferenceGradient h P.solutionGradient z ∧
      iteratedFDeriv ℝ 2 (costaGTTangentialDifference h P.solution) z =
        costaGTTangentialDifferenceHessian h P.solutionHessian z) ∧
    (∀ z ∈ interior costaGTInnerHalfSquare,
      costaGTFlatOperator P.a11 P.a12 P.a22 P.b1 P.b2 P.c
        (costaGTTangentialDifference h P.solution) z = costaGTTangentialDifferenceSource K P h z) ∧
    ∀ x ∈ Icc (-(1/64:ℝ)) (1/64),
      P.beta1 x * costaGTTangentialDifferenceGradient h P.solutionGradient (x,0) (1,0) +
        P.beta2 x * costaGTTangentialDifferenceGradient h P.solutionGradient (x,0) (0,1) +
        costaGTTangentialDifference h P.solution (x,0) = costaGTTangentialDifferenceBoundarySource K P h x := by
  obtain ⟨h0,h1,h2⟩ := costaGTFlatObliqueProblem_tangentialDifference_traces_continuous K P h
  have hsub := costaGTInnerHalfSquare_tangential_overlap h hh
  refine ⟨h0.mono hsub,h1.mono hsub,h2.mono hsub,?_,?_,?_⟩
  · intro z hz
    obtain ⟨hz0,hz1⟩ := costaGTInnerHalfSquareInterior_tangential_overlap h hh hz
    exact ⟨costaGTFlatObliqueProblem_tangentialDifference_fderiv K P h z hz0 hz1,
      costaGTFlatObliqueProblem_tangentialDifference_hessian K P h z hz0 hz1⟩
  · intro z hz
    obtain ⟨hz0,hz1⟩ := costaGTInnerHalfSquareInterior_tangential_overlap h hh hz
    exact costaGTFlatObliqueProblem_tangentialDifference_equation K P h z hz0 hz1
  · intro x hx
    obtain ⟨hx0,hx1⟩ := costaGTInnerBoundary_tangential_overlap h x hh hx
    exact costaGTFlatObliqueProblem_tangentialDifference_boundary_jet K P h x hx0 hx1

end SteklovLean.Costa
