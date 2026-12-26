module

public import SteklovLean.Costa.BoundaryDifferenceHolderDomain
public import SteklovLean.Costa.BoundaryDifferenceOverlap

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set

/-- Dilation by one quarter maps the standard Schauder square into the fixed
inner square on which the quotient equations hold. -/
theorem costaGTQuarterDilation_outer_to_inner :
    MapsTo (costaGTSpatialDilation (1/4)) costaGTOuterHalfSquare costaGTInnerHalfSquare := by
  intro z hz
  rcases hz with ⟨⟨hl,hr⟩,hb,ht⟩
  change ((-(1/64:ℝ) ≤ (1/4:ℝ)*z.1 ∧ (1/4:ℝ)*z.1 ≤ 1/64) ∧
    (-(1/64:ℝ) ≤ (1/4:ℝ)*z.2 ∧ (1/4:ℝ)*z.2 ≤ 0))
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

/-- The same map takes the open interior into the open interior. -/
theorem costaGTQuarterDilation_outerInterior_to_innerInterior :
    MapsTo (costaGTSpatialDilation (1/4)) costaGTOuterHalfSquareInterior
      (interior costaGTInnerHalfSquare) := by
  intro z hz
  change z ∈ interior costaGTOuterHalfSquare at hz
  simp only [costaGTOuterHalfSquare,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo] at hz
  rcases hz with ⟨⟨hl,hr⟩,hb,ht⟩
  simp only [costaGTInnerHalfSquare,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo]
  change ((-(1/64:ℝ) < (1/4:ℝ)*z.1 ∧ (1/4:ℝ)*z.1 < 1/64) ∧
    (-(1/64:ℝ) < (1/4:ℝ)*z.2 ∧ (1/4:ℝ)*z.2 < 0))
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

/-- The rescaled tangential quotient satisfies the exact interior equation
in the standard Schauder square, with the standard transformed coefficients. -/
theorem costaGTFlatObliqueProblem_quarterRescaled_tangential_jet_equation
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (h : ℝ) (hh : |h| ≤ 1/128) (z : CostaGTPlane)
    (hz : z ∈ costaGTOuterHalfSquareInterior) :
    let r : ℝ := 1/4
    let y := costaGTSpatialDilation r z
    costaGTFlatOperatorJet
      (costaGTScaledA11 r P.a11) (costaGTScaledA12 r P.a12)
      (costaGTScaledA22 r P.a22) (costaGTScaledB1 r P.b1)
      (costaGTScaledB2 r P.b2) (costaGTScaledC r P.c)
      (costaGTTangentialDifference h P.solution y)
      (r • costaGTTangentialDifferenceGradient h P.solutionGradient y)
      (r^2 • costaGTTangentialDifferenceHessian h P.solutionHessian y) z =
      costaGTScaledSource r (costaGTTangentialDifferenceSource K P h) z := by
  have hy := costaGTQuarterDilation_outerInterior_to_innerInterior hz
  obtain ⟨_,_,_,hj,he,_⟩ := costaGTFlatObliqueProblem_fixed_tangentialDifference K P h hh
  have heq := he _ hy
  have hjet := hj _ hy
  rw [costaGTFlatOperator_eq_jet,hjet.1,hjet.2] at heq
  exact costaGTFlatOperatorJet_dilation_of_equation _ _ _ _ _ _ _ _ _ _ _ z heq

/-- The inverse scaling of the two oblique-vector components preserves the
Robin equation on the standard boundary interval. -/
theorem costaGTFlatObliqueProblem_quarterRescaled_tangential_boundary
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (h : ℝ) (hh : |h| ≤ 1/128) (x : ℝ) (hx : x ∈ costaGTBoundaryInterval) :
    let r : ℝ := 1/4
    let y := r*x
    costaGTScaledBeta1 r P.beta1 x *
        ((r • costaGTTangentialDifferenceGradient h P.solutionGradient (y,0)) (1,0)) +
      costaGTScaledBeta2 r P.beta2 x *
        ((r • costaGTTangentialDifferenceGradient h P.solutionGradient (y,0)) (0,1)) +
      costaGTTangentialDifference h P.solution (y,0) =
        costaGTScaledBoundaryData r (costaGTTangentialDifferenceBoundarySource K P h) x := by
  have hy : (1/4:ℝ)*x ∈ Icc (-(1/64:ℝ)) (1/64) := by
    rcases hx with ⟨hl,hr⟩
    constructor <;> linarith
  obtain ⟨_,_,_,_,_,hb⟩ := costaGTFlatObliqueProblem_fixed_tangentialDifference K P h hh
  have he := hb _ hy
  exact (costaGTFlattenedRobinJet_dilation (1/4) x (by norm_num) P.beta1 P.beta2
    (costaGTTangentialDifference h P.solution ((1/4)*x,0))
    (costaGTTangentialDifferenceBoundarySource K P h)
    (costaGTTangentialDifferenceGradient h P.solutionGradient ((1/4)*x,0))).mpr he

/-- Quarter dilation maps the standard domain into the fixed domain on
which the uniform bulk and boundary source estimates have been proved. -/
theorem costaGTQuarterDilation_outer_to_quarter :
    MapsTo (costaGTSpatialDilation (1/4)) costaGTOuterHalfSquare costaGTQuarterHalfSquare := by
  intro z hz
  rcases hz with ⟨⟨hl,hr⟩,hb,ht⟩
  change ((-(1/128:ℝ) ≤ (1/4:ℝ)*z.1 ∧ (1/4:ℝ)*z.1 ≤ 1/128) ∧
    (-(1/128:ℝ) ≤ (1/4:ℝ)*z.2 ∧ (1/4:ℝ)*z.2 ≤ 0))
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

end SteklovLean.Costa
