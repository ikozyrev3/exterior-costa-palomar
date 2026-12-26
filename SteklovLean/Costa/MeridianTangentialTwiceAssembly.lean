module

public import SteklovLean.Costa.MeridianTangentialQuarterAssembly
public import SteklovLean.Costa.MeridianTangentialQuarterBlank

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

/-- Assemble the twice-scaled operator and oblique vector around a given
solution and its verified interior and boundary equations. -/
theorem costaGTTwiceQuarter_assemble_zeroLowerOrder_problem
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
      P.a11 (costaGTSpatialDilation (1/4) (costaGTSpatialDilation (1/4) z)) * J.hessian z ![(1,0),(1,0)] +
      P.a12 (costaGTSpatialDilation (1/4) (costaGTSpatialDilation (1/4) z)) *
        (J.hessian z ![(1,0),(0,1)] + J.hessian z ![(0,1),(1,0)]) +
      P.a22 (costaGTSpatialDilation (1/4) (costaGTSpatialDilation (1/4) z)) * J.hessian z ![(0,1),(0,1)] = F z)
    (hrobin : ∀ x ∈ costaGTBoundaryInterval,
      costaGTScaledBeta1 (1/4) (costaGTScaledBeta1 (1/4) P.beta1) x * J.gradient (x,0) (1,0) +
      costaGTScaledBeta2 (1/4) (costaGTScaledBeta2 (1/4) P.beta2) x * J.gradient (x,0) (0,1) + V (x,0) = g x) :
    ∃ Q : CostaGTFlatObliqueProblem (costaGTQuarterControls (costaGTQuarterControls K)),
      Q.a11 = costaGTScaledA11 (1/4) (costaGTScaledA11 (1/4) P.a11) ∧
      Q.a12 = costaGTScaledA12 (1/4) (costaGTScaledA12 (1/4) P.a12) ∧
      Q.a22 = costaGTScaledA22 (1/4) (costaGTScaledA22 (1/4) P.a22) ∧
      Q.b1 = 0 ∧ Q.b2 = 0 ∧ Q.c = 0 ∧
      Q.beta1 = costaGTScaledBeta1 (1/4) (costaGTScaledBeta1 (1/4) P.beta1) ∧
      Q.beta2 = costaGTScaledBeta2 (1/4) (costaGTScaledBeta2 (1/4) P.beta2) ∧
      Q.solution = V ∧ Q.solutionGradient = J.gradient ∧ Q.solutionHessian = J.hessian ∧
      Q.source = F ∧ Q.boundaryData = g ∧ Q.boundaryDerivative = dg ∧
      CostaGTBoundaryVectorFirstOrderControls (costaGTQuarterControls (costaGTQuarterControls K)) Q B H := by
  have hblank := costaGTQuarter_homogeneous_coefficient_problem K P B H hP
  obtain ⟨P₁,ha11,ha12,ha22,hb1,hb2,hc,hβ1,hβ2,hcontrols⟩ := hblank
  have heq₁ : ∀ z ∈ costaGTOuterHalfSquareInterior,
      costaGTScaledA11 (1/4) P₁.a11 z * J.hessian z ![(1,0),(1,0)] +
      costaGTScaledA12 (1/4) P₁.a12 z * (J.hessian z ![(1,0),(0,1)] + J.hessian z ![(0,1),(1,0)]) +
      costaGTScaledA22 (1/4) P₁.a22 z * J.hessian z ![(0,1),(0,1)] = F z := by
    intro z hz
    simpa [ha11,ha12,ha22,costaGTScaledA11,costaGTScaledA12,costaGTScaledA22] using heq z hz
  have hrobin₁ : ∀ x ∈ costaGTBoundaryInterval,
      costaGTScaledBeta1 (1/4) P₁.beta1 x * J.gradient (x,0) (1,0) +
      costaGTScaledBeta2 (1/4) P₁.beta2 x * J.gradient (x,0) (0,1) + V (x,0) = g x := by
    intro x hx
    simpa only [hβ1,hβ2] using hrobin x hx
  have hassembled := costaGTQuarter_assemble_zeroLowerOrder_problem (costaGTQuarterControls K) P₁ B H
    hcontrols V J hJ F CF hF g dg CG hg hdg heq₁ hrobin₁
  simpa only [ha11,ha12,ha22,hβ1,hβ2] using hassembled

end SteklovLean.Costa
