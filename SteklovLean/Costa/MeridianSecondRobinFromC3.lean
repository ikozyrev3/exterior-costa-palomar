module

public import SteklovLean.Costa.MeridianSecondRobinDerivative
public import SteklovLean.Costa.MeridianTangentialThirdTraceFromC3

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 20000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
  weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

/-- The exact second tangential derivative of the differentiated Robin datum,
read from the genuine original gradient, Hessian and tangential third jet. -/
def costaGTSecondRobinExpression (K : CostaGTFlatObliqueControls)
    (P : CostaGTFlatObliqueProblem K) (T : CostaGTPlane [×2]→L[ℝ] ℝ) (x : ℝ) : ℝ :=
  deriv (deriv P.boundaryDerivative) x -
    (deriv (deriv (deriv P.beta1)) x * P.solutionGradient (x,0) (1,0) +
      deriv (deriv P.beta1) x * P.solutionHessian (x,0) ![(1,0),(1,0)] +
      (deriv (deriv P.beta1) x * P.solutionHessian (x,0) ![(1,0),(1,0)] +
        deriv P.beta1 x * T ![(1,0),(1,0)])) -
    (deriv (deriv (deriv P.beta2)) x * P.solutionGradient (x,0) (0,1) +
      deriv (deriv P.beta2) x * P.solutionHessian (x,0) ![(1,0),(0,1)] +
      (deriv (deriv P.beta2) x * P.solutionHessian (x,0) ![(1,0),(0,1)] +
        deriv P.beta2 x * T ![(1,0),(0,1)]))

/-- C³,α regularity of the original height gives a Hölder third-jet field
and the exact derivative of the twice-scaled Robin derivative on the closed
inner boundary segment. -/
theorem costaGTTwiceScaledRobinDerivative_hasDerivAt_of_C3Holder
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (hβ : ∀ x ∈ costaGTBoundaryInterval,
      ContDiffAt ℝ ∞ P.beta1 x ∧ ContDiffAt ℝ ∞ P.beta2 x)
    (hd : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ P.boundaryDerivative x)
    (C : ℝ≥0)
    (hf : ContDiffOn ℝ 3 (fun q => P.solution (costaGTSpatialDilation (1/4) q))
      costaGTQuarterHalfSquare)
    (hthird : HolderOnWith C K.alpha
      (iteratedFDerivWithin ℝ 3 (fun q => P.solution (costaGTSpatialDilation (1/4) q))
        costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) :
    ∃ A : ℝ≥0, ∃ T : CostaGTPlane → (CostaGTPlane [×2]→L[ℝ] ℝ),
      HolderOnWith A K.alpha T costaGTQuarterHalfSquare ∧
      ∀ x ∈ Icc (-(1/128:ℝ)) (1/128),
        HasDerivAt (fun t : ℝ => (1/64:ℝ) * deriv (costaGTTangentialRobinData K P) ((1/16:ℝ)*t))
          ((1/1024:ℝ) * costaGTSecondRobinExpression K P
            (T (costaGTSpatialDilation (1/4) (x,0))) ((1/16:ℝ)*x)) x := by
  have htrace0 := costaGTQuarter_C3Holder_tangentialHessianTrace K P C hf hthird
  obtain ⟨A,T,hT,htrace⟩ := htrace0
  refine ⟨A,T,hT,?_⟩
  intro x hx
  let q : CostaGTPlane := costaGTSpatialDilation (1/4) (x,0)
  have hq : q ∈ costaGTQuarterHalfSquare := by
    simp only [q,costaGTSpatialDilation,costaGTQuarterHalfSquare,mem_prod,Prod.smul_mk,smul_eq_mul,mul_zero]
    exact ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,by norm_num⟩
  have hqside : q.1 ∈ Ioo (-(1/128:ℝ)) (1/128) := by
    change (1/4:ℝ)*x ∈ Ioo (-(1/128:ℝ)) (1/128)
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hy : (1/16:ℝ)*x ∈ costaGTBoundaryIntervalInterior := by
    change (1/16:ℝ)*x ∈ interior (Icc (-(1/32:ℝ)) (1/32))
    rw [interior_Icc]
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hpoint : costaGTSpatialDilation (1/4) q = (((1/16:ℝ)*x),0) := by
    ext <;> simp [q,costaGTSpatialDilation,smul_eq_mul] <;> ring
  have htrace' := htrace q hq hqside
  rw [hpoint] at htrace'
  have hsecond := costaGTTangentialRobinData_secondDerivative K P hβ hd ((1/16:ℝ)*x) hy (T q) htrace'
  have hscale : HasDerivAt (fun t : ℝ => (1/16:ℝ)*t) (1/16:ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul (1/16:ℝ)
  have hh := (hsecond.comp x hscale).const_mul (1/64:ℝ)
  convert hh using 1
  · funext t
    rfl
  · simp only [costaGTSecondRobinExpression]
    ring

end SteklovLean.Costa
