module

public import SteklovLean.Costa.MeridianDifferentiatedRobin

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 20000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false

/-- An actual tangential derivative of the Hessian gives the second
ordinary derivative of the differentiated Robin datum. -/
theorem costaGTTangentialRobinData_secondDerivative
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (hβ : ∀ x ∈ costaGTBoundaryInterval,
      ContDiffAt ℝ ∞ P.beta1 x ∧ ContDiffAt ℝ ∞ P.beta2 x)
    (hd : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ P.boundaryDerivative x)
    (x : ℝ) (hx : x ∈ costaGTBoundaryIntervalInterior)
    (T : CostaGTPlane [×2]→L[ℝ] ℝ)
    (hT : HasDerivAt (fun t : ℝ => P.solutionHessian ((x,0)+(t,0))) T 0) :
    HasDerivAt (deriv (costaGTTangentialRobinData K P))
      (deriv (deriv P.boundaryDerivative) x -
        (deriv (deriv (deriv P.beta1)) x * P.solutionGradient (x,0) (1,0) +
          deriv (deriv P.beta1) x * P.solutionHessian (x,0) ![(1,0),(1,0)] +
          (deriv (deriv P.beta1) x * P.solutionHessian (x,0) ![(1,0),(1,0)] +
            deriv P.beta1 x * T ![(1,0),(1,0)])) -
        (deriv (deriv (deriv P.beta2)) x * P.solutionGradient (x,0) (0,1) +
          deriv (deriv P.beta2) x * P.solutionHessian (x,0) ![(1,0),(0,1)] +
          (deriv (deriv P.beta2) x * P.solutionHessian (x,0) ![(1,0),(0,1)] +
            deriv P.beta2 x * T ![(1,0),(0,1)]))) x := by
  have hH : HasDerivAt (fun t : ℝ => P.solutionHessian (t,0)) T x := by
    have ht : HasDerivAt (fun t : ℝ => t-x) 1 x := by simpa using (hasDerivAt_id x).sub_const x
    have hT' : HasDerivAt (fun t : ℝ => P.solutionHessian ((x,0)+(t,0))) T (x-x) := by
      simpa using hT
    have hh := hT'.scomp x (h := fun t : ℝ => t-x) ht
    convert hh using 1
    · funext t
      congr 1
      ext <;> simp
    · simp
  let E11 := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ ![(1,0),(1,0)]
  let E12 := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ ![(1,0),(0,1)]
  have hH11 : HasDerivAt (fun t : ℝ => P.solutionHessian (t,0) ![(1,0),(1,0)])
      (T ![(1,0),(1,0)]) x := by simpa [E11,Function.comp_def] using E11.hasFDerivAt.comp_hasDerivAt x hH
  have hH12 : HasDerivAt (fun t : ℝ => P.solutionHessian (t,0) ![(1,0),(0,1)])
      (T ![(1,0),(0,1)]) x := by simpa [E12,Function.comp_def] using E12.hasFDerivAt.comp_hasDerivAt x hH
  have hg1 := costaGTFlatObliqueProblem_boundaryGradient_hasDerivAt K P (1,0) x hx
  have hg2 := costaGTFlatObliqueProblem_boundaryGradient_hasDerivAt K P (0,1) x hx
  have hb1 := (hβ x (interior_subset hx)).1
  have hb2 := (hβ x (interior_subset hx)).2
  have hb11 := (hb1.derivWithin (m := 2) (by simp)).differentiableAt (by norm_num)
  have hb12 := ((hb1.derivWithin (m := 2) (by simp)).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hb21 := (hb2.derivWithin (m := 2) (by simp)).differentiableAt (by norm_num)
  have hb22 := ((hb2.derivWithin (m := 2) (by simp)).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd1 := ((hd x (interior_subset hx)).derivWithin (m := 1) (by simp)).differentiableAt (by norm_num)
  have hphi := (hd1.hasDerivAt.sub ((hb12.hasDerivAt.mul hg1).add (hb11.hasDerivAt.mul hH11))).sub
    ((hb22.hasDerivAt.mul hg2).add (hb21.hasDerivAt.mul hH12))
  have heq : (fun t => deriv (costaGTTangentialRobinData K P) t) =ᶠ[𝓝 x]
      (fun t => deriv P.boundaryDerivative t -
        (deriv (deriv P.beta1) t * P.solutionGradient (t,0) (1,0) +
          deriv P.beta1 t * P.solutionHessian (t,0) ![(1,0),(1,0)]) -
        (deriv (deriv P.beta2) t * P.solutionGradient (t,0) (0,1) +
          deriv P.beta2 t * P.solutionHessian (t,0) ![(1,0),(0,1)])) := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    have hb1y := (hβ y (interior_subset hy)).1
    have hb2y := (hβ y (interior_subset hy)).2
    exact (costaGTTangentialRobinData_hasDerivAt K P y hy
      ((hb1y.derivWithin (m := 1) (by simp)).differentiableAt (by norm_num))
      ((hb2y.derivWithin (m := 1) (by simp)).differentiableAt (by norm_num))
      ((hd y (interior_subset hy)).differentiableAt (by simp))).deriv
  exact hphi.congr_of_eventuallyEq heq


/-- Pulling an inner boundary Hölder field back by x ↦ x/16 keeps its
supremum and Hölder constants on the standard boundary segment. -/
theorem costaGTBoundary_oneSixteenth_realHolder
    (α M L : ℝ) (hα : 0 ≤ α) (hL : 0 ≤ L) (f : ℝ → ℝ)
    (hf : costaGTRealHolderBound (Icc (-(1/128:ℝ)) (1/128)) α M L f) :
    costaGTRealHolderBound costaGTBoundaryInterval α M L (fun x => f ((1/16:ℝ)*x)) := by
  have hmap (x : ℝ) (hx : x ∈ costaGTBoundaryInterval) :
      (1/16:ℝ)*x ∈ Icc (-(1/128:ℝ)) (1/128) :=
    ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hdist (x y : ℝ) : dist ((1/16:ℝ)*x) ((1/16:ℝ)*y) ≤ dist x y := by
    simp only [Real.dist_eq,← mul_sub,abs_mul]
    norm_num
    nlinarith [abs_nonneg (x-y)]
  constructor
  · intro x hx
    exact hf.1 _ (hmap x hx)
  · intro x hx y hy
    have hp := Real.rpow_le_rpow dist_nonneg (hdist x y) hα
    exact (hf.2 _ (hmap x hx) _ (hmap y hy)).trans (mul_le_mul_of_nonneg_left hp hL)

end SteklovLean.Costa
