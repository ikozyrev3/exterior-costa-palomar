module

public import Mathlib.Analysis.InnerProductSpace.NormPow
public import SteklovLean.Costa.BoundaryChartContDiffThree

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 20000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false

/-- The bounded linear inverse to currying a vector-valued Hessian. -/
def costaGTVectorHessianUncurryMap (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    (CostaGTPlane →L[ℝ] (CostaGTPlane →L[ℝ] Y)) →L[ℝ] (CostaGTPlane [×2]→L[ℝ] Y) :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => CostaGTPlane) Y).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ CostaGTPlane (CostaGTPlane →L[ℝ] Y) (CostaGTPlane [×1]→L[ℝ] Y))
      (continuousMultilinearCurryFin1 ℝ CostaGTPlane Y).symm.toContinuousLinearEquiv.toContinuousLinearMap)

@[simp] theorem costaGTVectorHessianUncurryMap_apply
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : CostaGTPlane →L[ℝ] (CostaGTPlane →L[ℝ] Y)) (v w : CostaGTPlane) :
    costaGTVectorHessianUncurryMap Y T ![v,w] = T v w := by
  simp [costaGTVectorHessianUncurryMap,continuousMultilinearCurryFin1_symm_apply]

/-- A vector-valued second within-derivative is recovered from the derivative
of its within-gradient by bounded linear uncurrying. -/
theorem costaGTQuarter_hessian_eq_uncurriedGradientDerivative
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : CostaGTPlane → Y) (z : CostaGTPlane) (hz : z ∈ costaGTQuarterHalfSquare) :
    iteratedFDerivWithin ℝ 2 f costaGTQuarterHalfSquare z =
      costaGTVectorHessianUncurryMap Y
        (fderivWithin ℝ (fderivWithin ℝ f costaGTQuarterHalfSquare) costaGTQuarterHalfSquare z) := by
  apply ContinuousMultilinearMap.ext
  intro v
  have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [hv,costaGTVectorHessianUncurryMap_apply,
    iteratedFDerivWithin_two_apply' f costaGTQuarter_uniqueDiffOn hz]


end SteklovLean.Costa
