module

public import Mathlib.Analysis.InnerProductSpace.NormPow
public import SteklovLean.Costa.BoundaryChartContDiffThree

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 30000
set_option maxSynthPendingDepth 8

/-- A Hölder nth within-derivative of the full gradient controls the
(n+1)st within-derivative by bounded uncurrying. -/
theorem costaGTQuarter_nextWithinHolder_of_gradient
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (n : ℕ) (α C : ℝ≥0) (f : CostaGTPlane → Y)
    (hD : HolderOnWith C α (iteratedFDerivWithin ℝ n
      (fderivWithin ℝ f costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) :
    ∃ A : ℝ≥0, HolderOnWith A α (iteratedFDerivWithin ℝ (n+1) f costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  let L := (continuousMultilinearCurryRightEquiv' ℝ n CostaGTPlane Y).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : LipschitzOnWith ‖L‖₊ L Set.univ := L.lipschitzWith.lipschitzOnWith
  have hh := hL.holderOnWith.comp hD (by intro z hz; trivial)
  refine ⟨‖L‖₊*C,?_⟩
  intro x hx y hy
  rw [iteratedFDerivWithin_succ_eq_comp_right costaGTQuarter_uniqueDiffOn hx,
    iteratedFDerivWithin_succ_eq_comp_right costaGTQuarter_uniqueDiffOn hy]
  simpa [L,Function.comp_def] using hh x hx y hy

/-- Bounded linear readings preserve any finite-order Hölder within-jet. -/
theorem costaGTQuarter_linearReading_jetHolder
    {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (n : ℕ) (α C : ℝ≥0) (f : CostaGTPlane → Y) (L : Y →L[ℝ] Z)
    (hf : ContDiffOn ℝ n f costaGTQuarterHalfSquare)
    (hD : HolderOnWith C α (iteratedFDerivWithin ℝ n f costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) :
    ∃ A : ℝ≥0, HolderOnWith A α (iteratedFDerivWithin ℝ n (L ∘ f) costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  let R := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin n => CostaGTPlane) Y Z) L
  have hR : LipschitzOnWith ‖R‖₊ R Set.univ := R.lipschitzWith.lipschitzOnWith
  have hh := hR.holderOnWith.comp hD (by intro z hz; trivial)
  refine ⟨‖R‖₊*C,?_⟩
  intro x hx y hy
  rw [L.iteratedFDerivWithin_comp_left (hf x hx) costaGTQuarter_uniqueDiffOn hx (by norm_num),
    L.iteratedFDerivWithin_comp_left (hf y hy) costaGTQuarter_uniqueDiffOn hy (by norm_num)]
  simpa [R,Function.comp_def] using hh x hx y hy


end SteklovLean.Costa
