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
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
  weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

/-- A locally smooth map has a C²,α within-jet on the compact quarter
square for any exponent at most one. -/
theorem costaGTQuarter_smooth_C2Holder
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (α : ℝ≥0) (hα : α ≤ 1) (f : CostaGTPlane → Y)
    (hf : ∀ z ∈ costaGTQuarterHalfSquare, ContDiffAt ℝ ∞ f z) :
    ContDiffOn ℝ 2 f costaGTQuarterHalfSquare ∧
    ∃ A : ℝ≥0, HolderOnWith A α (iteratedFDerivWithin ℝ 2 f costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  have hcompact : IsCompact costaGTQuarterHalfSquare := isCompact_Icc.prod isCompact_Icc
  have hconv : Convex ℝ costaGTQuarterHalfSquare := (convex_Icc _ _).prod (convex_Icc _ _)
  have hf2 : ContDiffOn ℝ 2 f costaGTQuarterHalfSquare := by
    intro z hz
    exact ((hf z hz).of_le (by simp)).contDiffWithinAt
  have hder : ContDiffOn ℝ 1 (iteratedFDeriv ℝ 2 f) costaGTQuarterHalfSquare := by
    intro z hz
    exact ((hf z hz).iteratedFDeriv_right (i := 2) (m := 1) (by simp)).contDiffWithinAt
  obtain ⟨A,hA⟩ := hder.exists_lipschitzOnWith one_ne_zero hconv hcompact
  obtain ⟨A',hA'⟩ := HolderOnWith.exists_holderOnWith_of_le ⟨A,hA.holderOnWith⟩ hα hcompact.isBounded
  refine ⟨hf2,A',?_⟩
  intro x hx y hy
  rw [iteratedFDerivWithin_eq_iteratedFDeriv costaGTQuarter_uniqueDiffOn
    ((hf x hx).of_le (by simp)) hx,
    iteratedFDerivWithin_eq_iteratedFDeriv costaGTQuarter_uniqueDiffOn
      ((hf y hy).of_le (by simp)) hy]
  exact hA' x hx y hy

/-- Pairing two C²,α within-jets preserves their exact carrier and regularity. -/
theorem costaGTQuarter_pair_C2Holder
    {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (α A B : ℝ≥0) (f : CostaGTPlane → Y) (g : CostaGTPlane → Z)
    (hf : ContDiffOn ℝ 2 f costaGTQuarterHalfSquare)
    (hg : ContDiffOn ℝ 2 g costaGTQuarterHalfSquare)
    (hF : HolderOnWith A α (iteratedFDerivWithin ℝ 2 f costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hG : HolderOnWith B α (iteratedFDerivWithin ℝ 2 g costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) :
    ContDiffOn ℝ 2 (fun z => (f z,g z)) costaGTQuarterHalfSquare ∧
    ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDerivWithin ℝ 2 (fun z => (f z,g z))
      costaGTQuarterHalfSquare) costaGTQuarterHalfSquare := by
  let L := (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin 2 => CostaGTPlane) Y Z).toContinuousLinearEquiv.toContinuousLinearMap
  have hpair := costaHolderOnWith_prod costaGTQuarterHalfSquare α A B
    (iteratedFDerivWithin ℝ 2 f costaGTQuarterHalfSquare)
    (iteratedFDerivWithin ℝ 2 g costaGTQuarterHalfSquare) hF hG
  have hL : LipschitzOnWith ‖L‖₊ L Set.univ := L.lipschitzWith.lipschitzOnWith
  have hLpair := hL.holderOnWith.comp hpair (by intro z hz; trivial)
  refine ⟨hf.prodMk hg,‖L‖₊*max A B,?_⟩
  intro x hx y hy
  have heq (z : CostaGTPlane) (hz : z ∈ costaGTQuarterHalfSquare) :
      iteratedFDerivWithin ℝ 2 (fun q => (f q,g q)) costaGTQuarterHalfSquare z =
        L (iteratedFDerivWithin ℝ 2 f costaGTQuarterHalfSquare z,
          iteratedFDerivWithin ℝ 2 g costaGTQuarterHalfSquare z) := by
    rw [iteratedFDerivWithin_prodMk (hf z hz) (hg z hz) costaGTQuarter_uniqueDiffOn hz (by norm_num)]
    rfl
  rw [heq x hx,heq y hy]
  simpa [L,Function.comp_def] using hLpair x hx y hy

end SteklovLean.Costa
