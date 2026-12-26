module

public import SteklovLean.Costa.MeridianC3HolderEnds
public import SteklovLean.Costa.MeridianFullGradientC2Holder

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

/-- The actual scaled value and its full original gradient jointly form a
C²,α input jet for the nonlinear coefficient maps. -/
theorem costaGTQuarter_solutionGradient_joint_C2Holder
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (B H : ℝ≥0) (hP : CostaGTBoundaryVectorFirstOrderControls K P B H)
    (C : ℝ≥0)
    (hf : ContDiffOn ℝ 3 (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hthird : HolderOnWith C K.alpha
      (iteratedFDerivWithin ℝ 3 (fun q => P.solution (costaGTSpatialDilation (1/4) q))
        costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) :
    let J := fun q => (P.solution (costaGTSpatialDilation (1/4) q),
      P.solutionGradient (costaGTSpatialDilation (1/4) q))
    ContDiffOn ℝ 2 J costaGTQuarterHalfSquare ∧
    ∃ A : ℝ≥0, HolderOnWith A K.alpha (iteratedFDerivWithin ℝ 2 J costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  intro J
  let d := costaGTSpatialDilation (1/4)
  let f := fun q => P.solution (d q)
  let G := fun q => P.solutionGradient (d q)
  have hu := costaGTQuarter_uniqueDiffOn
  have hf2 : ContDiffOn ℝ 2 f costaGTQuarterHalfSquare := hf.of_le (by norm_num)
  have hG0 := costaGTQuarter_originalGradient_C2Holder K P C hf hthird
  obtain ⟨hG,AG,hGholder⟩ := hG0
  have hestimate0 := O.apply K B H
  obtain ⟨CS,hCS,hestimate⟩ := hestimate0
  let N := P.solutionSup + P.sourceSup + P.sourceHolder + P.boundarySup +
    P.boundaryDerivativeSup + P.boundaryDerivativeHolder
  have hH : HolderOnWith (CS*N) K.alpha P.solutionHessian costaGTInnerHalfSquare := by
    simpa only [N] using (hestimate P hP).2
  have hHq := costaGTQuarter_dilate_innerHolder K.alpha (CS*N) P.solutionHessian hH
  let Ls : (CostaGTPlane [×2]→L[ℝ] ℝ) →L[ℝ] (CostaGTPlane [×2]→L[ℝ] ℝ) :=
    (1/16:ℝ) • ContinuousLinearMap.id ℝ _
  have hLip : LipschitzOnWith ‖Ls‖₊ Ls Set.univ := Ls.lipschitzWith.lipschitzOnWith
  have hLH := hLip.holderOnWith.comp hHq (by intro q hq; trivial)
  have hfHolder : HolderOnWith (‖Ls‖₊*(CS*N)) K.alpha
      (iteratedFDerivWithin ℝ 2 f costaGTQuarterHalfSquare) costaGTQuarterHalfSquare := by
    intro x hx y hy
    rw [costaGTScaledSolution_iteratedFDerivWithin_two K P x hx,
      costaGTScaledSolution_iteratedFDerivWithin_two K P y hy]
    simpa [Ls,d,Function.comp_def] using hLH x hx y hy
  have hpair := costaHolderOnWith_prod costaGTQuarterHalfSquare K.alpha (‖Ls‖₊*(CS*N)) AG
    (iteratedFDerivWithin ℝ 2 f costaGTQuarterHalfSquare)
    (iteratedFDerivWithin ℝ 2 G costaGTQuarterHalfSquare) hfHolder hGholder
  let L := (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ
    (CostaGTPlane →L[ℝ] ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hL : LipschitzOnWith ‖L‖₊ L Set.univ := L.lipschitzWith.lipschitzOnWith
  have hLpair := hL.holderOnWith.comp hpair (by intro q hq; trivial)
  refine ⟨hf2.prodMk hG,‖L‖₊ * max (‖Ls‖₊*(CS*N)) AG,?_⟩
  intro x hx y hy
  have heq (z : CostaGTPlane) (hz : z ∈ costaGTQuarterHalfSquare) :
      iteratedFDerivWithin ℝ 2 J costaGTQuarterHalfSquare z =
        L (iteratedFDerivWithin ℝ 2 f costaGTQuarterHalfSquare z,
          iteratedFDerivWithin ℝ 2 G costaGTQuarterHalfSquare z) := by
    change iteratedFDerivWithin ℝ 2 (fun q => (f q,G q)) costaGTQuarterHalfSquare z = _
    rw [iteratedFDerivWithin_prodMk (hf2 z hz) (hG z hz) hu hz (by norm_num)]
    rfl
  rw [heq x hx,heq y hy]
  simpa [L,Function.comp_def] using hLpair x hx y hy

end SteklovLean.Costa
