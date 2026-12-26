module

public import SteklovLean.Costa.MeridianBoundaryHeightHolderAllOrders
public import SteklovLean.Costa.MeridianFourthTangential

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 30000
set_option maxSynthPendingDepth 8

/-- Recover a full higher Hölder jet from the exact scaled differentiated
problem and the original elliptic equation, with all input jets explicit. -/
theorem costaGTQuarter_tripleScaled_solution_gainOrderHolder_from_tangentialProblem
    (k : ℕ)
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (hb1 : P.b1 = 0) (hb2 : P.b2 = 0) (hc : P.c = 0)
    (CA Cs : ℝ≥0)
    (hf3 : ContDiffOn ℝ (k+2) (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hA : ContDiffOn ℝ (k+1) (fun q => (P.a11 (costaGTSpatialDilation (1/4) q),
      P.a12 (costaGTSpatialDilation (1/4) q),P.a22 (costaGTSpatialDilation (1/4) q))) costaGTQuarterHalfSquare)
    (hAH : HolderOnWith CA K.alpha (iteratedFDerivWithin ℝ (k+1)
      (fun q => (P.a11 (costaGTSpatialDilation (1/4) q),P.a12 (costaGTSpatialDilation (1/4) q),
        P.a22 (costaGTSpatialDilation (1/4) q))) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hs : ContDiffOn ℝ (k+1) (fun q => P.source (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hsH : HolderOnWith Cs K.alpha (iteratedFDerivWithin ℝ (k+1)
      (fun q => P.source (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (K' : CostaGTFlatObliqueControls) (R : CostaGTFlatObliqueProblem K')
    (v : CostaGTPlane → ℝ) (halpha : K'.alpha = K.alpha)
    (hread : ∀ z ∈ costaGTQuarterHalfSquare,
      v z = (1/4:ℝ) * P.solutionGradient (costaGTSpatialDilation (1/4) z) (1,0))
    (hR : R.solution = fun z => v (costaGTSpatialDilation (1/4) z))
    (CR : ℝ≥0)
    (hRreg : ContDiffOn ℝ (k+2) (fun q => R.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hRH : HolderOnWith CR K'.alpha (iteratedFDerivWithin ℝ (k+2)
      (fun q => R.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) :
    let d := costaGTSpatialDilation (1/4)
    let f := fun z => P.solution (d (d (d z)))
    ContDiffOn ℝ (k+3) f costaGTQuarterHalfSquare ∧
    ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (k+3) f costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  obtain ⟨_,hg,CG,hgH⟩ := costaGTQuarter_originalHeight_tangential_CnHolder
    (k+2) K K' P R v hread hR CR hRreg hRH
  apply costaGTQuarter_tripleScaled_solution_gainOrderHolder k K P hb1 hb2 hc CA Cs CG
    hf3 hA hAH hs hsH hg
  simpa only [halpha] using hgH

end SteklovLean.Costa
