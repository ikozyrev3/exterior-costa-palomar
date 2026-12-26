module

public import SteklovLean.Costa.MeridianFiniteOrderSchauder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 50000
set_option maxSynthPendingDepth 8

/-- Two actual differentiated problems and the exact elliptic equation yield C⁵,α. -/
theorem costaGTQuarter_fiveScaled_C5Holder_of_twoTangentialSchauder
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (hb1 : P.b1 = 0) (hb2 : P.b2 = 0) (hc : P.c = 0)
    (B H : ℝ≥0) (hP : CostaGTBoundaryVectorFirstOrderControls K P B H)
    (hβ : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ P.beta1 x ∧ ContDiffAt ℝ ∞ P.beta2 x)
    (CH CA CS CD : ℝ≥0)
    (hf : ContDiffOn ℝ 4 (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hH : HolderOnWith CH K.alpha (iteratedFDerivWithin ℝ 4
      (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hA : ContDiffOn ℝ 3 (fun q => (P.a11 (costaGTSpatialDilation (1/4) q),
      P.a12 (costaGTSpatialDilation (1/4) q),P.a22 (costaGTSpatialDilation (1/4) q))) costaGTQuarterHalfSquare)
    (hAH : HolderOnWith CA K.alpha (iteratedFDerivWithin ℝ 3
      (fun q => (P.a11 (costaGTSpatialDilation (1/4) q),P.a12 (costaGTSpatialDilation (1/4) q),
        P.a22 (costaGTSpatialDilation (1/4) q))) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hs : ContDiffOn ℝ 3 (fun q => P.source (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hsH : HolderOnWith CS K.alpha (iteratedFDerivWithin ℝ 3
      (fun q => P.source (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hdata : ContDiffOn ℝ 3 P.boundaryDerivative costaGTBoundaryInterval)
    (hdataH : HolderOnWith CD K.alpha (iteratedFDerivWithin ℝ 3 P.boundaryDerivative costaGTBoundaryInterval)
      costaGTBoundaryInterval)
    (hsmooth : ∀ z ∈ interior costaGTQuarterHalfSquare,
      ContDiffAt ℝ ∞ P.solution (costaGTSpatialDilation (1/4) z)) :
    let d := costaGTSpatialDilation (1/4)
    let f := fun z => P.solution (d (d (d (d (d z)))))
    ContDiffOn ℝ 5 f costaGTQuarterHalfSquare ∧ ∃ C : ℝ≥0,
      HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 5 f costaGTQuarterHalfSquare) costaGTQuarterHalfSquare := by
  have hjet : CostaGTTangentialJetData K P B H (1+1) := by
    refine ⟨hb1,hb2,hc,hP,hβ,⟨?_,CH,hH⟩,⟨?_,CA,hAH⟩,⟨?_,CS,hsH⟩,⟨?_,CD,hdataH⟩⟩
    · convert hf using 1 <;> norm_num
    · convert hA using 1 <;> norm_num
    · convert hs using 1 <;> norm_num
    · convert hdata using 1 <;> norm_num
  have hgain := costaGTQuarter_finiteOrderSchauder 1 O K P B H hjet hsmooth
  norm_num only at hgain
  exact hgain

end SteklovLean.Costa
