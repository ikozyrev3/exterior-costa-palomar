module

public import SteklovLean.Costa.MeridianBoundaryGainFromTangential
public import SteklovLean.Costa.MeridianQuarterFromOuterHolder
public import SteklovLean.Costa.MeridianRepeatSchauderGain

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 50000
set_option maxSynthPendingDepth 8

/-- The exact canonical tangential solution supplies its own gradient reading. -/
theorem costaGTQuarter_tripleScaled_solution_gainOrderHolder_from_canonicalTangential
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
    (halpha : K'.alpha = K.alpha)
    (hR : let d := costaGTSpatialDilation (1/4)
      R.solution = fun z => (fderivWithin ℝ (fun q => P.solution (d q)) costaGTQuarterHalfSquare (d z)) (1,0))
    (CR : ℝ≥0)
    (hRreg : ContDiffOn ℝ (k+2) (fun q => R.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hRH : HolderOnWith CR K'.alpha (iteratedFDerivWithin ℝ (k+2)
      (fun q => R.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) :
    let d := costaGTSpatialDilation (1/4)
    let f := fun z => P.solution (d (d (d z)))
    ContDiffOn ℝ (k+3) f costaGTQuarterHalfSquare ∧
    ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (k+3) f costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  let d := costaGTSpatialDilation (1/4)
  let v := fun z => fderivWithin ℝ (fun q => P.solution (d q)) costaGTQuarterHalfSquare z (1,0)
  have hread (z : CostaGTPlane) (hz : z ∈ costaGTQuarterHalfSquare) :
      v z = (1/4:ℝ) * P.solutionGradient (d z) (1,0) := by
    have hh := costaGTQuarter_compWithinDerivative P.solution P.solutionGradient
      (costaGTFlatObliqueProblem_solution_hasFDerivWithinAt K P) z hz
    have he := hh.fderivWithin (costaGTQuarter_uniqueDiffOn z hz)
    change (fderivWithin ℝ (fun q => P.solution (d q)) costaGTQuarterHalfSquare z) (1,0) = _
    rw [he]
    simp [d,smul_apply,smul_eq_mul]
  exact costaGTQuarter_tripleScaled_solution_gainOrderHolder_from_tangentialProblem
    k K P hb1 hb2 hc CA Cs hf3 hA hAH hs hsH K' R v halpha hread hR CR hRreg hRH

/-- Construct the differentiated problem, apply Schauder, and recover the full fourth jet. -/
theorem costaGTQuarter_tripleScaled_solution_C4Holder_of_assembledSchauder
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (hb1 : P.b1 = 0) (hb2 : P.b2 = 0) (hc : P.c = 0)
    (B H : ℝ≥0) (hP : CostaGTBoundaryVectorFirstOrderControls K P B H)
    (hβ : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ P.beta1 x ∧ ContDiffAt ℝ ∞ P.beta2 x)
    (CH CA CS CD : ℝ≥0)
    (hf : ContDiffOn ℝ 3 (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hH : HolderOnWith CH K.alpha (iteratedFDerivWithin ℝ 3
      (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hA : ContDiffOn ℝ 2 (fun q => (P.a11 (costaGTSpatialDilation (1/4) q),
      P.a12 (costaGTSpatialDilation (1/4) q),P.a22 (costaGTSpatialDilation (1/4) q))) costaGTQuarterHalfSquare)
    (hAH : HolderOnWith CA K.alpha (iteratedFDerivWithin ℝ 2
      (fun q => (P.a11 (costaGTSpatialDilation (1/4) q),P.a12 (costaGTSpatialDilation (1/4) q),
        P.a22 (costaGTSpatialDilation (1/4) q))) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hs : ContDiffOn ℝ 2 (fun q => P.source (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hsH : HolderOnWith CS K.alpha (iteratedFDerivWithin ℝ 2
      (fun q => P.source (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hdata : ContDiffOn ℝ 2 P.boundaryDerivative costaGTBoundaryInterval)
    (hdataH : HolderOnWith CD K.alpha (iteratedFDerivWithin ℝ 2 P.boundaryDerivative costaGTBoundaryInterval)
      costaGTBoundaryInterval)
    (hinterior : let d := costaGTSpatialDilation (1/4)
      let v := fun z => fderivWithin ℝ (fun q => P.solution (d q)) costaGTQuarterHalfSquare z (1,0)
      ∀ z ∈ interior costaGTQuarterHalfSquare,
        ContDiffAt ℝ 3 (fun q => v (d q)) (d z)) :
    let d := costaGTSpatialDilation (1/4)
    let f := fun z => P.solution (d (d (d z)))
    ContDiffOn ℝ 4 f costaGTQuarterHalfSquare ∧
    ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 4 f costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  obtain ⟨Q,_,_,_,hb1Q,hb2Q,hcQ,_,_,hsol,_,_,_,hcontrols,
    ⟨hsource,CSQ,hsourceH⟩,⟨hdataQ,CDQ,hdataQH⟩,⟨hAQ,CAQ,hAQH⟩,_,hβQ,_,_,_⟩ :=
    costaGTTwiceQuarter_assemble_tangential_with_nextJets 0 K P hb1 hb2 hc B H hP hβ CH CA CS CD
      hf hH hA hAH hs hsH hdata hdataH
  have hC3 : ∀ z ∈ interior costaGTQuarterHalfSquare,
      ContDiffAt ℝ 3 Q.solution (costaGTSpatialDilation (1/4) z) := by
    intro z hz
    rw [hsol]
    exact hinterior z hz
  obtain ⟨hreg,CR,hholder⟩ := costaGTQuarter_C3Holder_of_iteratedC1Jets_and_Schauder O
    (costaGTQuarterControls (costaGTQuarterControls K)) Q B H hcontrols hb1Q hb2Q hcQ
    CSQ CAQ CDQ hsource hsourceH hAQ hAQH hβQ hdataQ hdataQH hC3
  exact costaGTQuarter_tripleScaled_solution_gainOrderHolder_from_canonicalTangential
    1 K P hb1 hb2 hc CA CS hf hA hAH hs hsH _ Q rfl hsol CR hreg
      (by simpa [costaGTQuarterControls] using hholder)

end SteklovLean.Costa
