module

public import SteklovLean.Costa.MeridianFiveScaledGain
public import SteklovLean.Costa.MeridianFiveScaledTangential

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 50000
set_option maxSynthPendingDepth 8

/-- Recover the full jet after m+2 dilations from the m-times scaled tangential jet. -/
theorem costaGTQuarter_iterated_solution_gainOrderHolder_from_tangentialProblem (m : ℕ)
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
    (hRreg : ContDiffOn ℝ (k+2) (fun q => R.solution ((costaGTSpatialDilation (1/4))^[m] q)) costaGTQuarterHalfSquare)
    (hRH : HolderOnWith CR K'.alpha (iteratedFDerivWithin ℝ (k+2)
      (fun q => R.solution ((costaGTSpatialDilation (1/4))^[m] q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) :
    let d := costaGTSpatialDilation (1/4)
    let f := fun z => P.solution (d (d (d^[m] z)))
    ContDiffOn ℝ (k+3) f costaGTQuarterHalfSquare ∧
    ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (k+3) f costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  obtain ⟨_,hg,CG,hgH⟩ := costaGTQuarter_iterated_originalHeight_tangential_CnHolder m
    (k+2) K K' P R v hread hR CR hRreg hRH
  apply costaGTQuarter_iterated_solution_gainOrderHolder m k K P hb1 hb2 hc CA Cs CG
    hf3 hA hAH hs hsH hg
  simpa only [halpha] using hgH


/-- The canonical differentiated solution supplies its own gradient reading. -/
theorem costaGTQuarter_iterated_solution_gainOrderHolder_from_canonicalTangential (m : ℕ)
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
    (hRreg : ContDiffOn ℝ (k+2) (fun q => R.solution ((costaGTSpatialDilation (1/4))^[m] q)) costaGTQuarterHalfSquare)
    (hRH : HolderOnWith CR K'.alpha (iteratedFDerivWithin ℝ (k+2)
      (fun q => R.solution ((costaGTSpatialDilation (1/4))^[m] q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) :
    let d := costaGTSpatialDilation (1/4)
    let f := fun z => P.solution (d (d (d^[m] z)))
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
  exact costaGTQuarter_iterated_solution_gainOrderHolder_from_tangentialProblem m
    k K P hb1 hb2 hc CA Cs hf3 hA hAH hs hsH K' R v halpha hread hR CR hRreg hRH


end SteklovLean.Costa
