module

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

/-- The Schauder gain retains every finite input jet of the assembled problem. -/
theorem costaGTTwiceQuarter_assemble_higherJets_with_Schauder
    (k : ℕ)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (hb1 : P.b1 = 0) (hb2 : P.b2 = 0) (hc : P.c = 0)
    (B H : ℝ≥0) (hP : CostaGTBoundaryVectorFirstOrderControls K P B H)
    (hβ : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ P.beta1 x ∧ ContDiffAt ℝ ∞ P.beta2 x)
    (CH CA CS CD : ℝ≥0)
    (hf : ContDiffOn ℝ (k+3) (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hH : HolderOnWith CH K.alpha (iteratedFDerivWithin ℝ (k+3)
      (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hA : ContDiffOn ℝ (k+2) (fun q => (P.a11 (costaGTSpatialDilation (1/4) q),
      P.a12 (costaGTSpatialDilation (1/4) q),P.a22 (costaGTSpatialDilation (1/4) q))) costaGTQuarterHalfSquare)
    (hAH : HolderOnWith CA K.alpha (iteratedFDerivWithin ℝ (k+2)
      (fun q => (P.a11 (costaGTSpatialDilation (1/4) q),P.a12 (costaGTSpatialDilation (1/4) q),
        P.a22 (costaGTSpatialDilation (1/4) q))) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hs : ContDiffOn ℝ (k+2) (fun q => P.source (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hsH : HolderOnWith CS K.alpha (iteratedFDerivWithin ℝ (k+2)
      (fun q => P.source (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hdata : ContDiffOn ℝ (k+2) P.boundaryDerivative costaGTBoundaryInterval)
    (hdataH : HolderOnWith CD K.alpha (iteratedFDerivWithin ℝ (k+2) P.boundaryDerivative costaGTBoundaryInterval)
      costaGTBoundaryInterval)
    (hinterior : let d := costaGTSpatialDilation (1/4)
      let v := fun z => fderivWithin ℝ (fun q => P.solution (d q)) costaGTQuarterHalfSquare z (1,0)
      ∀ z ∈ interior costaGTQuarterHalfSquare, ContDiffAt ℝ 3 (fun q => v (d q)) (d z)) :
    let d := costaGTSpatialDilation (1/4)
    let v := fun z => fderivWithin ℝ (fun q => P.solution (d q)) costaGTQuarterHalfSquare z (1,0)
    let f := fun q => (P.source (d q),P.a11 (d q),P.a12 (d q),P.a22 (d q))
    let F := fun z => costaGTTangentialBulkFromJets
      ((4:ℝ) • (fderivWithin ℝ f costaGTQuarterHalfSquare z) (1,0),P.solutionHessian (d z))
    ∃ Q : CostaGTFlatObliqueProblem (costaGTQuarterControls (costaGTQuarterControls K)),
      Q.a11 = costaGTScaledA11 (1/4) (costaGTScaledA11 (1/4) P.a11) ∧
      Q.a12 = costaGTScaledA12 (1/4) (costaGTScaledA12 (1/4) P.a12) ∧
      Q.a22 = costaGTScaledA22 (1/4) (costaGTScaledA22 (1/4) P.a22) ∧
      Q.b1 = 0 ∧ Q.b2 = 0 ∧ Q.c = 0 ∧
      Q.beta1 = costaGTScaledBeta1 (1/4) (costaGTScaledBeta1 (1/4) P.beta1) ∧
      Q.beta2 = costaGTScaledBeta2 (1/4) (costaGTScaledBeta2 (1/4) P.beta2) ∧
      Q.solution = (fun z => v (d z)) ∧
      Q.source = (fun z => (1/1024:ℝ) * F (d z)) ∧
      Q.boundaryData = (fun x => (1/4:ℝ) * costaGTTangentialRobinData K P ((1/16:ℝ)*x)) ∧
      Q.boundaryDerivative = (fun x => (1/64:ℝ) * deriv (costaGTTangentialRobinData K P) ((1/16:ℝ)*x)) ∧
      CostaGTBoundaryVectorFirstOrderControls (costaGTQuarterControls (costaGTQuarterControls K)) Q B H ∧
      (ContDiffOn ℝ (k+1) Q.source costaGTOuterHalfSquare ∧
        ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (k+1) Q.source costaGTOuterHalfSquare) costaGTOuterHalfSquare) ∧
      (ContDiffOn ℝ (k+1) Q.boundaryDerivative costaGTBoundaryInterval ∧
        ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (k+1) Q.boundaryDerivative costaGTBoundaryInterval) costaGTBoundaryInterval) ∧
      (let A := fun z => (Q.a11 z,Q.a12 z,Q.a22 z); ContDiffOn ℝ (k+1) A costaGTOuterHalfSquare ∧
        ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (k+1) A costaGTOuterHalfSquare) costaGTOuterHalfSquare) ∧
      (ContDiffOn ℝ (k+2) Q.solution costaGTOuterHalfSquare ∧
        ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (k+2) Q.solution costaGTOuterHalfSquare)
          costaGTOuterHalfSquare) ∧
      (∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ Q.beta1 x ∧ ContDiffAt ℝ ∞ Q.beta2 x) ∧
      (let g := fun z => Q.source (d z); ContDiffOn ℝ (k+1) g costaGTQuarterHalfSquare ∧
        ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (k+1) g costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) ∧
      (let A := fun z => (Q.a11 (d z),Q.a12 (d z),Q.a22 (d z)); ContDiffOn ℝ (k+1) A costaGTQuarterHalfSquare ∧
        ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (k+1) A costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) ∧
      (let g := fun z => Q.solution (d z); ContDiffOn ℝ (k+2) g costaGTQuarterHalfSquare ∧
        ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (k+2) g costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) ∧
      (let g := fun z => Q.solution (d z); ContDiffOn ℝ 3 g costaGTQuarterHalfSquare ∧
        ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 3 g costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) := by
  intro d v f F
  obtain ⟨Q,ha11,ha12,ha22,hb1Q,hb2Q,hcQ,hβ1,hβ2,hsol,hsource,hboundary,hboundaryD,hcontrols,
    ⟨hsQ,CsQ,hsQH⟩,⟨hdQ,CdQ,hdQH⟩,⟨hAQ,CAQ,hAQH⟩,hsolJet,hβQ,hsNext,hANext,hvNext⟩ :=
    costaGTTwiceQuarter_assemble_tangential_with_nextJets k K P hb1 hb2 hc B H hP hβ CH CA CS CD
      hf hH hA hAH hs hsH hdata hdataH
  have hcompact : IsCompact costaGTOuterHalfSquare := isCompact_Icc.prod isCompact_Icc
  have hconv : Convex ℝ costaGTOuterHalfSquare := (convex_Icc _ _).prod (convex_Icc _ _)
  have hIcompact : IsCompact costaGTBoundaryInterval := isCompact_Icc
  have hIconv : Convex ℝ costaGTBoundaryInterval := convex_Icc _ _
  have hIuniq : UniqueDiffOn ℝ costaGTBoundaryInterval := uniqueDiffOn_Icc (by norm_num)
  obtain ⟨hs1,Cs1,hsH1⟩ := costaContDiffOn_lowerHolder_of_higher costaGTOuterHalfSquare
    costaGTOuterHalfSquare_uniqueDiffOn hcompact hconv 1 k K.alpha CsQ K.alpha_lt_one.le Q.source
    (by simpa [add_comm] using hsQ) (by rw [show 1+k=k+1 by omega]; exact hsQH)
  obtain ⟨hA1,CA1,hAH1⟩ := costaContDiffOn_lowerHolder_of_higher costaGTOuterHalfSquare
    costaGTOuterHalfSquare_uniqueDiffOn hcompact hconv 1 k K.alpha CAQ K.alpha_lt_one.le _
    (by simpa [add_comm] using hAQ) (by rw [show 1+k=k+1 by omega]; exact hAQH)
  obtain ⟨hd1,Cd1,hdH1⟩ := costaContDiffOn_lowerHolder_of_higher costaGTBoundaryInterval
    hIuniq hIcompact hIconv 1 k K.alpha CdQ K.alpha_lt_one.le Q.boundaryDerivative
    (by simpa [add_comm] using hdQ) (by rw [show 1+k=k+1 by omega]; exact hdQH)
  have hC3 : ∀ z ∈ interior costaGTQuarterHalfSquare, ContDiffAt ℝ 3 Q.solution (d z) := by
    intro z hz
    rw [hsol]
    exact hinterior z hz
  have hgain := costaGTQuarter_C3Holder_of_iteratedC1Jets_and_Schauder O
    (costaGTQuarterControls (costaGTQuarterControls K)) Q B H hcontrols hb1Q hb2Q hcQ
    Cs1 CA1 Cd1 hs1 (by simpa [costaGTQuarterControls] using hsH1)
    hA1 (by simpa [costaGTQuarterControls] using hAH1) hβQ hd1
    (by simpa [costaGTQuarterControls] using hdH1) hC3
  refine ⟨Q,ha11,ha12,ha22,hb1Q,hb2Q,hcQ,hβ1,hβ2,hsol,hsource,hboundary,hboundaryD,hcontrols,
    ⟨hsQ,CsQ,hsQH⟩,⟨hdQ,CdQ,hdQH⟩,⟨hAQ,CAQ,hAQH⟩,hsolJet,hβQ,hsNext,hANext,hvNext,?_⟩
  simpa [d,costaGTQuarterControls] using hgain

end SteklovLean.Costa
