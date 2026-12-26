module

public import SteklovLean.Costa.MeridianHigherJetSchauderAssembly

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 50000
set_option maxSynthPendingDepth 8

/-- The Schauder gain and the data for the next chart hold for one and the same assembled problem. -/
theorem costaGTTwiceQuarter_assembledTangential_C3Holder_with_nextJets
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
        ContDiffAt ℝ ∞ (fun q => v (d q)) (d z)) :
    let d := costaGTSpatialDilation (1/4)
    let v := fun z => fderivWithin ℝ (fun q => P.solution (d q)) costaGTQuarterHalfSquare z (1,0)
    ∃ Q : CostaGTFlatObliqueProblem (costaGTQuarterControls (costaGTQuarterControls K)),
      Q.solution = (fun z => v (d z)) ∧
      (let g := fun z => Q.source (d z); ContDiffOn ℝ 1 g costaGTQuarterHalfSquare ∧
        ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 1 g costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) ∧
      (let A := fun z => (Q.a11 (d z),Q.a12 (d z),Q.a22 (d z)); ContDiffOn ℝ 1 A costaGTQuarterHalfSquare ∧
        ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 1 A costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) ∧
      (let g := fun z => Q.solution (d z); ContDiffOn ℝ 3 g costaGTQuarterHalfSquare ∧
        ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 3 g costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) := by
  intro d v
  have hinterior3 : let d := costaGTSpatialDilation (1/4)
      let v := fun z => fderivWithin ℝ (fun q => P.solution (d q)) costaGTQuarterHalfSquare z (1,0)
      ∀ z ∈ interior costaGTQuarterHalfSquare, ContDiffAt ℝ 3 (fun q => v (d q)) (d z) := by
    intro d v z hz
    exact (hinterior z hz).of_le (by simp)
  obtain ⟨Q,_,_,_,_,_,_,_,_,hsol,_,_,_,_,_,_,_,_,_,hsNext,hANext,_,hgain⟩ :=
    costaGTTwiceQuarter_assemble_higherJets_with_Schauder 0 O K P hb1 hb2 hc B H hP hβ CH CA CS CD
      hf hH hA hAH hs hsH hdata hdataH hinterior3
  exact ⟨Q,hsol,hsNext,hANext,hgain⟩

theorem costaGTTwiceQuarter_assembledTangential_C3Holder_of_finiteJets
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
        ContDiffAt ℝ ∞ (fun q => v (d q)) (d z)) :
    let d := costaGTSpatialDilation (1/4)
    let v := fun z => fderivWithin ℝ (fun q => P.solution (d q)) costaGTQuarterHalfSquare z (1,0)
    let f := fun z => v (d (d z))
    ContDiffOn ℝ 3 f costaGTQuarterHalfSquare ∧
    ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 3 f costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  intro d v f
  obtain ⟨Q,hsol,_,_,hgain⟩ :=
    costaGTTwiceQuarter_assembledTangential_C3Holder_with_nextJets O K P hb1 hb2 hc B H hP hβ
      CH CA CS CD hf hH hA hAH hs hsH hdata hdataH hinterior
  simpa [hsol,f,v,d] using hgain

/-- The assembled Schauder gain from the bundled jets used by the surface construction. -/
theorem costaGTTwiceQuarter_assembledTangential_C3Holder_of_bundledJets
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (hb1 : P.b1 = 0) (hb2 : P.b2 = 0) (hc : P.c = 0)
    (B H : ℝ≥0) (hP : CostaGTBoundaryVectorFirstOrderControls K P B H)
    (hβ : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ P.beta1 x ∧ ContDiffAt ℝ ∞ P.beta2 x)
    (hd : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ P.boundaryDerivative x)
    (CH : ℝ≥0)
    (hf : ContDiffOn ℝ 3 (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hH : HolderOnWith CH K.alpha (iteratedFDerivWithin ℝ 3
      (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hA : let A := fun q => (P.a11 (costaGTSpatialDilation (1/4) q),
      P.a12 (costaGTSpatialDilation (1/4) q),P.a22 (costaGTSpatialDilation (1/4) q));
      ContDiffOn ℝ 2 A costaGTQuarterHalfSquare ∧ ∃ C : ℝ≥0,
        HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 2 A costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hs : let f := fun q => P.source (costaGTSpatialDilation (1/4) q);
      ContDiffOn ℝ 2 f costaGTQuarterHalfSquare ∧ ∃ C : ℝ≥0,
        HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 2 f costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hinterior : let d := costaGTSpatialDilation (1/4)
      let v := fun z => fderivWithin ℝ (fun q => P.solution (d q)) costaGTQuarterHalfSquare z (1,0)
      ∀ z ∈ interior costaGTQuarterHalfSquare,
        ContDiffAt ℝ ∞ (fun q => v (d q)) (d z)) :
    let d := costaGTSpatialDilation (1/4)
    let v := fun z => fderivWithin ℝ (fun q => P.solution (d q)) costaGTQuarterHalfSquare z (1,0)
    let f := fun z => v (d (d z))
    ContDiffOn ℝ 3 f costaGTQuarterHalfSquare ∧
    ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 3 f costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  obtain ⟨hA,CA,hAH⟩ := hA
  obtain ⟨hs,CS,hsH⟩ := hs
  obtain ⟨hdata,CD,hdataH⟩ := costaGTBoundary_smooth_CnHolder 2 K.alpha K.alpha_lt_one.le P.boundaryDerivative hd
  exact costaGTTwiceQuarter_assembledTangential_C3Holder_of_finiteJets O K P hb1 hb2 hc B H hP hβ
    CH CA CS CD hf hH hA hAH hs hsH hdata hdataH hinterior

end SteklovLean.Costa
