module

public import SteklovLean.Costa.MeridianBoundaryEllipticHolderAllOrders
public import SteklovLean.Costa.MeridianBoundaryHolderDilationAllOrders
public import SteklovLean.Costa.MeridianFourthHeightEquation

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 30000
set_option maxSynthPendingDepth 8

/-- The actual zero-lower-order problem gains one Hölder order after three
quarter scalings, using the exact scaled equation and genuine input jets. -/
theorem costaGTQuarter_tripleScaled_solution_gainOrderHolder
    (k : ℕ)
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (hb1 : P.b1 = 0) (hb2 : P.b2 = 0) (hc : P.c = 0)
    (CA Cs Cg : ℝ≥0)
    (hf3 : ContDiffOn ℝ (k+2) (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hA : ContDiffOn ℝ (k+1) (fun q => (P.a11 (costaGTSpatialDilation (1/4) q),
      P.a12 (costaGTSpatialDilation (1/4) q),P.a22 (costaGTSpatialDilation (1/4) q))) costaGTQuarterHalfSquare)
    (hAH : HolderOnWith CA K.alpha (iteratedFDerivWithin ℝ (k+1)
      (fun q => (P.a11 (costaGTSpatialDilation (1/4) q),P.a12 (costaGTSpatialDilation (1/4) q),
        P.a22 (costaGTSpatialDilation (1/4) q))) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hs : ContDiffOn ℝ (k+1) (fun q => P.source (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hsH : HolderOnWith Cs K.alpha (iteratedFDerivWithin ℝ (k+1)
      (fun q => P.source (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hg : let d := costaGTSpatialDilation (1/4)
      let f := fun z => P.solution (d (d (d z)))
      ContDiffOn ℝ (k+2) (fun z => fderivWithin ℝ f costaGTQuarterHalfSquare z (1,0)) costaGTQuarterHalfSquare)
    (hgH : let d := costaGTSpatialDilation (1/4)
      let f := fun z => P.solution (d (d (d z)))
      HolderOnWith Cg K.alpha (iteratedFDerivWithin ℝ (k+2)
        (fun z => fderivWithin ℝ f costaGTQuarterHalfSquare z (1,0)) costaGTQuarterHalfSquare)
        costaGTQuarterHalfSquare) :
    let d := costaGTSpatialDilation (1/4)
    let f := fun z => P.solution (d (d (d z)))
    ContDiffOn ℝ (k+3) f costaGTQuarterHalfSquare ∧
    ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (k+3) f costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  intro d f
  let S := costaGTQuarterHalfSquare
  let A0 := fun q => (P.a11 (d q),P.a12 (d q),P.a22 (d q))
  let s0 := fun q => P.source (d q)
  obtain ⟨hA1,CA1,hA1H⟩ := costaGTQuarter_dilation_CnHolder (k+1) K.alpha CA A0 hA hAH
  obtain ⟨hA2,CA2,hA2H⟩ := costaGTQuarter_dilation_CnHolder (k+1) K.alpha CA1 (A0 ∘ d) hA1 hA1H
  obtain ⟨hs1,Cs1,hs1H⟩ := costaGTQuarter_dilation_CnHolder (k+1) K.alpha Cs s0 hs hsH
  obtain ⟨hs2,Cs2,hs2H⟩ := costaGTQuarter_dilation_CnHolder (k+1) K.alpha Cs1 (s0 ∘ d) hs1 hs1H
  let A := fun q => (P.a11 (d (d (d q))),P.a12 (d (d (d q))),P.a22 (d (d (d q))))
  let sr := fun q => P.source (d (d (d q)))
  have hA' : ContDiffOn ℝ (k+1) A S := by simpa [A,A0,d,S,Function.comp_def] using hA2
  have hAH' : HolderOnWith CA2 K.alpha (iteratedFDerivWithin ℝ (k+1) A S) S := by
    simpa [A,A0,d,S,Function.comp_def] using hA2H
  have hsr : ContDiffOn ℝ (k+1) sr S := by simpa [sr,s0,d,S,Function.comp_def] using hs2
  have hsrH : HolderOnWith Cs2 K.alpha (iteratedFDerivWithin ℝ (k+1) sr S) S := by
    simpa [sr,s0,d,S,Function.comp_def] using hs2H
  let π1 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let π2 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let π3 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  obtain ⟨C1,h1⟩ := costaGTQuarter_linearReading_jetHolder (k+1) K.alpha CA2 A π1 hA' hAH'
  obtain ⟨C2,h2⟩ := costaGTQuarter_linearReading_jetHolder (k+1) K.alpha CA2 A π2 hA' hAH'
  obtain ⟨C3,h3⟩ := costaGTQuarter_linearReading_jetHolder (k+1) K.alpha CA2 A π3 hA' hAH'
  let a := fun q => P.a11 (d (d (d q)))
  let b := fun q => P.a12 (d (d (d q)))
  let c := fun q => P.a22 (d (d (d q)))
  have ha : ContDiffOn ℝ (k+1) a S := hA'.fst
  have hb : ContDiffOn ℝ (k+1) b S := hA'.snd.fst
  have hc' : ContDiffOn ℝ (k+1) c S := hA'.snd.snd
  have haH : HolderOnWith C1 K.alpha (iteratedFDerivWithin ℝ (k+1) a S) S := by simpa [a,A,π1,Function.comp_def] using h1
  have hbH : HolderOnWith C2 K.alpha (iteratedFDerivWithin ℝ (k+1) b S) S := by simpa [b,A,π2,Function.comp_def] using h2
  have hcH : HolderOnWith C3 K.alpha (iteratedFDerivWithin ℝ (k+1) c S) S := by simpa [c,A,π3,Function.comp_def] using h3
  let Ls : ℝ →L[ℝ] ℝ := (1/4096:ℝ) • ContinuousLinearMap.id ℝ ℝ
  let s := fun q => (1/4096:ℝ) * sr q
  obtain ⟨C4,h4⟩ := costaGTQuarter_linearReading_jetHolder (k+1) K.alpha Cs2 sr Ls hsr hsrH
  have hs' : ContDiffOn ℝ (k+1) s S := Ls.contDiff.comp_contDiffOn hsr
  have hsH' : HolderOnWith C4 K.alpha (iteratedFDerivWithin ℝ (k+1) s S) S := by
    simpa [Ls,s,Function.comp_def,smul_eq_mul] using h4
  have hsub : S ⊆ costaGTOuterHalfSquare := costaGTQuarterHalfSquare_subset_inner.trans
    (fun z hz => (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1)
  have hmap : MapsTo d S S := fun z hz => costaGTQuarterDilation_outer_to_quarter (hsub hz)
  have hf3' : ContDiffOn ℝ (k+2) f S := by
    have hh := hf3.comp ((contDiff_id.const_smul (1/4:ℝ)).contDiffOn) hmap
    have hh' := hh.comp ((contDiff_id.const_smul (1/4:ℝ)).contDiffOn) hmap
    simpa [f,Function.comp_def,d,costaGTSpatialDilation] using hh'
  have hnz (z : CostaGTPlane) (hz : z ∈ S) : c z ≠ 0 := by
    have hy : d (d (d z)) ∈ costaGTOuterHalfSquare := hsub (hmap (hmap (hmap hz)))
    have hh := (P.elliptic (d (d (d z))) hy (0,1)).1
    have hl := K.ellipticityLower_pos
    norm_num at hh
    dsimp [c]
    linarith
  apply costaGTQuarter_gainOrderHolder_of_tangential_and_elliptic k K.alpha Cg C1 C2 C3 C4
    K.alpha_pos K.alpha_lt_one.le f a b c s hf3' hg hgH ha hb hc' hs' haH hbH hcH hsH' hnz
  intro z hz
  exact costaGTQuarter_tripleScaled_heightEquation K P hb1 hb2 hc z hz

end SteklovLean.Costa
