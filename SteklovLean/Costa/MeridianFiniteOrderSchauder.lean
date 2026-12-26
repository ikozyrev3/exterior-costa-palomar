module

public import SteklovLean.Costa.MeridianAssembledEllipticGain
public import SteklovLean.Costa.MeridianFiveScaledTangentialGain
public import SteklovLean.Costa.MeridianRepeatInteriorSmooth
public import SteklovLean.Costa.MeridianTangentialFiniteChain

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 50000
set_option maxSynthPendingDepth 8

/-- One derivative of gain at any finite order. The only Schauder estimate used
is first order, applied at the last differentiated problem on its outer chart. -/
theorem costaGTQuarter_finiteOrderSchauder (n : ℕ)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K) (B H : ℝ≥0)
    (h : CostaGTTangentialJetData K P B H (n+1))
    (hsmooth : ∀ z ∈ interior costaGTQuarterHalfSquare,
      ContDiffAt ℝ ∞ P.solution (costaGTSpatialDilation (1/4) z)) :
    let d := costaGTSpatialDilation (1/4)
    let f := P.solution ∘ d^[2*n+3]
    ContDiffOn ℝ (↑(n+4 : ℕ)) f costaGTQuarterHalfSquare ∧ ∃ C : ℝ≥0,
      HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (n+4) f costaGTQuarterHalfSquare)
        costaGTQuarterHalfSquare := by
  intro d
  induction n generalizing K P with
  | zero =>
    obtain ⟨hb1,hb2,hc,hctrl,hβ,⟨hf,CH,hH⟩,⟨hA,CA,hAH⟩,⟨hs,CS,hsH⟩,⟨hd,CD,hdH⟩⟩ := h
    let v := fun z => fderivWithin ℝ (fun q => P.solution (d q)) costaGTQuarterHalfSquare z (1,0)
    have hread (z : CostaGTPlane) (hz : z ∈ costaGTQuarterHalfSquare) :
        v z = (1/4:ℝ) * P.solutionGradient (d z) (1,0) := by
      have hh := costaGTQuarter_compWithinDerivative P.solution P.solutionGradient
        (costaGTFlatObliqueProblem_solution_hasFDerivWithinAt K P) z hz
      have he := hh.fderivWithin (costaGTQuarter_uniqueDiffOn z hz)
      change (fderivWithin ℝ (fun q => P.solution (d q)) costaGTQuarterHalfSquare z) (1,0) = _
      rw [he]
      simp [d,smul_apply,smul_eq_mul]
    have hgain := costaGTQuarter_tripleScaled_solution_C4Holder_of_assembledSchauder
      O K P hb1 hb2 hc B H hctrl hβ CH CA CS CD
      (by convert hf using 1 <;> norm_num) hH (by convert hA using 1 <;> norm_num) hAH
      (by convert hs using 1 <;> norm_num) hsH (by convert hd using 1 <;> norm_num) hdH
      (by
        intro _ _ z hz
        have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
          costaGTQuarterHalfSquare_subset_inner.trans
            (fun q hq => (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hq).1)
        have hx : d z ∈ costaGTOuterHalfSquareInterior :=
          interior_mono hsub (costaGTQuarterDilation_outerInterior_to_quarterInterior (interior_mono hsub hz))
        exact (costaGTQuarter_rescaledTangential_smoothAt K P v hread (d z) hx
          (hsmooth (d (d z)) (costaGTQuarterDilation_outerInterior_to_quarterInterior hx))).of_le (by simp))
    change ContDiffOn ℝ (↑(0+4 : ℕ)) _ _ ∧ _
    rw [show (↑(0+4 : ℕ) : WithTop ℕ∞) = 4 by norm_num]
    exact hgain
  | succ n ih =>
    obtain ⟨Q,hstep,hQ,_⟩ := costaGTTangentialChain_of_finiteJets 1 (n+1) K P B H h
    obtain ⟨_,_,_,_,_,hsolQ,_,_,_⟩ := hstep
    let v := fun z => fderivWithin ℝ (fun q => P.solution (d q)) costaGTQuarterHalfSquare z (1,0)
    have hread (z : CostaGTPlane) (hz : z ∈ costaGTQuarterHalfSquare) :
        v z = (1/4:ℝ) * P.solutionGradient (d z) (1,0) := by
      have hh := costaGTQuarter_compWithinDerivative P.solution P.solutionGradient
        (costaGTFlatObliqueProblem_solution_hasFDerivWithinAt K P) z hz
      have he := hh.fderivWithin (costaGTQuarter_uniqueDiffOn z hz)
      change (fderivWithin ℝ (fun q => P.solution (d q)) costaGTQuarterHalfSquare z) (1,0) = _
      rw [he]
      simp [d,smul_apply,smul_eq_mul]
    have hsmoothQ := costaGTQuarter_rescaledTangential_smoothInterior K
      (costaGTQuarterControls (costaGTQuarterControls K)) P Q v hread hsolQ hsmooth
    obtain ⟨hreg,CR,hRH⟩ := ih _ Q hQ hsmoothQ
    obtain ⟨hb1,hb2,hc,_,_,⟨hf,_,_⟩,⟨hA,CA,hAH⟩,⟨hs,CS,hsH⟩,_⟩ := h
    have hgain := costaGTQuarter_iterated_solution_gainOrderHolder_from_canonicalTangential
      (2*n+3) (n+2) K P hb1 hb2 hc CA CS
      (by convert hf using 1 <;> norm_num [add_assoc]) (by convert hA using 1 <;> norm_num [add_assoc])
      hAH (by convert hs using 1 <;> norm_num [add_assoc]) hsH _ Q rfl hsolQ CR
      (by simpa only [Function.comp_def,d,Nat.cast_add,Nat.cast_ofNat,add_assoc,show (2:WithTop ℕ∞)+2 = 4 by norm_num] using hreg) hRH
    rw [show 2*n.succ+3 = (2*n+3)+1+1 by omega]
    simp only [Function.comp_def,Function.iterate_succ_apply'] at hgain ⊢
    simpa only [Nat.cast_add,Nat.cast_one,Nat.succ_eq_add_one,
      Nat.cast_ofNat,add_assoc,show (1:WithTop ℕ∞)+4 = 2+3 by norm_num] using hgain

end SteklovLean.Costa
