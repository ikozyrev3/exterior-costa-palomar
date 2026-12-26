module

public import SteklovLean.Costa.MeridianRepeatPureNormal
public import SteklovLean.Costa.MeridianTangentialFiniteJetAssembly

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 30000
set_option maxSynthPendingDepth 8

/-- The corrected first-order oblique Schauder estimate, explicit repeat
controls, and the original elliptic equation yield the full C³,α jet of a
zero-lower-order flat problem on its closed quarter chart. -/
theorem costaGTQuarter_C3Holder_of_repeatSchauder
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (B H : ℝ≥0) (hP : CostaGTBoundaryVectorFirstOrderControls K P B H)
    (hb1 : P.b1 = 0) (hb2 : P.b2 = 0) (hc : P.c = 0)
    (Cs CA : ℝ≥0)
    (hs : ContDiffOn ℝ 1 P.source costaGTOuterHalfSquare)
    (hsH : HolderOnWith Cs K.alpha (fderivWithin ℝ P.source costaGTOuterHalfSquare) costaGTOuterHalfSquare)
    (hA : ContDiffOn ℝ 1 (fun z => (P.a11 z,P.a12 z,P.a22 z)) costaGTOuterHalfSquare)
    (hAH : HolderOnWith CA K.alpha (fderivWithin ℝ (fun z => (P.a11 z,P.a12 z,P.a22 z))
      costaGTOuterHalfSquare) costaGTOuterHalfSquare)
    (hrepeat : CostaGTRepeatTangentialControls K P)
    (hC3 : ∀ z ∈ interior costaGTQuarterHalfSquare,
      ContDiffAt ℝ 3 P.solution (costaGTSpatialDilation (1/4) z)) :
    (∃ CT : ℝ≥0, ∃ T : CostaGTPlane → CostaGTPlane [×2]→L[ℝ] ℝ,
      HolderOnWith CT K.alpha T costaGTQuarterHalfSquare ∧
      ∀ z ∈ costaGTQuarterHalfSquare,
        HasDerivAt (fun t : ℝ => P.solutionHessian (costaGTSpatialDilation (1/4) z+(t,0))) (T z) 0) ∧
    (let f := fun q => P.solution (costaGTSpatialDilation (1/4) q)
     ContDiffOn ℝ 3 f costaGTQuarterHalfSquare ∧
     ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 3 f costaGTQuarterHalfSquare)
       costaGTQuarterHalfSquare) := by
  have hreg (z : CostaGTPlane) (hz : z ∈ interior costaGTQuarterHalfSquare) :
      DifferentiableAt ℝ P.solutionHessian (costaGTSpatialDilation (1/4) z) := by
    have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
      costaGTQuarterHalfSquare_subset_inner.trans (fun q hq =>
        (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hq).1)
    have hz' : z ∈ costaGTOuterHalfSquareInterior := interior_mono hsub hz
    have hy0 := costaGTQuarterDilation_outerInterior_to_innerInterior hz'
    have hy : costaGTSpatialDilation (1/4) z ∈ costaGTOuterHalfSquareInterior :=
      (costaGTInnerHalfSquareInterior_tangential_overlap 0 (by norm_num) hy0).1
    have heq : P.solutionHessian =ᶠ[𝓝 (costaGTSpatialDilation (1/4) z)]
        iteratedFDeriv ℝ 2 P.solution := by
      filter_upwards [isOpen_interior.mem_nhds hy] with y hy'
      exact P.solution_hessian_eq_iteratedFDeriv y hy'
    have hh := ((hC3 z hz).iteratedFDeriv_right (i := 2) (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact hh.congr_of_eventuallyEq heq
  obtain ⟨CT,T,hTH,hTder⟩ := costaGTRepeatTangentialControls_hessianTrace O K P B H hP hrepeat hreg
  obtain ⟨CN,N22,hN22,hNp⟩ := costaGTQuarter_pureNormal_holder_of_C1Jets O K P B H hP hb1 hb2 hc Cs CA CT T
    hTH hTder hs hsH hA hAH hC3
  have hresult := costaGTQuarter_solution_C3Holder_of_traces K P CT CN T N22 hTH hTder hN22 hNp hC3
  exact ⟨⟨CT,T,hTH,hTder⟩,hresult⟩


/-- C¹,α coefficient and boundary jets discharge the repeat controls and
produce the closed C³,α jet via the corrected Schauder estimate. -/
theorem costaGTQuarter_C3Holder_of_C1Jets_from_fderiv_core
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (B H : ℝ≥0) (hP : CostaGTBoundaryVectorFirstOrderControls K P B H)
    (hb1 : P.b1 = 0) (hb2 : P.b2 = 0) (hc : P.c = 0)
    (Cs CA CD : ℝ≥0)
    (hs : ContDiffOn ℝ 1 P.source costaGTOuterHalfSquare)
    (hsH : HolderOnWith Cs K.alpha (fderivWithin ℝ P.source costaGTOuterHalfSquare) costaGTOuterHalfSquare)
    (hA : ContDiffOn ℝ 1 (fun z => (P.a11 z,P.a12 z,P.a22 z)) costaGTOuterHalfSquare)
    (hAH : HolderOnWith CA K.alpha (fderivWithin ℝ (fun z => (P.a11 z,P.a12 z,P.a22 z))
      costaGTOuterHalfSquare) costaGTOuterHalfSquare)
    (hβ : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ P.beta1 x ∧ ContDiffAt ℝ ∞ P.beta2 x)
    (hd : ContDiffOn ℝ 1 P.boundaryDerivative costaGTBoundaryInterval)
    (hdH : HolderOnWith CD K.alpha (iteratedFDerivWithin ℝ 1 P.boundaryDerivative costaGTBoundaryInterval)
      costaGTBoundaryInterval)
    (hC3 : ∀ z ∈ interior costaGTQuarterHalfSquare,
      ContDiffAt ℝ 3 P.solution (costaGTSpatialDilation (1/4) z)) :
    let f := fun q => P.solution (costaGTSpatialDilation (1/4) q)
    ContDiffOn ℝ 3 f costaGTQuarterHalfSquare ∧
    ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 3 f costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  obtain ⟨M,L,hM,hL,hdiff,hbounds⟩ := costaGTBoundary_C1Jet_outerBounds K.alpha CD K.alpha_pos
    P.boundaryDerivative hd hdH
  have hβ3 : ∀ b ∈ [P.beta1,P.beta2], ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ 3 b x := by
    intro b hb x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact ((hβ x hx).1).of_le (by simp)
    · exact ((hβ x hx).2).of_le (by simp)
  have hrepeat := costaGTFlatObliqueProblem_repeatTangentialControls_of_jets K P hb1 hb2 hc Cs CA
    hs hsH hA hAH hβ3 M L hM hL ⟨hdiff,hbounds⟩
  exact (costaGTQuarter_C3Holder_of_repeatSchauder O K P B H hP hb1 hb2 hc Cs CA
    hs hsH hA hAH hrepeat hC3).2


/-- On the closed outer square, the first multilinear jet and the within
Fréchet derivative carry equivalent Hölder bounds. -/
theorem costaGTOuter_firstJet_holder_iff
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (α C : ℝ≥0) (f : CostaGTPlane → Y) :
    (HolderOnWith C α (iteratedFDerivWithin ℝ 1 f costaGTOuterHalfSquare) costaGTOuterHalfSquare →
      ∃ A : ℝ≥0, HolderOnWith A α (fderivWithin ℝ f costaGTOuterHalfSquare) costaGTOuterHalfSquare) ∧
    (HolderOnWith C α (fderivWithin ℝ f costaGTOuterHalfSquare) costaGTOuterHalfSquare →
      ∃ A : ℝ≥0, HolderOnWith A α (iteratedFDerivWithin ℝ 1 f costaGTOuterHalfSquare) costaGTOuterHalfSquare) := by
  let S := costaGTOuterHalfSquare
  let E := (continuousMultilinearCurryFin1 ℝ CostaGTPlane Y).toContinuousLinearEquiv
  have heq (x : CostaGTPlane) (hx : x ∈ S) :
      E (iteratedFDerivWithin ℝ 1 f S x) = fderivWithin ℝ f S x := by
    apply ContinuousLinearMap.ext
    intro v
    change (continuousMultilinearCurryFin1 ℝ CostaGTPlane Y (iteratedFDerivWithin ℝ 1 f S x)) v = _
    rw [continuousMultilinearCurryFin1_apply]
    have hh := iteratedFDerivWithin_one_apply (f := f) (s := S)
      (costaGTOuterHalfSquare_uniqueDiffOn x hx) (Fin.snoc 0 v)
    simpa using hh
  constructor
  · intro hH
    let L := E.toContinuousLinearMap
    have hL : LipschitzOnWith ‖L‖₊ L Set.univ := L.lipschitzWith.lipschitzOnWith
    have hh := hL.holderOnWith.comp hH (by intro x hx; trivial)
    refine ⟨‖L‖₊*C,?_⟩
    intro x hx y hy
    rw [← heq x hx,← heq y hy]
    simpa [L,Function.comp_def] using hh x hx y hy
  · intro hH
    let L := E.symm.toContinuousLinearMap
    have hL : LipschitzOnWith ‖L‖₊ L Set.univ := L.lipschitzWith.lipschitzOnWith
    have hh := hL.holderOnWith.comp hH (by intro x hx; trivial)
    refine ⟨‖L‖₊*C,?_⟩
    intro x hx y hy
    have hrev (z : CostaGTPlane) (hz : z ∈ S) :
        iteratedFDerivWithin ℝ 1 f S z = L (fderivWithin ℝ f S z) := by
      rw [← heq z hz]
      simp [L]
    rw [hrev x hx,hrev y hy]
    simpa [L,Function.comp_def] using hh x hx y hy

/-- Schauder gain in the exact iterated-jet format returned by the
finite-order tangential-problem constructor. -/
theorem costaGTQuarter_C3Holder_of_iteratedC1Jets_and_Schauder
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (B H : ℝ≥0) (hP : CostaGTBoundaryVectorFirstOrderControls K P B H)
    (hb1 : P.b1 = 0) (hb2 : P.b2 = 0) (hc : P.c = 0)
    (Cs CA CD : ℝ≥0)
    (hs : ContDiffOn ℝ 1 P.source costaGTOuterHalfSquare)
    (hsH : HolderOnWith Cs K.alpha (iteratedFDerivWithin ℝ 1 P.source costaGTOuterHalfSquare) costaGTOuterHalfSquare)
    (hA : ContDiffOn ℝ 1 (fun z => (P.a11 z,P.a12 z,P.a22 z)) costaGTOuterHalfSquare)
    (hAH : HolderOnWith CA K.alpha (iteratedFDerivWithin ℝ 1 (fun z => (P.a11 z,P.a12 z,P.a22 z))
      costaGTOuterHalfSquare) costaGTOuterHalfSquare)
    (hβ : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ P.beta1 x ∧ ContDiffAt ℝ ∞ P.beta2 x)
    (hd : ContDiffOn ℝ 1 P.boundaryDerivative costaGTBoundaryInterval)
    (hdH : HolderOnWith CD K.alpha (iteratedFDerivWithin ℝ 1 P.boundaryDerivative costaGTBoundaryInterval)
      costaGTBoundaryInterval)
    (hC3 : ∀ z ∈ interior costaGTQuarterHalfSquare,
      ContDiffAt ℝ 3 P.solution (costaGTSpatialDilation (1/4) z)) :
    let f := fun q => P.solution (costaGTSpatialDilation (1/4) q)
    ContDiffOn ℝ 3 f costaGTQuarterHalfSquare ∧
    ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 3 f costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  obtain ⟨Cs',hsH'⟩ := (costaGTOuter_firstJet_holder_iff K.alpha Cs P.source).1 hsH
  obtain ⟨CA',hAH'⟩ := (costaGTOuter_firstJet_holder_iff K.alpha CA (fun z => (P.a11 z,P.a12 z,P.a22 z))).1 hAH
  exact costaGTQuarter_C3Holder_of_C1Jets_from_fderiv_core O K P B H hP hb1 hb2 hc Cs' CA' CD
    hs hsH' hA hAH' hβ hd hdH hC3


end SteklovLean.Costa
