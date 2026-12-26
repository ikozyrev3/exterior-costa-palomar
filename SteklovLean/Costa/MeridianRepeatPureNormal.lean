module

public import SteklovLean.Costa.MeridianC3HolderEnds
public import SteklovLean.Costa.MeridianSecondRobinOuterHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 30000
set_option maxSynthPendingDepth 8

/-- The remaining purely normal component is recovered from the actual
zero-lower-order equation and C¹,α coefficient/source jets. -/
theorem costaGTQuarter_pureNormal_holder_of_C1Jets
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (B H : ℝ≥0) (hP : CostaGTBoundaryVectorFirstOrderControls K P B H)
    (hb1 : P.b1 = 0) (hb2 : P.b2 = 0) (hc : P.c = 0)
    (Cs CA CT : ℝ≥0) (T : CostaGTPlane → (CostaGTPlane [×2]→L[ℝ] ℝ))
    (hT : HolderOnWith CT K.alpha T costaGTQuarterHalfSquare)
    (hTder : ∀ z ∈ costaGTQuarterHalfSquare,
      HasDerivAt (fun t : ℝ => P.solutionHessian (costaGTSpatialDilation (1/4) z+(t,0))) (T z) 0)
    (hs : ContDiffOn ℝ 1 P.source costaGTOuterHalfSquare)
    (hsH : HolderOnWith Cs K.alpha (fderivWithin ℝ P.source costaGTOuterHalfSquare) costaGTOuterHalfSquare)
    (hA : ContDiffOn ℝ 1 (fun z => (P.a11 z,P.a12 z,P.a22 z)) costaGTOuterHalfSquare)
    (hAH : HolderOnWith CA K.alpha (fderivWithin ℝ (fun z => (P.a11 z,P.a12 z,P.a22 z))
      costaGTOuterHalfSquare) costaGTOuterHalfSquare)
    (hC3 : ∀ z ∈ interior costaGTQuarterHalfSquare,
      ContDiffAt ℝ 3 P.solution (costaGTSpatialDilation (1/4) z)) :
    ∃ CN : ℝ≥0, ∃ N : CostaGTPlane → ℝ,
      HolderOnWith CN K.alpha N costaGTQuarterHalfSquare ∧
      ∀ z ∈ interior costaGTQuarterHalfSquare,
        fderiv ℝ P.solutionHessian (costaGTSpatialDilation (1/4) z) (0,1) ![(0,1),(0,1)] = N z := by
  let A := fun z => (P.a11 z,P.a12 z,P.a22 z)
  let π1 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let π2 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let π3 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  obtain ⟨ha1,C1,ha1H⟩ := costaGTOuter_linearReading_C1Holder K.alpha CA A π1 hA hAH
  obtain ⟨ha2,C2,ha2H⟩ := costaGTOuter_linearReading_C1Holder K.alpha CA A π2 hA hAH
  obtain ⟨ha3,C3,ha3H⟩ := costaGTOuter_linearReading_C1Holder K.alpha CA A π3 hA hAH
  have ha1' : ContDiffOn ℝ 1 P.a11 costaGTOuterHalfSquare := by simpa [A,π1,Function.comp_def] using ha1
  have ha2' : ContDiffOn ℝ 1 P.a12 costaGTOuterHalfSquare := by simpa [A,π2,Function.comp_def] using ha2
  have ha3' : ContDiffOn ℝ 1 P.a22 costaGTOuterHalfSquare := by simpa [A,π3,Function.comp_def] using ha3
  have h1' : HolderOnWith C1 K.alpha (fderivWithin ℝ P.a11 costaGTOuterHalfSquare) costaGTOuterHalfSquare := by
    simpa [A,π1,Function.comp_def] using ha1H
  have h2' : HolderOnWith C2 K.alpha (fderivWithin ℝ P.a12 costaGTOuterHalfSquare) costaGTOuterHalfSquare := by
    simpa [A,π2,Function.comp_def] using ha2H
  have h3' : HolderOnWith C3 K.alpha (fderivWithin ℝ P.a22 costaGTOuterHalfSquare) costaGTOuterHalfSquare := by
    simpa [A,π3,Function.comp_def] using ha3H
  let Ds := fderivWithin ℝ P.source costaGTOuterHalfSquare
  let D11 := fderivWithin ℝ P.a11 costaGTOuterHalfSquare
  let D12 := fderivWithin ℝ P.a12 costaGTOuterHalfSquare
  let D22 := fderivWithin ℝ P.a22 costaGTOuterHalfSquare
  let d := costaGTSpatialDilation (1/4)
  let J : CostaGTPlane → CostaGTPureNormalInputs := fun z =>
    ((P.a11 (d z),P.a12 (d z),P.a22 (d z)),
     (Ds (d z) (0,1),D11 (d z) (0,1),D12 (d z) (0,1),D22 (d z) (0,1)),
     P.solutionHessian (d z),T z)
  have hsub : costaGTInnerHalfSquare ⊆ costaGTOuterHalfSquare := fun z hz =>
    (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1
  obtain ⟨CJ,hJ⟩ := costaGTPureNormal_jointHolder K.alpha K.alpha_pos K P rfl O B H hP T CT hT
    Ds D11 D12 D22 Cs C1 C2 C3 (hsH.mono hsub) (h1'.mono hsub) (h2'.mono hsub) (h3'.mono hsub)
  have hsub' : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare := costaGTQuarterHalfSquare_subset_inner.trans hsub
  have hmap (z : CostaGTPlane) (hz : z ∈ costaGTQuarterHalfSquare) : d z ∈ costaGTOuterHalfSquare :=
    hsub' (costaGTQuarterDilation_outer_to_quarter (hsub' hz))
  have ha (z : CostaGTPlane) (hz : z ∈ costaGTQuarterHalfSquare) : (J z).1.2.2 ≠ 0 := by
    have hh := (P.elliptic (d z) (hmap z hz) (0,1)).1
    have hl := K.ellipticityLower_pos
    norm_num at hh
    change P.a22 (d z) ≠ 0
    linarith
  obtain ⟨CN,hN⟩ := costaGTPureNormalFromJets_holder K.alpha CJ K.alpha_pos J hJ ha
  refine ⟨CN,costaGTPureNormalFromJets ∘ J,hN,?_⟩
  intro z hz
  have hz' : z ∈ costaGTOuterHalfSquareInterior := interior_mono hsub' hz
  have hy0 := costaGTQuarterDilation_outerInterior_to_innerInterior hz'
  have hy : d z ∈ costaGTOuterHalfSquareInterior :=
    (costaGTInnerHalfSquareInterior_tangential_overlap 0 (by norm_num) hy0).1
  have hns : costaGTOuterHalfSquare ∈ 𝓝 (d z) :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset
  have hfield (f : CostaGTPlane → ℝ) (hf : ContDiffOn ℝ 1 f costaGTOuterHalfSquare) :
      DifferentiableAt ℝ f (d z) ∧ fderivWithin ℝ f costaGTOuterHalfSquare (d z) = fderiv ℝ f (d z) := by
    exact ⟨((hf (d z) (interior_subset hy)).contDiffAt hns).differentiableAt (by norm_num),
      fderivWithin_of_mem_nhds hns⟩
  have hsd := hfield P.source hs
  have h11d := hfield P.a11 ha1'
  have h12d := hfield P.a12 ha2'
  have h22d := hfield P.a22 ha3'
  have hD : ∀ f ∈ [P.source,P.a11,P.a12,P.a22], DifferentiableAt ℝ f (d z) := by
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hsd.1
    · exact h11d.1
    · exact h12d.1
    · exact h22d.1
  have hpure := costaGTFlatObliqueProblem_pureNormal_thirdDerivative K P hb1 hb2 hc (d z) hy
    (hC3 z hz) (T z) (hTder z (interior_subset hz)) hD
  simpa only [Function.comp_apply,J,costaGTPureNormalFromJets,Ds,D11,D12,D22,
    hsd.2,h11d.2,h12d.2,h22d.2] using hpure


/-- Tangential and pure-normal Hölder traces reconstruct the entire
third derivative of the true flat problem on the closed quarter chart. -/
theorem costaGTQuarter_hessian_fullDerivative_of_traces
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (CT CN : ℝ≥0) (T : CostaGTPlane → CostaGTPlane [×2]→L[ℝ] ℝ)
    (N22 : CostaGTPlane → ℝ)
    (hTH : HolderOnWith CT K.alpha T costaGTQuarterHalfSquare)
    (hTder : ∀ z ∈ costaGTQuarterHalfSquare,
      HasDerivAt (fun t : ℝ => P.solutionHessian (costaGTSpatialDilation (1/4) z+(t,0))) (T z) 0)
    (hN22 : HolderOnWith CN K.alpha N22 costaGTQuarterHalfSquare)
    (hNp : ∀ z ∈ interior costaGTQuarterHalfSquare,
      fderiv ℝ P.solutionHessian (costaGTSpatialDilation (1/4) z) (0,1) ![(0,1),(0,1)] = N22 z)
    (hC3 : ∀ z ∈ interior costaGTQuarterHalfSquare,
      ContDiffAt ℝ 3 P.solution (costaGTSpatialDilation (1/4) z)) :
    ∃ C : ℝ≥0, ∃ DH : CostaGTPlane → CostaGTPlane →L[ℝ] (CostaGTPlane [×2]→L[ℝ] ℝ),
      HolderOnWith C K.alpha DH costaGTQuarterHalfSquare ∧
      ∀ z ∈ interior costaGTQuarterHalfSquare,
        DifferentiableAt ℝ P.solutionHessian (costaGTSpatialDilation (1/4) z) ∧
        fderiv ℝ P.solutionHessian (costaGTSpatialDilation (1/4) z) = DH z := by
  let d := costaGTSpatialDilation (1/4)
  let E11 := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ ![(1,0),(0,1)]
  let E12 := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ ![(0,1),(0,1)]
  have hE11 : LipschitzOnWith ‖E11‖₊ E11 Set.univ := E11.lipschitzWith.lipschitzOnWith
  have hE12 : LipschitzOnWith ‖E12‖₊ E12 Set.univ := E12.lipschitzWith.lipschitzOnWith
  have h11 : HolderOnWith (‖E11‖₊*CT) K.alpha (fun z => T z ![(1,0),(0,1)]) costaGTQuarterHalfSquare := by
    simpa [E11,Function.comp_def] using hE11.holderOnWith.comp hTH (by intro x hx; trivial)
  have h12 : HolderOnWith (‖E12‖₊*CT) K.alpha (fun z => T z ![(0,1),(0,1)]) costaGTQuarterHalfSquare := by
    simpa [E12,Function.comp_def] using hE12.holderOnWith.comp hTH (by intro x hx; trivial)
  let parts : CostaGTPlane → ℝ × ℝ × ℝ × ℝ := fun z =>
    (T z ![(1,0),(0,1)],T z ![(0,1),(0,1)],T z ![(0,1),(0,1)],N22 z)
  have hparts := costaHolderOnWith_prod _ K.alpha _ _ _ _ h11
    (costaHolderOnWith_prod _ K.alpha _ _ _ _ h12
      (costaHolderOnWith_prod _ K.alpha _ _ _ _ h12 hN22))
  let N := costaGTHessianFromComponents ∘ parts
  obtain ⟨Cnormal,hN⟩ := costaGTQuarter_localSmooth_holder K.alpha _ K.alpha_pos parts hparts
    costaGTHessianFromComponents (by intro z hz; exact (costaGTHessianFromComponents_contDiff.of_le (by norm_num)).contDiffAt)
  let DH := fun z => costaGTThirdFromColumns (T z,N z)
  have hpair := costaHolderOnWith_prod _ K.alpha CT Cnormal T N hTH hN
  obtain ⟨C,hDH⟩ := costaGTQuarter_localSmooth_holder K.alpha _ K.alpha_pos (fun z => (T z,N z)) hpair
    costaGTThirdFromColumns (by intro z hz; exact (costaGTThirdFromColumns_contDiff.of_le (by norm_num)).contDiffAt)
  refine ⟨C,DH,hDH,?_⟩
  intro z hz
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
    costaGTQuarterHalfSquare_subset_inner.trans (fun z hz =>
      (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1)
  have hz' : z ∈ costaGTOuterHalfSquareInterior := interior_mono hsub hz
  have hy0 : d z ∈ interior costaGTInnerHalfSquare := costaGTQuarterDilation_outerInterior_to_innerInterior hz'
  have hy : d z ∈ costaGTOuterHalfSquareInterior :=
    (costaGTInnerHalfSquareInterior_tangential_overlap 0 (by norm_num) hy0).1
  have hC3z : ContDiffAt ℝ 3 P.solution (d z) := hC3 z hz
  have heqH : P.solutionHessian =ᶠ[𝓝 (d z)] iteratedFDeriv ℝ 2 P.solution := by
    filter_upwards [isOpen_interior.mem_nhds hy] with y hy'
    exact P.solution_hessian_eq_iteratedFDeriv y hy'
  have hdiff : DifferentiableAt ℝ P.solutionHessian (d z) := by
    have hh := (hC3z.iteratedFDeriv_right (i := 2) (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact hh.congr_of_eventuallyEq heqH
  have hTeq : T z = fderiv ℝ P.solutionHessian (d z) (1,0) :=
    costaGT_tangentialTrace_eq_fderiv P.solutionHessian (d z) hdiff (T z) (hTder z (interior_subset hz))
  have hsym := costaGTFlatObliqueProblem_hessian_fderiv_symmetric K P (d z) hy hdiff (0,1) (0,1) (1,0)
  have hcompat := costaGTFlatObliqueProblem_hessian_normal_compatibility K P (d z) hy hC3z
    (T z) (hTder z (interior_subset hz))
  have hc11 : fderiv ℝ P.solutionHessian (d z) (0,1) ![(1,0),(1,0)] = T z ![(1,0),(0,1)] :=
    hcompat (1,0)
  have hc12 : fderiv ℝ P.solutionHessian (d z) (0,1) ![(1,0),(0,1)] = T z ![(0,1),(0,1)] :=
    hcompat (0,1)
  have hn22 : fderiv ℝ P.solutionHessian (d z) (0,1) ![(0,1),(0,1)] = N22 z := hNp z hz
  have hNeq : N z = fderiv ℝ P.solutionHessian (d z) (0,1) := by
    rw [← costaGTHessianFromComponents_reconstruct (fderiv ℝ P.solutionHessian (d z) (0,1))]
    simp only [N,Function.comp_apply,parts,hsym,hc11,hc12,hn22]
  refine ⟨hdiff,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = v.1 • ((1,0):CostaGTPlane) + v.2 • ((0,1):CostaGTPlane) := by
    ext <;> simp
  change fderiv ℝ P.solutionHessian (d z) v = v.1 • T z + v.2 • N z
  conv_lhs => rw [hv]
  simp only [map_add,map_smul,← hTeq,← hNeq]


/-- Hölder tangential and pure-normal Hessian traces produce a genuine
C³,α scaled solution on the closed quarter chart. -/
theorem costaGTQuarter_solution_C3Holder_of_traces
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (CT CN : ℝ≥0) (T : CostaGTPlane → CostaGTPlane [×2]→L[ℝ] ℝ)
    (N22 : CostaGTPlane → ℝ)
    (hTH : HolderOnWith CT K.alpha T costaGTQuarterHalfSquare)
    (hTder : ∀ z ∈ costaGTQuarterHalfSquare,
      HasDerivAt (fun t : ℝ => P.solutionHessian (costaGTSpatialDilation (1/4) z+(t,0))) (T z) 0)
    (hN22 : HolderOnWith CN K.alpha N22 costaGTQuarterHalfSquare)
    (hNp : ∀ z ∈ interior costaGTQuarterHalfSquare,
      fderiv ℝ P.solutionHessian (costaGTSpatialDilation (1/4) z) (0,1) ![(0,1),(0,1)] = N22 z)
    (hC3 : ∀ z ∈ interior costaGTQuarterHalfSquare,
      ContDiffAt ℝ 3 P.solution (costaGTSpatialDilation (1/4) z)) :
    let f := fun q => P.solution (costaGTSpatialDilation (1/4) q)
    ContDiffOn ℝ 3 f costaGTQuarterHalfSquare ∧
    ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 3 f costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  obtain ⟨CD,DH,hDH,hinter⟩ := costaGTQuarter_hessian_fullDerivative_of_traces K P CT CN T N22 hTH hTder hN22 hNp hC3
  have hwithin := costaGTQuarter_withinDerivative_of_extension P.solutionHessian P.solution_hessian_continuous
    DH (hDH.continuousOn K.alpha_pos) hinter
  have hregular := costaGTFlatObliqueProblem_scaled_contDiffOn_three K P DH (hDH.continuousOn K.alpha_pos) hwithin
  have hholder := costaGTScaledSolution_iteratedFDerivWithin_three_holder K P CD DH hDH hwithin
  exact ⟨hregular,hholder⟩

end SteklovLean.Costa
