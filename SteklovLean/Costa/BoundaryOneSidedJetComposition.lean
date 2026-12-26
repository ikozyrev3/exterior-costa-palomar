module

public import SteklovLean.Costa.BoundaryDifferenceOverlap
public import SteklovLean.Costa.FlowHeightCutoffHolder
public import SteklovLean.Costa.MeridianChartMatrixAlgebra

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter
open scoped NNReal ContDiff Topology RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxSynthPendingDepth 8


/-- Smooth composition with continuous one-sided derivatives on the outer
square only needs Hölder derivative control on the smaller closed square. -/
theorem costaGT_smoothComposition_innerHolderJet
    {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (α A B : ℝ≥0) (hα : 0 < α) (f : CostaGTPlane → Y)
    (Df : CostaGTPlane → CostaGTPlane →L[ℝ] Y)
    (hfcont : ContinuousOn f costaGTOuterHalfSquare)
    (hDfcont : ContinuousOn Df costaGTOuterHalfSquare)
    (hf : HolderOnWith A α f costaGTInnerHalfSquare)
    (hDf : HolderOnWith B α Df costaGTInnerHalfSquare)
    (hder : ∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt f (Df z) z)
    (Φ : Y → Z) (hΦ : ContDiff ℝ ∞ Φ) :
    ∃ C : ℝ≥0, ∃ G : CostaGTPlane → CostaGTPlane →L[ℝ] Z,
      ContinuousOn (Φ ∘ f) costaGTOuterHalfSquare ∧
      ContinuousOn G costaGTOuterHalfSquare ∧
      HolderOnWith C α G costaGTInnerHalfSquare ∧
      (∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt (Φ ∘ f) (G z) z) ∧
      ∀ z ∈ costaGTOuterHalfSquare, G z = (fderiv ℝ Φ (f z)).comp (Df z) := by
  let J : CostaGTPlane → Y × (CostaGTPlane →L[ℝ] Y) := fun z => (f z,Df z)
  have hJ : HolderOnWith (max A B) α J costaGTInnerHalfSquare :=
    costaHolderOnWith_prod _ α A B f Df hf hDf
  have hcompact : IsCompact costaGTInnerHalfSquare := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,hM⟩ := hcompact.exists_bound_of_continuousOn (hJ.continuousOn hα)
  let R : ℝ := max M 0
  have hmaps : MapsTo J costaGTInnerHalfSquare (closedBall 0 R) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    exact (hM z hz).trans (le_max_left _ _)
  let Ψ : Y × (CostaGTPlane →L[ℝ] Y) → (CostaGTPlane →L[ℝ] Z) :=
    fun p => (fderiv ℝ Φ p.1).comp p.2
  have hΨ : ContDiff ℝ 1 Ψ := by
    have hΦ' : ContDiff ℝ 1 (fderiv ℝ Φ) := hΦ.fderiv_right (m := 1) (by simp)
    exact (hΦ'.comp contDiff_fst).clm_comp contDiff_snd
  obtain ⟨L,hL⟩ := hΨ.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall 0 R) (isCompact_closedBall 0 R)
  let G := Ψ ∘ J
  have hG : HolderOnWith (L * max A B) α G costaGTInnerHalfSquare := by
    simpa [G] using hL.holderOnWith.comp hJ hmaps
  have hGcont : ContinuousOn G costaGTOuterHalfSquare :=
    hΨ.continuous.comp_continuousOn (hfcont.prodMk hDfcont)
  refine ⟨L * max A B,G,hΦ.continuous.comp_continuousOn hfcont,hGcont,hG,?_,?_⟩
  · intro z hz
    exact (hΦ.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt.comp z (hder z hz)
  · intro z hz
    rfl


/-- A map smooth only near the actual compact image still preserves an
inner Hölder first jet; no global smooth extension is assumed. -/
theorem costaGT_localSmoothComposition_innerHolderJet
    {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (α A B : ℝ≥0) (hα : 0 < α) (f : CostaGTPlane → Y)
    (Df : CostaGTPlane → CostaGTPlane →L[ℝ] Y)
    (hfcont : ContinuousOn f costaGTOuterHalfSquare)
    (hDfcont : ContinuousOn Df costaGTOuterHalfSquare)
    (hf : HolderOnWith A α f costaGTInnerHalfSquare)
    (hDf : HolderOnWith B α Df costaGTInnerHalfSquare)
    (hder : ∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt f (Df z) z)
    (Φ : Y → Z) (hΦ : ∀ z ∈ costaGTOuterHalfSquare, ContDiffAt ℝ ∞ Φ (f z)) :
    ∃ C0 C : ℝ≥0, ∃ G : CostaGTPlane → CostaGTPlane →L[ℝ] Z,
      ContinuousOn (Φ ∘ f) costaGTOuterHalfSquare ∧
      HolderOnWith C0 α (Φ ∘ f) costaGTInnerHalfSquare ∧
      ContinuousOn G costaGTOuterHalfSquare ∧
      HolderOnWith C α G costaGTInnerHalfSquare ∧
      (∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt (Φ ∘ f) (G z) z) ∧
      ∀ z ∈ costaGTOuterHalfSquare, G z = (fderiv ℝ Φ (f z)).comp (Df z) := by
  let J : CostaGTPlane → Y × (CostaGTPlane →L[ℝ] Y) := fun z => (f z,Df z)
  have hJcont : ContinuousOn J costaGTOuterHalfSquare := hfcont.prodMk hDfcont
  have hJ : HolderOnWith (max A B) α J costaGTInnerHalfSquare :=
    costaHolderOnWith_prod _ α A B f Df hf hDf
  have hsub : costaGTInnerHalfSquare ⊆ costaGTOuterHalfSquare := by
    intro z hz
    exact (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1
  have hcompact : IsCompact costaGTInnerHalfSquare := isCompact_Icc.prod isCompact_Icc
  have himage : IsCompact (J '' costaGTInnerHalfSquare) := hcompact.image_of_continuousOn (hJcont.mono hsub)
  have hfimage : IsCompact (f '' costaGTInnerHalfSquare) := hcompact.image_of_continuousOn (hfcont.mono hsub)
  have hlocΦ : LocallyLipschitzOn (f '' costaGTInnerHalfSquare) Φ := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := hp
    obtain ⟨L,T,hT,hLip⟩ := ((hΦ z (hsub hz)).of_le (by norm_num)).exists_lipschitzOnWith
    exact ⟨L,T,mem_nhdsWithin_of_mem_nhds hT,hLip⟩
  obtain ⟨L0,hL0⟩ := hlocΦ.exists_lipschitzOnWith_of_compact hfimage
  have hΦholder : HolderOnWith (L0*A) α (Φ ∘ f) costaGTInnerHalfSquare := by
    simpa using hL0.holderOnWith.comp hf (by intro z hz; exact ⟨z,hz,rfl⟩)
  let Ψ : Y × (CostaGTPlane →L[ℝ] Y) → (CostaGTPlane →L[ℝ] Z) :=
    fun p => (fderiv ℝ Φ p.1).comp p.2
  have hΨ (z : CostaGTPlane) (hz : z ∈ costaGTOuterHalfSquare) : ContDiffAt ℝ 1 Ψ (J z) := by
    have hΦ' : ContDiffAt ℝ 1 (fderiv ℝ Φ) (f z) := (hΦ z hz).fderiv_right (m := 1) (by simp)
    exact (hΦ'.comp (J z) contDiffAt_fst).clm_comp contDiffAt_snd
  have hloc : LocallyLipschitzOn (J '' costaGTInnerHalfSquare) Ψ := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := hp
    obtain ⟨L,T,hT,hLip⟩ := (hΨ z (hsub hz)).exists_lipschitzOnWith
    exact ⟨L,T,mem_nhdsWithin_of_mem_nhds hT,hLip⟩
  obtain ⟨L,hL⟩ := hloc.exists_lipschitzOnWith_of_compact himage
  let G := Ψ ∘ J
  have hG : HolderOnWith (L * max A B) α G costaGTInnerHalfSquare := by
    simpa [G] using hL.holderOnWith.comp hJ (by intro z hz; exact ⟨z,hz,rfl⟩)
  have hGcont : ContinuousOn G costaGTOuterHalfSquare := by
    intro z hz
    exact (hΨ z hz).continuousAt.comp_continuousWithinAt (hJcont z hz)
  have hΦcont : ContinuousOn (Φ ∘ f) costaGTOuterHalfSquare := by
    intro z hz
    exact (hΦ z hz).continuousAt.comp_continuousWithinAt (hfcont z hz)
  refine ⟨L0*A,L * max A B,G,hΦcont,hΦholder,hGcont,hG,?_,?_⟩
  · intro z hz
    exact ((hΦ z (interior_subset hz)).differentiableAt (by norm_num)).hasFDerivAt.comp z (hder z hz)
  · intro z hz
    rfl


/-- Pairing two one-sided inner Hölder jets preserves all their data. -/
theorem costaGT_oneSidedInnerHolderJet_pair
    {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (α A B C D : ℝ≥0) (f : CostaGTPlane → Y) (g : CostaGTPlane → Z)
    (Df : CostaGTPlane → CostaGTPlane →L[ℝ] Y)
    (Dg : CostaGTPlane → CostaGTPlane →L[ℝ] Z)
    (hfcont : ContinuousOn f costaGTOuterHalfSquare) (hgcont : ContinuousOn g costaGTOuterHalfSquare)
    (hDfcont : ContinuousOn Df costaGTOuterHalfSquare) (hDgcont : ContinuousOn Dg costaGTOuterHalfSquare)
    (hf : HolderOnWith A α f costaGTInnerHalfSquare) (hg : HolderOnWith B α g costaGTInnerHalfSquare)
    (hDf : HolderOnWith C α Df costaGTInnerHalfSquare) (hDg : HolderOnWith D α Dg costaGTInnerHalfSquare)
    (hfder : ∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt f (Df z) z)
    (hgder : ∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt g (Dg z) z) :
    ∃ E : ℝ≥0, ∃ Dfg : CostaGTPlane → CostaGTPlane →L[ℝ] (Y × Z),
      ContinuousOn (fun z => (f z,g z)) costaGTOuterHalfSquare ∧
      ContinuousOn Dfg costaGTOuterHalfSquare ∧
      HolderOnWith (max A B) α (fun z => (f z,g z)) costaGTInnerHalfSquare ∧
      HolderOnWith E α Dfg costaGTInnerHalfSquare ∧
      ∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt (fun z => (f z,g z)) (Dfg z) z := by
  let P : ((CostaGTPlane →L[ℝ] Y) × (CostaGTPlane →L[ℝ] Z)) →L[ℝ]
      (CostaGTPlane →L[ℝ] (Y × Z)) := (ContinuousLinearMap.prodL ℝ).toContinuousLinearMap
  let Dfg := fun z => (Df z).prod (Dg z)
  have hP : LipschitzOnWith ‖P‖₊ P Set.univ := P.lipschitz.lipschitzOnWith
  have hDfg : HolderOnWith (‖P‖₊ * max C D) α Dfg costaGTInnerHalfSquare := by
    have hp := costaHolderOnWith_prod costaGTInnerHalfSquare α C D Df Dg hDf hDg
    simpa [Dfg,P,Function.comp_def] using hP.holderOnWith.comp hp (by intro x hx; trivial)
  have hDfgcont : ContinuousOn Dfg costaGTOuterHalfSquare := by
    simpa [Dfg,P,Function.comp_def] using P.continuous.comp_continuousOn (hDfcont.prodMk hDgcont)
  refine ⟨‖P‖₊ * max C D,Dfg,hfcont.prodMk hgcont,hDfgcont,
    costaHolderOnWith_prod _ α A B f g hf hg,hDfg,?_⟩
  intro z hz
  exact (hfder z hz).prodMk (hgder z hz)


/-- Linear readings preserve jets whose derivative is Hölder only on the
inner square and continuous on the outer square. -/
theorem costaGT_oneSidedInnerHolderJet_linearReading
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (α C : ℝ≥0) (q : CostaGTPlane → Y)
    (Dq : CostaGTPlane → CostaGTPlane →L[ℝ] Y)
    (hq : ContinuousOn q costaGTOuterHalfSquare)
    (hDqcont : ContinuousOn Dq costaGTOuterHalfSquare)
    (hDq : HolderOnWith C α Dq costaGTInnerHalfSquare)
    (hder : ∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt q (Dq z) z)
    (π : Y →L[ℝ] ℝ) (g : CostaGTPlane → ℝ)
    (heq : Set.EqOn g (fun z => π (q z)) costaGTOuterHalfSquare) :
    ∃ C' : ℝ≥0, ∃ Dg : CostaGTPlane → CostaGTPlane →L[ℝ] ℝ,
      ContinuousOn g costaGTOuterHalfSquare ∧ ContinuousOn Dg costaGTOuterHalfSquare ∧
      HolderOnWith C' α Dg costaGTInnerHalfSquare ∧
      ∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt g (Dg z) z := by
  let L : (CostaGTPlane →L[ℝ] Y) →L[ℝ] (CostaGTPlane →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ CostaGTPlane Y ℝ) π
  let Dg := L ∘ Dq
  have hL : LipschitzOnWith ‖L‖₊ L Set.univ := L.lipschitz.lipschitzOnWith
  have hDH : HolderOnWith (‖L‖₊*C) α Dg costaGTInnerHalfSquare := by
    simpa [Dg] using hL.holderOnWith.comp hDq (by intro x hx; trivial)
  refine ⟨‖L‖₊*C,Dg,(π.continuous.comp_continuousOn hq).congr heq,
    L.continuous.comp_continuousOn hDqcont,hDH,?_⟩
  intro z hz
  have hh : HasFDerivAt (fun x => π (q x)) (Dg z) z := by
    simpa [Dg,L,Function.comp_def] using π.hasFDerivAt.comp z (hder z hz)
  apply hh.congr_of_eventuallyEq
  filter_upwards [isOpen_interior.mem_nhds hz] with x hx
  exact heq (interior_subset hx)


/-- The same exact matrix jet requires Hölder control only on the inner square. -/
theorem costaActualGTChart_principalMatrix_innerHolderJet_of_inputJets
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (α : ℝ≥0) (hα : 0 < α) (K : CostaGTFlatObliqueControls)
    (s : ℝ) (hs : 0 < s) (u : CostaPhysicalHoleWeightedSource H s hs α)
    (t₀ : ℝ) (W : CostaActualGTChartAssembly H s hs α u t₀ K)
    (R : CostaGTPlane → ℂ →L[ℝ] CostaGTPlane)
    (G : CostaGTPlane → ℂ →L[ℝ] ℝ)
    (A B : ℝ≥0)
    (DJ : CostaGTPlane → CostaGTPlane →L[ℝ]
      ((ℂ →L[ℝ] CostaGTPlane) × (ℂ × ℝ →L[ℝ] Space) × (ℂ →L[ℝ] ℝ)))
    (hR : ∀ z (hz : z ∈ costaGTOuterHalfSquare),
      R z = (s*W.rho) • (costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
        W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz).symm.toContinuousLinearMap)
    (hG : ∀ z (hz : z ∈ costaGTOuterHalfSquare),
      G z = costaGTPhysicalGradientFromJet s
        (costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
          W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz)
        (W.problem.solutionGradient z))
    (hJcont : ContinuousOn (fun z => (R z,
      fderiv ℝ (costaArticleSectionKernel D)
        (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z,s*W.problem.solution z), G z))
      costaGTOuterHalfSquare)
    (hDJcont : ContinuousOn DJ costaGTOuterHalfSquare)
    (hJ : HolderOnWith A α (fun z => (R z,
      fderiv ℝ (costaArticleSectionKernel D)
        (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z,s*W.problem.solution z), G z))
      costaGTInnerHalfSquare)
    (hDJ : HolderOnWith B α DJ costaGTInnerHalfSquare)
    (hder : ∀ z ∈ costaGTOuterHalfSquareInterior,
      HasFDerivAt (fun z => (R z,
        fderiv ℝ (costaArticleSectionKernel D)
          (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z,s*W.problem.solution z), G z))
        (DJ z) z) :
    ∃ C : ℝ≥0, ∃ Q : CostaGTPlane → ℝ × ℝ × ℝ,
    ∃ DQ : CostaGTPlane → CostaGTPlane →L[ℝ] (ℝ × ℝ × ℝ),
      ContinuousOn Q costaGTOuterHalfSquare ∧ ContinuousOn DQ costaGTOuterHalfSquare ∧
      HolderOnWith C α DQ costaGTInnerHalfSquare ∧
      (∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt Q (DQ z) z) ∧
      ∀ z (hz : z ∈ costaGTOuterHalfSquare),
        let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
        let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
          W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz
        let P := costaGTChartSymbolFrame E (fderiv ℝ (costaArticleSectionKernel D)
          (ψ z,s*W.problem.solution z)) (costaGTPhysicalGradientFromJet s E (W.problem.solutionGradient z))
        Q z = (s^2*W.rho^2*inner ℝ P.1 P.1,
          s^2*W.rho^2*inner ℝ P.1 P.2,s^2*W.rho^2*inner ℝ P.2 P.2) := by
  let J := fun z : CostaGTPlane => (R z,
    fderiv ℝ (costaArticleSectionKernel D)
      (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z,s*W.problem.solution z), G z)
  let Φ := fun p : (ℂ →L[ℝ] CostaGTPlane) × (ℂ × ℝ →L[ℝ] Space) × (ℂ →L[ℝ] ℝ) =>
    costaNormalizedGTMatrix p.1 p.2.1 p.2.2
  obtain ⟨C,DQ,hQ,hDQcont,hDQ,hderQ,hform⟩ :=
    costaGT_smoothComposition_innerHolderJet α A B hα J DJ hJcont hDJcont hJ hDJ hder Φ
      costaNormalizedGTMatrix_contDiff
  refine ⟨C,Φ ∘ J,DQ,hQ,hDQcont,hDQ,hderQ,?_⟩
  intro z hz ψ E P
  change costaNormalizedGTMatrix (R z)
    (fderiv ℝ (costaArticleSectionKernel D) (ψ z,s*W.problem.solution z)) (G z) = _
  rw [hR z hz,hG z hz]
  exact costaNormalizedGTMatrix_eq_chart_gram s W.rho E _ _


/-- Scalar coefficient jets with Hölder control on the smaller square. -/
theorem costaActualGTChart_principalCoefficient_innerHolderJets_of_inputJets
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (α : ℝ≥0) (hα : 0 < α) (K : CostaGTFlatObliqueControls)
    (s : ℝ) (hs : 0 < s) (u : CostaPhysicalHoleWeightedSource H s hs α)
    (t₀ : ℝ) (W : CostaActualGTChartAssembly H s hs α u t₀ K)
    (R : CostaGTPlane → ℂ →L[ℝ] CostaGTPlane)
    (G : CostaGTPlane → ℂ →L[ℝ] ℝ)
    (A B : ℝ≥0)
    (DJ : CostaGTPlane → CostaGTPlane →L[ℝ]
      ((ℂ →L[ℝ] CostaGTPlane) × (ℂ × ℝ →L[ℝ] Space) × (ℂ →L[ℝ] ℝ)))
    (hR : ∀ z (hz : z ∈ costaGTOuterHalfSquare),
      R z = (s*W.rho) • (costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
        W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz).symm.toContinuousLinearMap)
    (hG : ∀ z (hz : z ∈ costaGTOuterHalfSquare),
      G z = costaGTPhysicalGradientFromJet s
        (costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
          W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz)
        (W.problem.solutionGradient z))
    (hJcont : ContinuousOn (fun z => (R z,
      fderiv ℝ (costaArticleSectionKernel D)
        (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z,s*W.problem.solution z), G z))
      costaGTOuterHalfSquare)
    (hDJcont : ContinuousOn DJ costaGTOuterHalfSquare)
    (hJ : HolderOnWith A α (fun z => (R z,
      fderiv ℝ (costaArticleSectionKernel D)
        (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z,s*W.problem.solution z), G z))
      costaGTInnerHalfSquare)
    (hDJ : HolderOnWith B α DJ costaGTInnerHalfSquare)
    (hder : ∀ z ∈ costaGTOuterHalfSquareInterior,
      HasFDerivAt (fun z => (R z,
        fderiv ℝ (costaArticleSectionKernel D)
          (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z,s*W.problem.solution z), G z))
        (DJ z) z)
    (Kq : CostaGTFlatObliqueControls) (Q : CostaGTFlatObliqueProblem Kq)
    (hQ : ∀ z (hz : z ∈ costaGTOuterHalfSquare),
      let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
      let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
        W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz
      let P := costaGTChartSymbolFrame E (fderiv ℝ (costaArticleSectionKernel D)
        (ψ z,s*W.problem.solution z)) (costaGTPhysicalGradientFromJet s E (W.problem.solutionGradient z))
      Q.a11 z = s^2*W.rho^2*inner ℝ P.1 P.1 ∧
      Q.a12 z = s^2*W.rho^2*inner ℝ P.1 P.2 ∧
      Q.a22 z = s^2*W.rho^2*inner ℝ P.2 P.2) :
    ∀ f ∈ [Q.a11,Q.a12,Q.a22], ∃ C : ℝ≥0,
      ∃ Df : CostaGTPlane → CostaGTPlane →L[ℝ] ℝ,
        ContinuousOn f costaGTOuterHalfSquare ∧ ContinuousOn Df costaGTOuterHalfSquare ∧
        HolderOnWith C α Df costaGTInnerHalfSquare ∧
        ∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt f (Df z) z := by
  obtain ⟨C,q,Dq,hq,hDqcont,hDq,hderq,hqspec⟩ :=
    costaActualGTChart_principalMatrix_innerHolderJet_of_inputJets H D α hα K s hs u t₀ W
      R G A B DJ hR hG hJcont hDJcont hJ hDJ hder
  have heq (z : CostaGTPlane) (hz : z ∈ costaGTOuterHalfSquare) :
      (Q.a11 z,Q.a12 z,Q.a22 z) = q z := by
    rw [hqspec z hz]
    have hh := hQ z hz
    dsimp only at hh
    exact Prod.ext hh.1 (Prod.ext hh.2.1 hh.2.2)
  let π1 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let π2 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let π3 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · apply costaGT_oneSidedInnerHolderJet_linearReading α C q Dq hq hDqcont hDq hderq π1
    intro z hz
    exact congrArg Prod.fst (heq z hz)
  · apply costaGT_oneSidedInnerHolderJet_linearReading α C q Dq hq hDqcont hDq hderq π2
    intro z hz
    exact congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) (heq z hz)
  · apply costaGT_oneSidedInnerHolderJet_linearReading α C q Dq hq hDqcont hDq hderq π3
    intro z hz
    exact congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) (heq z hz)


end SteklovLean.Costa
