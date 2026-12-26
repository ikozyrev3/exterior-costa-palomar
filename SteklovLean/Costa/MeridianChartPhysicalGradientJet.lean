module

public import SteklovLean.Costa.BoundaryGradientWithin
public import SteklovLean.Costa.BoundaryOneSidedJetComposition
public import SteklovLean.Costa.ExternalObliqueSchauderFirstOrder
public import SteklovLean.Costa.MeridianChartNormalizedInverseJet
public import SteklovLean.Costa.MeridianChartSourceGradientOuter

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter
open scoped NNReal ContDiff Topology RealInnerProductSpace
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxSynthPendingDepth 8

/-- The physical source gradient on an actual Costa chart has a one-sided
first jet whenever its already constructed chart Hessian has an inner
Hölder bound. No ambient extension of the source is required. -/
theorem costaActualGTChart_physicalGradient_oneSidedHolderJet
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1)
    (K : CostaGTFlatObliqueControls) (s : ℝ) (hs : 0 < s)
    (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K) (CH : ℝ≥0)
    (hH : HolderOnWith CH α W.problem.solutionHessian costaGTInnerHalfSquare) :
    ∃ C : ℝ≥0, ∃ G : CostaGTPlane → ℂ →L[ℝ] ℝ,
    ∃ DG : CostaGTPlane → CostaGTPlane →L[ℝ] (ℂ →L[ℝ] ℝ),
      (∀ z (hz : z ∈ costaGTOuterHalfSquare),
        G z = costaGTPhysicalGradientFromJet s
          (costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
            W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz)
          (W.problem.solutionGradient z)) ∧
      ContinuousOn G costaGTOuterHalfSquare ∧ ContinuousOn DG costaGTOuterHalfSquare ∧
      HolderOnWith C α DG costaGTInnerHalfSquare ∧
      ∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt G (DG z) z := by
  obtain ⟨AR,BR,R,DR,hR,hRH,hDRH,hDR⟩ :=
    costaActualGTChart_normalizedInverse_oneSidedHolderJet H α hα1 K s hs u t₀ W
  let Hess := W.problem.solutionHessian
  let J := W.problem.solutionGradient
  let DJ := fun z => costaGTHessianCurry (Hess z)
  have hsub : costaGTInnerHalfSquare ⊆ costaGTOuterHalfSquare := by
    intro z hz
    exact (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1
  have hJH := costaActualGTChart_source_gradient_holder_outer H α hα1 K s hs u t₀ W
  have hJcont : ContinuousOn J costaGTOuterHalfSquare := W.problem.solution_gradient_continuous
  have hDJcont : ContinuousOn DJ costaGTOuterHalfSquare := by
    simpa only [DJ,Hess,costaGTHessianCurryMap_apply,Function.comp_def] using
      costaGTHessianCurryMap.continuous.comp_continuousOn W.problem.solution_hessian_continuous
  let L := costaGTHessianCurryMap
  have hL : LipschitzOnWith ‖L‖₊ L Set.univ := L.lipschitz.lipschitzOnWith
  have hDJH : HolderOnWith (‖L‖₊*CH) α DJ costaGTInnerHalfSquare := by
    simpa [DJ,Hess,L,costaGTHessianCurryMap_apply,Function.comp_def] using
      hL.holderOnWith.comp hH (by intro x hx; trivial)
  have hJder : ∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt J (DJ z) z := by
    intro z hz
    have hh := costaGTFlatObliqueProblem_gradient_hasFDerivWithinAt K W.problem z (interior_subset hz)
    exact hh.hasFDerivAt (mem_of_superset (isOpen_interior.mem_nhds hz) interior_subset)
  let F : CostaGTPlane → (CostaGTPlane →L[ℝ] ℝ) × (ℂ →L[ℝ] CostaGTPlane) := fun z => (J z,R z)
  let DF := fun z => (DJ z).prod (DR z)
  have hFcont : ContinuousOn F costaGTOuterHalfSquare := hJcont.prodMk (hRH.continuousOn hα)
  let P : ((CostaGTPlane →L[ℝ] (CostaGTPlane →L[ℝ] ℝ)) ×
      (CostaGTPlane →L[ℝ] (ℂ →L[ℝ] CostaGTPlane))) →L[ℝ]
      (CostaGTPlane →L[ℝ] ((CostaGTPlane →L[ℝ] ℝ) × (ℂ →L[ℝ] CostaGTPlane))) :=
    (ContinuousLinearMap.prodL ℝ).toContinuousLinearMap
  have hP : LipschitzOnWith ‖P‖₊ P Set.univ := P.lipschitz.lipschitzOnWith
  have hDFcont : ContinuousOn DF costaGTOuterHalfSquare := by
    simpa [DF,P,Function.comp_def] using
      P.continuous.comp_continuousOn (hDJcont.prodMk (hDRH.continuousOn hα))
  have hF : HolderOnWith (max _ AR) α F costaGTInnerHalfSquare :=
    costaHolderOnWith_prod _ α _ AR J R (hJH.mono hsub) (hRH.mono hsub)
  have hDF : HolderOnWith (‖P‖₊ * max (‖L‖₊*CH) BR) α DF costaGTInnerHalfSquare := by
    have hh := costaHolderOnWith_prod costaGTInnerHalfSquare α (‖L‖₊*CH) BR DJ DR hDJH (hDRH.mono hsub)
    simpa [DF,P,Function.comp_def] using hP.holderOnWith.comp hh (by intro x hx; trivial)
  have hFder : ∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt F (DF z) z := by
    intro z hz
    exact (hJder z hz).prodMk (hDR z (interior_subset hz))
  let Φ : ((CostaGTPlane →L[ℝ] ℝ) × (ℂ →L[ℝ] CostaGTPlane)) → (ℂ →L[ℝ] ℝ) :=
    fun p => W.rho⁻¹ • p.1.comp p.2
  have hΦ : ContDiff ℝ ∞ Φ := by
    exact (contDiff_fst.clm_comp contDiff_snd).const_smul _
  obtain ⟨C,DG,hGcont,hDGcont,hDGH,hGder,hform⟩ :=
    costaGT_smoothComposition_innerHolderJet α _ _ hα F DF hFcont hDFcont hF hDF hFder Φ hΦ
  refine ⟨C,Φ ∘ F,DG,?_,hGcont,hDGcont,hDGH,hGder⟩
  intro z hz
  ext x
  have hh := hR z hz
  change W.rho⁻¹ * W.problem.solutionGradient z (R z x) =
    s * W.problem.solutionGradient z
      ((costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
        W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz).symm x)
  rw [hh]
  simp only [ContinuousLinearMap.smul_apply,map_smul,smul_eq_mul]
  field_simp [W.rho_pos.ne']
  rfl

/-- The corrected Schauder estimate supplies the Hessian input for the physical gradient jet. -/
theorem costaActualGTChart_physicalGradient_oneSidedHolderJet_of_schauder
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1)
    (K : CostaGTFlatObliqueControls) (s : ℝ) (hs : 0 < s)
    (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (Kq : CostaGTFlatObliqueControls) (Q : CostaGTFlatObliqueProblem Kq)
    (hαq : Kq.alpha = α) (hess : Q.solutionHessian = W.problem.solutionHessian)
    (Bβ Hβ : ℝ≥0) (hP : CostaGTBoundaryVectorFirstOrderControls Kq Q Bβ Hβ) :
    ∃ C : ℝ≥0, ∃ G : CostaGTPlane → ℂ →L[ℝ] ℝ,
    ∃ DG : CostaGTPlane → CostaGTPlane →L[ℝ] (ℂ →L[ℝ] ℝ),
      (∀ z (hz : z ∈ costaGTOuterHalfSquare),
        G z = costaGTPhysicalGradientFromJet s
          (costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
            W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz)
          (W.problem.solutionGradient z)) ∧
      ContinuousOn G costaGTOuterHalfSquare ∧ ContinuousOn DG costaGTOuterHalfSquare ∧
      HolderOnWith C α DG costaGTInnerHalfSquare ∧
      ∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt G (DG z) z := by
  obtain ⟨C,hC,hest⟩ := O.apply Kq Bβ Hβ
  let N := Q.solutionSup + Q.sourceSup + Q.sourceHolder + Q.boundarySup +
    Q.boundaryDerivativeSup + Q.boundaryDerivativeHolder
  have hH : HolderOnWith (C*N) α W.problem.solutionHessian costaGTInnerHalfSquare := by
    simpa only [N,hαq,hess] using (hest Q hP).2
  exact costaActualGTChart_physicalGradient_oneSidedHolderJet H α hα hα1 K s hs u t₀ W (C*N) hH

end SteklovLean.Costa
