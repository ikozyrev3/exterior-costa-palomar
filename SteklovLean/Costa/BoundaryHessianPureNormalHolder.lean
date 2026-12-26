module

public import SteklovLean.Costa.BoundaryHessianPureNormal

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 20000
set_option maxSynthPendingDepth 8

/-- Finite-dimensional inputs in the differentiated normal equation. -/
abbrev CostaGTPureNormalInputs := (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) ×
  (CostaGTPlane [×2]→L[ℝ] ℝ) × (CostaGTPlane [×2]→L[ℝ] ℝ)

/-- The purely normal derivative expressed in the actual first and second
jets and the tangential Hessian derivative. -/
def costaGTPureNormalFromJets (p : CostaGTPureNormalInputs) : ℝ :=
  (p.2.1.1 - p.2.1.2.1 * p.2.2.1 ![(1,0),(1,0)] -
    p.1.1 * p.2.2.2 ![(1,0),(0,1)] -
    p.2.1.2.2.1 * (p.2.2.1 ![(1,0),(0,1)] + p.2.2.1 ![(0,1),(1,0)]) -
    p.1.2.1 * (2 * p.2.2.2 ![(0,1),(0,1)]) -
    p.2.1.2.2.2 * p.2.2.1 ![(0,1),(0,1)]) / p.1.2.2

/-- The reconstruction is locally smooth wherever the normal ellipticity
coefficient is nonzero. -/
theorem costaGTPureNormalFromJets_contDiffAt (p : CostaGTPureNormalInputs)
    (ha : p.1.2.2 ≠ 0) : ContDiffAt ℝ ∞ costaGTPureNormalFromJets p := by
  have h11 : ContDiffAt ℝ ∞ (fun q : CostaGTPureNormalInputs => q.1.1) p := contDiffAt_fst.fst
  have h12 : ContDiffAt ℝ ∞ (fun q : CostaGTPureNormalInputs => q.1.2.1) p := contDiffAt_fst.snd.fst
  have h22 : ContDiffAt ℝ ∞ (fun q : CostaGTPureNormalInputs => q.1.2.2) p := contDiffAt_fst.snd.snd
  have hds : ContDiffAt ℝ ∞ (fun q : CostaGTPureNormalInputs => q.2.1.1) p := contDiffAt_snd.fst.fst
  have hd11 : ContDiffAt ℝ ∞ (fun q : CostaGTPureNormalInputs => q.2.1.2.1) p := contDiffAt_snd.fst.snd.fst
  have hd12 : ContDiffAt ℝ ∞ (fun q : CostaGTPureNormalInputs => q.2.1.2.2.1) p := contDiffAt_snd.fst.snd.snd.fst
  have hd22 : ContDiffAt ℝ ∞ (fun q : CostaGTPureNormalInputs => q.2.1.2.2.2) p := contDiffAt_snd.fst.snd.snd.snd
  have hH : ContDiffAt ℝ ∞ (fun q : CostaGTPureNormalInputs => q.2.2.1) p := contDiffAt_snd.snd.fst
  have hT : ContDiffAt ℝ ∞ (fun q : CostaGTPureNormalInputs => q.2.2.2) p := contDiffAt_snd.snd.snd
  have hEval (a b : CostaGTPlane) : ContDiff ℝ ∞
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ ![a,b]) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ ![a,b]).contDiff
  have hh (a b : CostaGTPlane) : ContDiffAt ℝ ∞ (fun q : CostaGTPureNormalInputs => q.2.2.1 ![a,b]) p :=
    (hEval a b).contDiffAt.comp p hH
  have ht (a b : CostaGTPlane) : ContDiffAt ℝ ∞ (fun q : CostaGTPureNormalInputs => q.2.2.2 ![a,b]) p :=
    (hEval a b).contDiffAt.comp p hT
  exact (((((hds.sub (hd11.mul (hh (1,0) (1,0)))).sub (h11.mul (ht (1,0) (0,1)))).sub
    (hd12.mul ((hh (1,0) (0,1)).add (hh (0,1) (1,0))))).sub
    (h12.mul (contDiffAt_const.mul (ht (0,1) (0,1))))).sub
    (hd22.mul (hh (0,1) (0,1)))).div h22 ha

/-- On a compact chart, Hölder input jets and nonzero normal ellipticity
produce a Hölder reconstruction of the last third-derivative component. -/
theorem costaGTPureNormalFromJets_holder
    (α C : ℝ≥0) (hα : 0 < α) (J : CostaGTPlane → CostaGTPureNormalInputs)
    (hJ : HolderOnWith C α J costaGTQuarterHalfSquare)
    (ha : ∀ z ∈ costaGTQuarterHalfSquare, (J z).1.2.2 ≠ 0) :
    ∃ L : ℝ≥0, HolderOnWith L α (costaGTPureNormalFromJets ∘ J) costaGTQuarterHalfSquare := by
  have hcompact : IsCompact costaGTQuarterHalfSquare := isCompact_Icc.prod isCompact_Icc
  have himage : IsCompact (J '' costaGTQuarterHalfSquare) := hcompact.image_of_continuousOn (hJ.continuousOn hα)
  have hloc : LocallyLipschitzOn (J '' costaGTQuarterHalfSquare) costaGTPureNormalFromJets := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := hp
    obtain ⟨L,T,hT,hLip⟩ := ((costaGTPureNormalFromJets_contDiffAt (J z) (ha z hz)).of_le (by norm_num)).exists_lipschitzOnWith
    exact ⟨L,T,mem_nhdsWithin_of_mem_nhds hT,hLip⟩
  obtain ⟨L,hL⟩ := hloc.exists_lipschitzOnWith_of_compact himage
  exact ⟨L*C,by simpa using hL.holderOnWith.comp hJ (by intro z hz; exact ⟨z,hz,rfl⟩)⟩

/-- Quarter dilation pulls an inner-square Hölder field back to a Hölder
field on the closed quarter square. -/
theorem costaGTQuarter_dilate_innerHolder
    {Y : Type*} [PseudoMetricSpace Y] (α C : ℝ≥0) (f : CostaGTPlane → Y)
    (hf : HolderOnWith C α f costaGTInnerHalfSquare) :
    HolderOnWith C α (fun z => f (costaGTSpatialDilation (1/4) z)) costaGTQuarterHalfSquare := by
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
    costaGTQuarterHalfSquare_subset_inner.trans (fun z hz =>
      (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1)
  have hmap : MapsTo (costaGTSpatialDilation (1/4)) costaGTQuarterHalfSquare costaGTInnerHalfSquare :=
    (costaGTQuarterDilation_outer_to_quarter.mono_left hsub).mono_right costaGTQuarterHalfSquare_subset_inner
  have hd (x y : CostaGTPlane) :
      dist (costaGTSpatialDilation (1/4) x) (costaGTSpatialDilation (1/4) y) ≤ dist x y := by
    change dist ((1/4:ℝ) • x) ((1/4:ℝ) • y) ≤ _
    rw [dist_smul₀]
    norm_num
    nlinarith [dist_nonneg (x := x) (y := y)]
  have hh := costaHolderOnWith_of_dist_bound costaGTQuarterHalfSquare α (C:ℝ)
    (fun z => f (costaGTSpatialDilation (1/4) z)) (by
      intro x hx y hy
      have hp := Real.rpow_le_rpow dist_nonneg (hd x y) α.coe_nonneg
      exact (hf.dist_le (hmap hx) (hmap hy)).trans (mul_le_mul_of_nonneg_left hp C.coe_nonneg))
  simpa using hh

/-- The actual coefficient values, one-sided normal coefficient derivatives,
Hessian and tangential Hessian trace form one Hölder family of inputs. -/
theorem costaGTPureNormal_jointHolder
    (α : ℝ≥0) (hα : 0 < α) (K : CostaGTFlatObliqueControls)
    (Q : CostaGTFlatObliqueProblem K) (hαq : K.alpha = α)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (Bβ Hβ : ℝ≥0) (hP : CostaGTBoundaryVectorFirstOrderControls K Q Bβ Hβ)
    (T : CostaGTPlane → (CostaGTPlane [×2]→L[ℝ] ℝ)) (CT : ℝ≥0)
    (hT : HolderOnWith CT α T costaGTQuarterHalfSquare)
    (Ds D11 D12 D22 : CostaGTPlane → CostaGTPlane →L[ℝ] ℝ)
    (Cs C11 C12 C22 : ℝ≥0)
    (hDs : HolderOnWith Cs α Ds costaGTInnerHalfSquare)
    (hD11 : HolderOnWith C11 α D11 costaGTInnerHalfSquare)
    (hD12 : HolderOnWith C12 α D12 costaGTInnerHalfSquare)
    (hD22 : HolderOnWith C22 α D22 costaGTInnerHalfSquare) :
    let d := costaGTSpatialDilation (1/4)
    let J : CostaGTPlane → CostaGTPureNormalInputs := fun z =>
      ((Q.a11 (d z),Q.a12 (d z),Q.a22 (d z)),
       (Ds (d z) (0,1),D11 (d z) (0,1),D12 (d z) (0,1),D22 (d z) (0,1)),
       Q.solutionHessian (d z),T z)
    ∃ C : ℝ≥0, HolderOnWith C α J costaGTQuarterHalfSquare := by
  intro d J
  have hsub : costaGTInnerHalfSquare ⊆ costaGTOuterHalfSquare := by
    intro z hz
    exact (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1
  have ha11 : HolderOnWith K.coefficientHolder α (fun z => Q.a11 (d z)) costaGTQuarterHalfSquare := by
    apply costaGTQuarter_dilate_innerHolder
    simpa only [hαq] using Q.a11_holder.mono hsub
  have ha12 : HolderOnWith K.coefficientHolder α (fun z => Q.a12 (d z)) costaGTQuarterHalfSquare := by
    apply costaGTQuarter_dilate_innerHolder
    simpa only [hαq] using Q.a12_holder.mono hsub
  have ha22 : HolderOnWith K.coefficientHolder α (fun z => Q.a22 (d z)) costaGTQuarterHalfSquare := by
    apply costaGTQuarter_dilate_innerHolder
    simpa only [hαq] using Q.a22_holder.mono hsub
  let E : (CostaGTPlane →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0,1)
  have hEv : LipschitzOnWith ‖E‖₊ E Set.univ := E.lipschitz.lipschitzOnWith
  have hread (F : CostaGTPlane → CostaGTPlane →L[ℝ] ℝ) (C : ℝ≥0)
      (hF : HolderOnWith C α F costaGTInnerHalfSquare) :
      HolderOnWith (‖E‖₊*C) α (fun z => F (d z) (0,1)) costaGTQuarterHalfSquare := by
    have hinner : HolderOnWith (‖E‖₊*C) α (fun z => F z (0,1)) costaGTInnerHalfSquare := by
      simpa [E,Function.comp_def] using hEv.holderOnWith.comp hF (by intro z hz; trivial)
    simpa only [d] using costaGTQuarter_dilate_innerHolder α (‖E‖₊*C) (fun z => F z (0,1)) hinner
  have hs := hread Ds Cs hDs
  have h11 := hread D11 C11 hD11
  have h12 := hread D12 C12 hD12
  have h22 := hread D22 C22 hD22
  obtain ⟨CH,hCH,hest⟩ := O.apply K Bβ Hβ
  let N := Q.solutionSup + Q.sourceSup + Q.sourceHolder + Q.boundarySup +
    Q.boundaryDerivativeSup + Q.boundaryDerivativeHolder
  have hH : HolderOnWith (CH*N) α Q.solutionHessian costaGTInnerHalfSquare := by
    simpa only [N,hαq] using (hest Q hP).2
  have hHq := costaGTQuarter_dilate_innerHolder α (CH*N) Q.solutionHessian hH
  have hcoeff := costaHolderOnWith_prod _ α _ _ (fun z => Q.a11 (d z))
    (fun z => (Q.a12 (d z),Q.a22 (d z))) ha11
    (costaHolderOnWith_prod _ α _ _ (fun z => Q.a12 (d z)) (fun z => Q.a22 (d z)) ha12 ha22)
  have hder := costaHolderOnWith_prod _ α _ _ (fun z => Ds (d z) (0,1))
    (fun z => (D11 (d z) (0,1),D12 (d z) (0,1),D22 (d z) (0,1))) hs
    (costaHolderOnWith_prod _ α _ _ (fun z => D11 (d z) (0,1))
      (fun z => (D12 (d z) (0,1),D22 (d z) (0,1))) h11
      (costaHolderOnWith_prod _ α _ _ (fun z => D12 (d z) (0,1)) (fun z => D22 (d z) (0,1)) h12 h22))
  exact ⟨_,costaHolderOnWith_prod _ α _ _ _ _ hcoeff
    (costaHolderOnWith_prod _ α _ _ _ _ hder (costaHolderOnWith_prod _ α _ _ _ _ hHq hT))⟩

/-- The purely normal third derivative of the actual nonlinear Costa chart
has a Hölder extension to the closed quarter chart. -/
theorem costaMeridian_actual_nonlinear_chart_pureNormal_holderExtension
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (K : CostaGTFlatObliqueControls) (R : ℝ) (hR : 0 < R) :
    ∃ η > 0, ∃ δ > 0, ∀ ε (hε : 0 < ε), ε < δ →
      ∀ hr : ε < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H ε hε hr
      letI := costaExteriorChartedSpace_isManifold H ε hε hr
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε K.alpha), ‖u‖ < η →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε K.alpha u x.val +
          costaRegularCarrierResidual D H ε hε K.alpha u x = 0) →
      (∀ p : costaRegularExteriorSet ε, SurfaceModel.IsBoundaryPoint p →
        costaChallengeTransportedEquation D
          (fun q : costaRegularExteriorSet ε => D.position q.val)
          (fun q : costaRegularExteriorSet ε => D.normal q.val)
          (fun q : costaRegularExteriorSet ε => costaChallengeWeightedValue H ε hε K.alpha u q.val)
          (fun q : costaRegularExteriorSet ε => D.theta q.val) p) →
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H ε hε K.alpha u t₀ K), R ≤ W.rho →
      ∃ C : ℝ≥0, ∃ N : CostaGTPlane → ℝ,
        HolderOnWith C K.alpha N costaGTQuarterHalfSquare ∧
        ∀ z ∈ interior costaGTQuarterHalfSquare,
          fderiv ℝ W.problem.solutionHessian (costaGTSpatialDilation (1/4) z) (0,1) ![(0,1),(0,1)] = N z := by
  have hα1 : K.alpha ≤ 1 := by exact_mod_cast K.alpha_lt_one.le
  obtain ⟨Kq,hKq,B,ηc,hηc,δc,hδc,hchart⟩ :=
    costaMeridian_actual_nonlinear_chart_boundary_hessian_of_oneSidedJet D ha H O K R hR
  obtain ⟨ηf,hηf,δf,hδf,hformula⟩ :=
    costaMeridian_actual_nonlinear_chart_pureNormal_formula D ha H O K R hR
  obtain ⟨δs,hδs,es,hes,hsource⟩ :=
    costaActualGTChart_nonlinearSource_oneSidedHolderJet H D ha K.alpha K.alpha_pos hα1 K O
  obtain ⟨ep,hep,hprincipal⟩ :=
    costaActualGTChart_principalCoefficients_oneSidedHolderJets H D ha K.alpha K.alpha_pos hα1 K O
  refine ⟨min ηc (min ηf δs),lt_min hηc (lt_min hηf hδs),
    min δc (min δf (min es ep)),lt_min hδc (lt_min hδf (lt_min hes hep)),?_⟩
  intro ε hε he hr
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u hu heq hbc t₀ W hRW
  have hec : ε < δc := he.trans_le (min_le_left _ _)
  have hef : ε < δf := (he.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hes' : ε < es := ((he.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hep' : ε < ep := ((he.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have huc : ‖u‖ < ηc := hu.trans_le (min_le_left _ _)
  have huf : ‖u‖ < ηf := (hu.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hus : ‖u‖ ≤ δs := ((hu.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).le
  obtain ⟨Q,hsol,hgrad,hhess,hb1,hb2,hc,hmatrix,hP,hderivative⟩ :=
    hchart ε hε hec hr u huc heq hbc t₀ W hRW
  obtain ⟨CT,T,hT,hTder,hpure⟩ := hformula ε hε hef hr u huf heq hbc t₀ W hRW
    Kq Q hKq hsol hhess hb1 hb2 hc B B hP hmatrix
  have hmatrix' : ∀ z (hz : z ∈ costaGTOuterHalfSquare),
      let ψ := costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart
      let E := costaGTPhysicalArticleMap_fderivEquiv ε hε W.rho W.rho_pos W.rho_le
        W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz
      let P := costaGTChartSymbolFrame E (fderiv ℝ (costaArticleSectionKernel D)
        (ψ z,ε*W.problem.solution z)) (costaGTPhysicalGradientFromJet ε E (W.problem.solutionGradient z))
      Q.a11 z = ε^2*W.rho^2*inner ℝ P.1 P.1 ∧
      Q.a12 z = ε^2*W.rho^2*inner ℝ P.1 P.2 ∧
      Q.a22 z = ε^2*W.rho^2*inner ℝ P.2 P.2 := by
    intro z hz
    exact ⟨(hmatrix z hz).1,(hmatrix z hz).2.1,(hmatrix z hz).2.2.1⟩
  obtain ⟨Cs,Ds,hscont,hDscont,hDs,hDsder⟩ :=
    hsource ε hε hes' u hus t₀ W Kq Q hKq hhess B B hP
      (by intro z hz; exact (hmatrix z hz).2.2.2)
  have hprincipal' := hprincipal ε hε hep' u t₀ W Kq Q hKq hhess B B hP hmatrix'
  obtain ⟨C11,D11,h11cont,hD11cont,hD11,hD11der⟩ := hprincipal' Q.a11 (by simp)
  obtain ⟨C12,D12,h12cont,hD12cont,hD12,hD12der⟩ := hprincipal' Q.a12 (by simp)
  obtain ⟨C22,D22,h22cont,hD22cont,hD22,hD22der⟩ := hprincipal' Q.a22 (by simp)
  let d := costaGTSpatialDilation (1/4)
  let J : CostaGTPlane → CostaGTPureNormalInputs := fun z =>
    ((Q.a11 (d z),Q.a12 (d z),Q.a22 (d z)),
     (Ds (d z) (0,1),D11 (d z) (0,1),D12 (d z) (0,1),D22 (d z) (0,1)),
     Q.solutionHessian (d z),T z)
  obtain ⟨CJ,hJ⟩ := costaGTPureNormal_jointHolder K.alpha K.alpha_pos Kq Q hKq O B B hP T CT hT
    Ds D11 D12 D22 Cs C11 C12 C22 hDs hD11 hD12 hD22
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
    costaGTQuarterHalfSquare_subset_inner.trans (fun z hz =>
      (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1)
  have hmap (z : CostaGTPlane) (hz : z ∈ costaGTQuarterHalfSquare) : d z ∈ costaGTOuterHalfSquare :=
    hsub (costaGTQuarterDilation_outer_to_quarter (hsub hz))
  have ha (z : CostaGTPlane) (hz : z ∈ costaGTQuarterHalfSquare) : (J z).1.2.2 ≠ 0 := by
    have hh := (Q.elliptic (d z) (hmap z hz) (0,1)).1
    have hl := Kq.ellipticityLower_pos
    norm_num at hh
    change Q.a22 (d z) ≠ 0
    linarith
  obtain ⟨C,hN⟩ := costaGTPureNormalFromJets_holder K.alpha CJ K.alpha_pos J hJ ha
  refine ⟨C,costaGTPureNormalFromJets ∘ J,hN,?_⟩
  intro z hz
  have hz' : z ∈ costaGTOuterHalfSquareInterior := interior_mono hsub hz
  have hy0 : d z ∈ interior costaGTInnerHalfSquare := costaGTQuarterDilation_outerInterior_to_innerInterior hz'
  have hy : d z ∈ costaGTOuterHalfSquareInterior :=
    (costaGTInnerHalfSquareInterior_tangential_overlap 0 (by norm_num) hy0).1
  have hDs' := (hDsder (d z) hy).fderiv
  have hD11' := (hD11der (d z) hy).fderiv
  have hD12' := (hD12der (d z) hy).fderiv
  have hD22' := (hD22der (d z) hy).fderiv
  simp only [d] at hDs' hD11' hD12' hD22'
  simpa only [Function.comp_apply,J,costaGTPureNormalFromJets,hhess,d,hDs',hD11',hD12',hD22'] using hpure z hz

end SteklovLean.Costa
