module

public import SteklovLean.Costa.BoundaryHessianPureNormalHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 20000
set_option maxSynthPendingDepth 8

/-- Coordinate covectors on the flat chart. -/
def costaGTCoordinate (i : Fin 2) : CostaGTPlane →L[ℝ] ℝ :=
  if i = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Coordinate bilinear tensors on the flat chart. -/
def costaGTHessianBasis (i j : Fin 2) : CostaGTPlane [×2]→L[ℝ] ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compContinuousLinearMap
    ![costaGTCoordinate i,costaGTCoordinate j]

@[simp] theorem costaGTHessianBasis_apply (i j : Fin 2) (x y : CostaGTPlane) :
    costaGTHessianBasis i j ![x,y] = costaGTCoordinate i x * costaGTCoordinate j y := by
  simp [costaGTHessianBasis,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply,Fin.prod_univ_two]

/-- Reconstruct a bilinear tensor from its four coordinate values. -/
def costaGTHessianFromComponents (p : ℝ × ℝ × ℝ × ℝ) : CostaGTPlane [×2]→L[ℝ] ℝ :=
  p.1 • costaGTHessianBasis 0 0 + p.2.1 • costaGTHessianBasis 0 1 +
    p.2.2.1 • costaGTHessianBasis 1 0 + p.2.2.2 • costaGTHessianBasis 1 1

@[simp] theorem costaGTHessianFromComponents_apply (p : ℝ × ℝ × ℝ × ℝ) (x y : CostaGTPlane) :
    costaGTHessianFromComponents p ![x,y] =
      p.1*x.1*y.1 + p.2.1*x.1*y.2 + p.2.2.1*x.2*y.1 + p.2.2.2*x.2*y.2 := by
  simp [costaGTHessianFromComponents,costaGTCoordinate,smul_eq_mul]
  ring

/-- A continuous bilinear tensor is determined by its four coordinate values. -/
theorem costaGTHessianFromComponents_reconstruct (H : CostaGTPlane [×2]→L[ℝ] ℝ) :
    costaGTHessianFromComponents (H ![(1,0),(1,0)],H ![(1,0),(0,1)],
      H ![(0,1),(1,0)],H ![(0,1),(0,1)]) = H := by
  have hxy (x y : CostaGTPlane) :
      costaGTHessianFromComponents (H ![(1,0),(1,0)],H ![(1,0),(0,1)],
        H ![(0,1),(1,0)],H ![(0,1),(0,1)]) ![x,y] = H ![x,y] := by
    have hx : x = x.1 • ((1,0):CostaGTPlane) + x.2 • ((0,1):CostaGTPlane) := by
      ext <;> simp
    have hy : y = y.1 • ((1,0):CostaGTPlane) + y.2 • ((0,1):CostaGTPlane) := by
      ext <;> simp
    let L := costaGTHessianCurry H
    have hh : H ![x,y] = x.1*y.1*H ![(1,0),(1,0)] + x.1*y.2*H ![(1,0),(0,1)] +
        x.2*y.1*H ![(0,1),(1,0)] + x.2*y.2*H ![(0,1),(0,1)] := by
      rw [← costaGTHessianCurry_apply H x y]
      conv_lhs => rw [hx,hy]
      simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
        smul_eq_mul,costaGTHessianCurry_apply]
      ring
    rw [costaGTHessianFromComponents_apply,hh]
    ring
  apply ContinuousMultilinearMap.ext
  intro v
  have hv : v = ![v 0,v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  exact hxy _ _

/-- A smooth map on a compact Hölder image preserves Hölder continuity. -/
theorem costaGTQuarter_localSmooth_holder
    {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (α C : ℝ≥0) (hα : 0 < α) (f : CostaGTPlane → Y)
    (hf : HolderOnWith C α f costaGTQuarterHalfSquare) (Φ : Y → Z)
    (hΦ : ∀ z ∈ costaGTQuarterHalfSquare, ContDiffAt ℝ 1 Φ (f z)) :
    ∃ L : ℝ≥0, HolderOnWith L α (Φ ∘ f) costaGTQuarterHalfSquare := by
  have hcompact : IsCompact costaGTQuarterHalfSquare := isCompact_Icc.prod isCompact_Icc
  have himage : IsCompact (f '' costaGTQuarterHalfSquare) := hcompact.image_of_continuousOn (hf.continuousOn hα)
  have hloc : LocallyLipschitzOn (f '' costaGTQuarterHalfSquare) Φ := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := hp
    obtain ⟨L,U,hU,hLip⟩ := (hΦ z hz).exists_lipschitzOnWith
    exact ⟨L,U,mem_nhdsWithin_of_mem_nhds hU,hLip⟩
  obtain ⟨L,hL⟩ := hloc.exists_lipschitzOnWith_of_compact himage
  exact ⟨L*C,by simpa using hL.holderOnWith.comp hf (by intro z hz; exact ⟨z,hz,rfl⟩)⟩

/-- The four-component Hessian reconstruction is smooth. -/
theorem costaGTHessianFromComponents_contDiff : ContDiff ℝ ∞ costaGTHessianFromComponents := by
  exact (((contDiff_fst.smul contDiff_const).add (contDiff_snd.fst.smul contDiff_const)).add
    (contDiff_snd.snd.fst.smul contDiff_const)).add (contDiff_snd.snd.snd.smul contDiff_const)

/-- Assemble the values of a derivative on the horizontal and normal basis. -/
def costaGTThirdFromColumns
    (p : (CostaGTPlane [×2]→L[ℝ] ℝ) × (CostaGTPlane [×2]→L[ℝ] ℝ)) :
    CostaGTPlane →L[ℝ] (CostaGTPlane [×2]→L[ℝ] ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight p.1 +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight p.2

@[simp] theorem costaGTThirdFromColumns_apply
    (p : (CostaGTPlane [×2]→L[ℝ] ℝ) × (CostaGTPlane [×2]→L[ℝ] ℝ)) (v : CostaGTPlane) :
    costaGTThirdFromColumns p v = v.1 • p.1 + v.2 • p.2 := by
  simp [costaGTThirdFromColumns]

/-- Column assembly is a smooth map of the two Hessian-valued inputs. -/
theorem costaGTThirdFromColumns_contDiff : ContDiff ℝ ∞ costaGTThirdFromColumns := by
  let L1 := (ContinuousLinearMap.smulRightL ℝ CostaGTPlane (CostaGTPlane [×2]→L[ℝ] ℝ))
    (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let L2 := (ContinuousLinearMap.smulRightL ℝ CostaGTPlane (CostaGTPlane [×2]→L[ℝ] ℝ))
    (ContinuousLinearMap.snd ℝ ℝ ℝ)
  exact (L1.contDiff.comp contDiff_fst).add (L2.contDiff.comp contDiff_snd)

/-- A differentiable Hessian field has symmetric tensor derivatives whenever
its values agree locally with the Hessians of C² functions. -/
theorem costaGTFlatObliqueProblem_hessian_fderiv_symmetric
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (x : CostaGTPlane) (hx : x ∈ costaGTOuterHalfSquareInterior)
    (hD : DifferentiableAt ℝ P.solutionHessian x) (v a b : CostaGTPlane) :
    fderiv ℝ P.solutionHessian x v ![a,b] = fderiv ℝ P.solutionHessian x v ![b,a] := by
  have heq : (fun y => P.solutionHessian y ![a,b]) =ᶠ[𝓝 x]
      (fun y => P.solutionHessian y ![b,a]) := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    rw [P.solution_hessian_eq_iteratedFDeriv y hy]
    have hC2 := P.solution_regular_interior.contDiffAt (isOpen_interior.mem_nhds hy)
    exact (hC2.isSymmSndFDerivAt (by norm_num)).iteratedFDeriv_cons
  have h := congrArg (fun L : CostaGTPlane →L[ℝ] ℝ => L v) (heq.fderiv_eq (𝕜 := ℝ))
  have h1 := congrArg (fun L : CostaGTPlane →L[ℝ] ℝ => L v)
    (fderiv_continuousMultilinear_apply_const hD ![a,b])
  have h2 := congrArg (fun L : CostaGTPlane →L[ℝ] ℝ => L v)
    (fderiv_continuousMultilinear_apply_const hD ![b,a])
  simpa using h1.symm.trans (h.trans h2)

/-- A tangential trace agrees with the ordinary derivative wherever the
field is differentiable. -/
theorem costaGT_tangentialTrace_eq_fderiv
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (H : CostaGTPlane → Y) (x : CostaGTPlane) (hH : DifferentiableAt ℝ H x)
    (T : Y) (hT : HasDerivAt (fun t : ℝ => H (x+(t,0))) T 0) :
    T = fderiv ℝ H x (1,0) := by
  have hline : HasDerivAt (fun t : ℝ => x+(t,0)) ((1,0):CostaGTPlane) 0 := by
    have he := (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))
    simpa using he.const_add x
  have hder : HasDerivAt (fun t : ℝ => H (x+(t,0))) (fderiv ℝ H x (1,0)) 0 := by
    have hH' : HasFDerivAt H (fderiv ℝ H x) (x+(0,0)) := by
      rw [show (0,0) = (0:CostaGTPlane) from rfl,add_zero]
      exact hH.hasFDerivAt
    change HasDerivAt (H ∘ fun t : ℝ => x+(t,0)) _ 0
    exact hH'.comp_hasDerivAt 0 hline
  exact hT.unique hder

/-- The entire third derivative of the actual chart Hessian has a Hölder
extension from the interior to the closed quarter square. -/
theorem costaMeridian_actual_nonlinear_chart_hessian_fullDerivative_extension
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
      ∃ C : ℝ≥0, ∃ DH : CostaGTPlane → CostaGTPlane →L[ℝ] (CostaGTPlane [×2]→L[ℝ] ℝ),
        HolderOnWith C K.alpha DH costaGTQuarterHalfSquare ∧
        ∀ z ∈ interior costaGTQuarterHalfSquare,
          DifferentiableAt ℝ W.problem.solutionHessian (costaGTSpatialDilation (1/4) z) ∧
          fderiv ℝ W.problem.solutionHessian (costaGTSpatialDilation (1/4) z) = DH z := by
  obtain ⟨ηt,hηt,δt,hδt,htrace⟩ :=
    costaMeridian_actual_nonlinear_chart_boundary_hessian_normal_compatible D ha H O K R hR
  obtain ⟨ηn,hηn,δn,hδn,hpure⟩ :=
    costaMeridian_actual_nonlinear_chart_pureNormal_holderExtension D ha H O K R hR
  obtain ⟨s,hs,hbridge⟩ := costaMeridian_height_pullback_C3_corrected D ha H O K.alpha K.alpha_pos K.alpha_lt_one
  obtain ⟨e,he,hregular⟩ := costaActualGTChartAssembly_regular_uniform H K.alpha K
  refine ⟨min ηt (min ηn s),lt_min hηt (lt_min hηn hs),
    min δt (min δn e),lt_min hδt (lt_min hδn he),?_⟩
  intro ε hε he' hr
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u hu heq hbc t₀ W hRW
  have het : ε < δt := he'.trans_le (min_le_left _ _)
  have hen : ε < δn := (he'.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have he1 : ε < e := (he'.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hut : ‖u‖ < ηt := hu.trans_le (min_le_left _ _)
  have hun : ‖u‖ < ηn := (hu.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hu1 : ‖u‖ < s := (hu.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  obtain ⟨CT,T,hTH,hTder,hcompat⟩ := htrace ε hε het hr u hut heq hbc t₀ W hRW
  obtain ⟨CN,N22,hN22,hNp⟩ := hpure ε hε hen hr u hun heq hbc t₀ W hRW
  have hreg : ∀ p ∈ costaGTOuterHalfSquareInterior,
      costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart p ∈ costaRegularParameters := by
    intro p hp
    exact hregular ε hε he1 u t₀ W p (interior_subset hp)
  have hchart := costaGTPhysicalTimeLocal_chart_conditions H ε hε K.alpha u W.gamma t₀ W.rho W.delta W.chart
    W.rho_pos W.delta_pos W.rho_eq W.delta_small W.level_interior hreg
    (costaGTPhysicalTimeLocal H ε hε K.alpha u W.gamma t₀ W.rho W.chart) (fun _ _ => Filter.EventuallyEq.rfl)
  let d := costaGTSpatialDilation (1/4)
  let E11 := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ ![(1,0),(0,1)]
  let E12 := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ ![(0,1),(0,1)]
  have hE11 : LipschitzOnWith ‖E11‖₊ E11 Set.univ := E11.lipschitz.lipschitzOnWith
  have hE12 : LipschitzOnWith ‖E12‖₊ E12 Set.univ := E12.lipschitz.lipschitzOnWith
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
  obtain ⟨hg,hp,hr',he''⟩ := hchart z hz
  have htime : ContDiffAt ℝ 3 (costaGTPhysicalTimeLocal H ε hε K.alpha u W.gamma t₀ W.rho W.chart) (d z) :=
    hbridge ε hε u hu1 heq _ _ (d z) hg hp hr' he''
  have hscaled : ContDiffAt ℝ 3 (fun q => ε⁻¹ * costaGTPhysicalTimeLocal H ε hε K.alpha u W.gamma t₀ W.rho W.chart q) (d z) :=
    by simpa [smul_eq_mul] using htime.const_smul ε⁻¹
  have heq' : W.problem.solution =ᶠ[𝓝 (d z)]
      (fun q => ε⁻¹ * costaGTPhysicalTimeLocal H ε hε K.alpha u W.gamma t₀ W.rho W.chart q) := by
    filter_upwards [costaActualGTChartAssembly_scaled_solution_eq_time_local H ε hε K.alpha u t₀ K W (d z) hy] with q hq
    rw [← hq]
    simp [ne_of_gt hε]
  have hC3 : ContDiffAt ℝ 3 W.problem.solution (d z) := hscaled.congr_of_eventuallyEq heq'
  have heqH : W.problem.solutionHessian =ᶠ[𝓝 (d z)] iteratedFDeriv ℝ 2 W.problem.solution := by
    filter_upwards [isOpen_interior.mem_nhds hy] with y hy'
    exact W.problem.solution_hessian_eq_iteratedFDeriv y hy'
  have hdiff : DifferentiableAt ℝ W.problem.solutionHessian (d z) := by
    have hh := (hC3.iteratedFDeriv_right (i := 2) (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact hh.congr_of_eventuallyEq heqH
  have hTeq : T z = fderiv ℝ W.problem.solutionHessian (d z) (1,0) :=
    costaGT_tangentialTrace_eq_fderiv W.problem.solutionHessian (d z) hdiff (T z) (hTder z (interior_subset hz))
  have hsym := costaGTFlatObliqueProblem_hessian_fderiv_symmetric K W.problem (d z) hy hdiff (0,1) (0,1) (1,0)
  have hc11 : fderiv ℝ W.problem.solutionHessian (d z) (0,1) ![(1,0),(1,0)] = T z ![(1,0),(0,1)] :=
    hcompat z hz (1,0)
  have hc12 : fderiv ℝ W.problem.solutionHessian (d z) (0,1) ![(1,0),(0,1)] = T z ![(0,1),(0,1)] :=
    hcompat z hz (0,1)
  have hn22 : fderiv ℝ W.problem.solutionHessian (d z) (0,1) ![(0,1),(0,1)] = N22 z := hNp z hz
  have hNeq : N z = fderiv ℝ W.problem.solutionHessian (d z) (0,1) := by
    rw [← costaGTHessianFromComponents_reconstruct (fderiv ℝ W.problem.solutionHessian (d z) (0,1))]
    simp only [N,Function.comp_apply,parts,hsym,hc11,hc12,hn22]
  refine ⟨hdiff,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = v.1 • ((1,0):CostaGTPlane) + v.2 • ((0,1):CostaGTPlane) := by
    ext <;> simp
  change fderiv ℝ W.problem.solutionHessian (d z) v = v.1 • T z + v.2 • N z
  conv_lhs => rw [hv]
  simp only [map_add,map_smul,← hTeq,← hNeq]

/-- A continuous derivative field on the closed quarter square that agrees
with the interior derivative extends to a genuine within-derivative there. -/
theorem costaGTQuarter_withinDerivative_of_extension
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (H : CostaGTPlane → Y) (hH : ContinuousOn H costaGTOuterHalfSquare)
    (DH : CostaGTPlane → CostaGTPlane →L[ℝ] Y)
    (hDH : ContinuousOn DH costaGTQuarterHalfSquare)
    (hinter : ∀ z ∈ interior costaGTQuarterHalfSquare,
      DifferentiableAt ℝ H (costaGTSpatialDilation (1/4) z) ∧
      fderiv ℝ H (costaGTSpatialDilation (1/4) z) = DH z) :
    ∀ z ∈ costaGTQuarterHalfSquare,
      HasFDerivWithinAt (fun q => H (costaGTSpatialDilation (1/4) q))
        ((1/4:ℝ) • DH z) costaGTQuarterHalfSquare z := by
  let S := interior costaGTQuarterHalfSquare
  let d := costaGTSpatialDilation (1/4)
  let L : CostaGTPlane →L[ℝ] CostaGTPlane := (1/4:ℝ) • ContinuousLinearMap.id ℝ CostaGTPlane
  let F := H ∘ d
  let G := fun z => (1/4:ℝ) • DH z
  have hclosure : closure S = costaGTQuarterHalfSquare := by
    dsimp [S]
    unfold costaGTQuarterHalfSquare
    rw [interior_prod_eq,closure_prod_eq,
      closure_interior_Icc (by norm_num : (-(1/128:ℝ)) ≠ (1/128:ℝ)),
      closure_interior_Icc (by norm_num : (-(1/128:ℝ)) ≠ (0:ℝ))]
  have hconv : Convex ℝ S := by
    dsimp [S]
    exact ((convex_Icc _ _).prod (convex_Icc _ _)).interior
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
    costaGTQuarterHalfSquare_subset_inner.trans (fun z hz =>
      (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1)
  have hmap : MapsTo d costaGTQuarterHalfSquare costaGTOuterHalfSquare := by
    intro z hz
    exact hsub (costaGTQuarterDilation_outer_to_quarter (hsub hz))
  have hdEq : d = fun z => L z := by
    funext z
    simp [d,L,costaGTSpatialDilation]
  have hdcont : Continuous d := by
    rw [hdEq]
    exact L.continuous
  have hFcont : ContinuousOn F costaGTQuarterHalfSquare :=
    hH.comp hdcont.continuousOn hmap
  have hGcont : ContinuousOn G costaGTQuarterHalfSquare := by
    change ContinuousOn (fun z => (1/4:ℝ) • DH z) costaGTQuarterHalfSquare
    exact (continuousOn_const : ContinuousOn (fun _ : CostaGTPlane => (1/4:ℝ)) costaGTQuarterHalfSquare).smul hDH
  have hder (z : CostaGTPlane) (hz : z ∈ S) : HasFDerivAt F (G z) z := by
    have hHz : HasFDerivAt H (DH z) (d z) := by
      rw [← (hinter z hz).2]
      exact (hinter z hz).1.hasFDerivAt
    have hd : HasFDerivAt d L z := by
      rw [hdEq]
      exact L.hasFDerivAt
    have hcomp := hHz.comp z hd
    have hcompEq : (DH z).comp L = G z := by
      apply ContinuousLinearMap.ext
      intro v
      simp [L,G]
    change HasFDerivAt F ((DH z).comp L) z at hcomp
    rw [hcompEq] at hcomp
    exact hcomp
  have hdiff : DifferentiableOn ℝ F S := fun z hz => (hder z hz).differentiableAt.differentiableWithinAt
  have hcont : ∀ w ∈ closure S, ContinuousWithinAt F S w := by
    intro w hw
    exact (hFcont w (hclosure ▸ hw)).mono (by rw [← hclosure]; exact subset_closure)
  intro z hz
  have hlimG : Tendsto G (𝓝[S] z) (𝓝 (G z)) :=
    (hGcont z hz).mono (by rw [← hclosure]; exact subset_closure)
  have heq : (fun w => fderiv ℝ F w) =ᶠ[𝓝[S] z] G := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (hder w hw).fderiv
  have hlim : Tendsto (fun w => fderiv ℝ F w) (𝓝[S] z) (𝓝 (G z)) := hlimG.congr' heq.symm
  have hh := hasFDerivWithinAt_closure_of_tendsto_fderiv hdiff hconv isOpen_interior hcont hlim
  rw [hclosure] at hh
  exact hh

/-- The actual chart Hessian has a Hölder continuous full one-sided first
jet on the closed quarter square, with the exact derivative scaling. -/
theorem costaMeridian_actual_nonlinear_chart_hessian_withinDerivative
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
      ∃ C : ℝ≥0, ∃ DH : CostaGTPlane → CostaGTPlane →L[ℝ] (CostaGTPlane [×2]→L[ℝ] ℝ),
        HolderOnWith C K.alpha DH costaGTQuarterHalfSquare ∧
        (∀ z ∈ interior costaGTQuarterHalfSquare,
          DifferentiableAt ℝ W.problem.solutionHessian (costaGTSpatialDilation (1/4) z) ∧
          fderiv ℝ W.problem.solutionHessian (costaGTSpatialDilation (1/4) z) = DH z) ∧
        ∀ z ∈ costaGTQuarterHalfSquare,
          HasFDerivWithinAt (fun q => W.problem.solutionHessian (costaGTSpatialDilation (1/4) q))
            ((1/4:ℝ) • DH z) costaGTQuarterHalfSquare z := by
  obtain ⟨η,hη,δ,hδ,hfull⟩ :=
    costaMeridian_actual_nonlinear_chart_hessian_fullDerivative_extension D ha H O K R hR
  refine ⟨η,hη,δ,hδ,?_⟩
  intro ε hε he hr
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u hu heq hbc t₀ W hRW
  obtain ⟨C,DH,hDH,hinter⟩ := hfull ε hε he hr u hu heq hbc t₀ W hRW
  exact ⟨C,DH,hDH,hinter,costaGTQuarter_withinDerivative_of_extension W.problem.solutionHessian
    W.problem.solution_hessian_continuous DH (hDH.continuousOn K.alpha_pos) hinter⟩


end SteklovLean.Costa
