module

public import SteklovLean.Costa.MeridianTangentialRobinRescale

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 20000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
  weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

/-- At an interior point, the Hessian of the twice-rescaled tangential
height is the corresponding third derivative of the original solution. -/
theorem costaGTQuarter_rescaledTangential_hessian
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (v : CostaGTPlane → ℝ) (hv : ContDiffOn ℝ 2 v costaGTQuarterHalfSquare)
    (hread : ∀ z ∈ costaGTQuarterHalfSquare,
      v z = (1/4:ℝ) * P.solutionGradient (costaGTSpatialDilation (1/4) z) (1,0))
    (J : CostaGTClosedOneSidedJets (fun z => v (costaGTSpatialDilation (1/4) z)))
    (z : CostaGTPlane) (hz : z ∈ costaGTOuterHalfSquareInterior)
    (hC3 : ContDiffAt ℝ 3 P.solution
      (costaGTSpatialDilation (1/4) (costaGTSpatialDilation (1/4) z)))
    (hy : costaGTSpatialDilation (1/4) (costaGTSpatialDilation (1/4) z) ∈ costaGTOuterHalfSquareInterior)
    (a b : CostaGTPlane) :
    J.hessian z ![a,b] = (1/1024:ℝ) *
      fderiv ℝ P.solutionHessian
        (costaGTSpatialDilation (1/4) (costaGTSpatialDilation (1/4) z)) a ![b,(1,0)] := by
  let d := costaGTSpatialDilation (1/4)
  let V := fun z => v (d z)
  let L : CostaGTPlane →L[ℝ] CostaGTPlane := (1/16:ℝ) • ContinuousLinearMap.id ℝ CostaGTPlane
  let y := d (d z)
  have hL : (fun q => d (d q)) = L := by
    funext q
    simp [d,L,costaGTSpatialDilation,smul_smul]
    norm_num
  have hV : ContDiffAt ℝ 2 V z := J.regular_interior.contDiffAt (isOpen_interior.mem_nhds hz)
  have hH : DifferentiableAt ℝ P.solutionHessian y := by
    have heq : P.solutionHessian =ᶠ[𝓝 y] iteratedFDeriv ℝ 2 P.solution := by
      filter_upwards [isOpen_interior.mem_nhds hy] with q hq
      exact P.solution_hessian_eq_iteratedFDeriv q hq
    have hh := (hC3.iteratedFDeriv_right (i := 2) (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact hh.congr_of_eventuallyEq heq
  have heq : (fun q => fderiv ℝ V q b) =ᶠ[𝓝 z]
      (fun q => (1/64:ℝ) * P.solutionHessian (d (d q)) ![b,(1,0)]) := by
    filter_upwards [isOpen_interior.mem_nhds hz] with q hq
    have h := costaGTQuarter_rescaledTangential_gradient K P v hv hread J q (interior_subset hq) b
    rw [J.gradient_eq_fderiv q hq] at h
    exact h
  let E : (CostaGTPlane [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ ![b,(1,0)]
  have hfield : HasFDerivAt (fun q => (1/64:ℝ) * P.solutionHessian (d (d q)) ![b,(1,0)])
      ((1/64:ℝ) • E.comp ((fderiv ℝ P.solutionHessian y).comp L)) z := by
    have hHL : HasFDerivAt P.solutionHessian (fderiv ℝ P.solutionHessian y) (L z) := by
      have hLy : L z = y := (congrFun hL z).symm
      rw [hLy]
      exact hH.hasFDerivAt
    have hh := (E.hasFDerivAt.comp z (hHL.comp z L.hasFDerivAt)).const_mul (1/64:ℝ)
    simpa only [← hL,Function.comp_def,E,ContinuousMultilinearMap.apply_apply] using hh
  rw [J.hessian_eq_iteratedFDeriv z hz, ← hessian_slice_eq_iteratedFDeriv_two hV a b]
  rw [heq.fderiv_eq, hfield.fderiv]
  simp [E,L,y,d,smul_eq_mul]
  ring


/-- All three arguments of the differentiated Hessian may be cycled at an
interior C³ point. -/
theorem costaGTFlatObliqueProblem_hessian_fderiv_cycle
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (x : CostaGTPlane) (hx : x ∈ costaGTOuterHalfSquareInterior)
    (hC3 : ContDiffAt ℝ 3 P.solution x) (a b c : CostaGTPlane) :
    fderiv ℝ P.solutionHessian x a ![b,c] = fderiv ℝ P.solutionHessian x c ![a,b] := by
  have heq : P.solutionHessian =ᶠ[𝓝 x] iteratedFDeriv ℝ 2 P.solution := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact P.solution_hessian_eq_iteratedFDeriv y hy
  have hfder : fderiv ℝ P.solutionHessian x = fderiv ℝ (iteratedFDeriv ℝ 2 P.solution) x :=
    heq.fderiv_eq
  rw [hfder, fderiv_iteratedFDeriv_two_apply_eq_nested P.solution x a b c hC3,
    fderiv_iteratedFDeriv_two_apply_eq_nested P.solution x c a b hC3]
  exact (fderiv_fderiv_fderiv_cycle_of_contDiffAt P.solution x a b c hC3).trans
    (fderiv_fderiv_fderiv_cycle_of_contDiffAt P.solution x b c a hC3)


/-- The quarter dilation takes the open standard square onto the open
quarter square. -/
theorem costaGTQuarterDilation_outerInterior_to_quarterInterior :
    MapsTo (costaGTSpatialDilation (1/4)) costaGTOuterHalfSquareInterior
      (interior costaGTQuarterHalfSquare) := by
  intro z hz
  change z ∈ interior costaGTOuterHalfSquare at hz
  simp only [costaGTOuterHalfSquare,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo] at hz
  rcases hz with ⟨⟨hl,hr⟩,hb,ht⟩
  simp only [costaGTQuarterHalfSquare,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo]
  change ((-(1/128:ℝ) < (1/4:ℝ)*z.1 ∧ (1/4:ℝ)*z.1 < 1/128) ∧
    (-(1/128:ℝ) < (1/4:ℝ)*z.2 ∧ (1/4:ℝ)*z.2 < 0))
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

/-- A Hölder source on the quarter square stays Hölder after the
quarter pullback and the exact 1/1024 source scaling. -/
theorem costaGTQuarter_rescaledTangential_source_holder
    (α C : ℝ≥0) (F : CostaGTPlane → ℝ)
    (hF : HolderOnWith C α F costaGTQuarterHalfSquare) :
    ∃ C' : ℝ≥0, HolderOnWith C' α
      (fun z => (1/1024:ℝ) * F (costaGTSpatialDilation (1/4) z)) costaGTOuterHalfSquare := by
  let d := costaGTSpatialDilation (1/4)
  have hmap : MapsTo d costaGTOuterHalfSquare costaGTQuarterHalfSquare :=
    costaGTQuarterDilation_outer_to_quarter
  have hdDist (x y : CostaGTPlane) : dist (d x) (d y) ≤ dist x y := by
    change dist ((1/4:ℝ) • x) ((1/4:ℝ) • y) ≤ _
    rw [dist_smul₀]
    norm_num
    nlinarith [dist_nonneg (x := x) (y := y)]
  have hdHolder : HolderOnWith C α (fun z => F (d z)) costaGTOuterHalfSquare := by
    have hh := costaHolderOnWith_of_dist_bound costaGTOuterHalfSquare α (C:ℝ)
      (fun z => F (d z)) (by
        intro x hx y hy
        have hp := Real.rpow_le_rpow dist_nonneg (hdDist x y) α.coe_nonneg
        exact (hF.dist_le (hmap hx) (hmap hy)).trans (mul_le_mul_of_nonneg_left hp C.coe_nonneg))
    simpa using hh
  let A : ℝ →L[ℝ] ℝ := (1/1024:ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hLip : LipschitzOnWith ‖A‖₊ A Set.univ := A.lipschitzWith.lipschitzOnWith
  have hAh := hLip.holderOnWith.comp hdHolder (by intro z hz; trivial)
  refine ⟨‖A‖₊*C,?_⟩
  simpa [A,d,Function.comp_def,Pi.smul_apply,smul_eq_mul] using hAh

/-- The rescaled tangential height satisfies the original differentiated
bulk equation on the standard square, with the exact source factor. -/
theorem costaGTQuarter_rescaledTangential_bulk_equation
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (v : CostaGTPlane → ℝ) (hv : ContDiffOn ℝ 2 v costaGTQuarterHalfSquare)
    (hread : ∀ z ∈ costaGTQuarterHalfSquare,
      v z = (1/4:ℝ) * P.solutionGradient (costaGTSpatialDilation (1/4) z) (1,0))
    (J : CostaGTClosedOneSidedJets (fun z => v (costaGTSpatialDilation (1/4) z)))
    (hC3 : ContDiffOn ℝ 3 (fun q => P.solution (costaGTSpatialDilation (1/4) q))
      costaGTQuarterHalfSquare)
    (F : CostaGTPlane → ℝ)
    (hbulk : ∀ q ∈ interior costaGTQuarterHalfSquare,
      let y := costaGTSpatialDilation (1/4) q
      P.a11 y * fderiv ℝ P.solutionHessian y (1,0) ![(1,0),(1,0)] +
        P.a12 y * (fderiv ℝ P.solutionHessian y (1,0) ![(1,0),(0,1)] +
          fderiv ℝ P.solutionHessian y (1,0) ![(0,1),(1,0)]) +
        P.a22 y * fderiv ℝ P.solutionHessian y (1,0) ![(0,1),(0,1)] = F q) :
    ∀ z ∈ costaGTOuterHalfSquareInterior,
      let y := costaGTSpatialDilation (1/4) (costaGTSpatialDilation (1/4) z)
      P.a11 y * J.hessian z ![(1,0),(1,0)] +
        P.a12 y * (J.hessian z ![(1,0),(0,1)] + J.hessian z ![(0,1),(1,0)]) +
        P.a22 y * J.hessian z ![(0,1),(0,1)] =
          (1/1024:ℝ) * F (costaGTSpatialDilation (1/4) z) := by
  intro z hz y
  let d := costaGTSpatialDilation (1/4)
  let q := d z
  have hq : q ∈ interior costaGTQuarterHalfSquare :=
    costaGTQuarterDilation_outerInterior_to_quarterInterior hz
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
    costaGTQuarterHalfSquare_subset_inner.trans (fun x hx =>
      (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hx).1)
  have hqouter : q ∈ costaGTOuterHalfSquareInterior := interior_mono hsub hq
  have hy0 : d q ∈ interior costaGTInnerHalfSquare :=
    costaGTQuarterDilation_outerInterior_to_innerInterior hqouter
  have hy : d q ∈ costaGTOuterHalfSquareInterior :=
    (costaGTInnerHalfSquareInterior_tangential_overlap 0 (by norm_num) hy0).1
  have hC3q : ContDiffAt ℝ 3 (fun q => P.solution (d q)) q :=
    (hC3 q (interior_subset hq)).contDiffAt
      (mem_of_superset (isOpen_interior.mem_nhds hq) interior_subset)
  have hpoint : (4:ℝ) • (d q) = q := by
    simp [d,costaGTSpatialDilation,smul_smul]
  have hcomp : ContDiffAt ℝ 3 (fun t => P.solution (d ((4:ℝ) • t))) (d q) := by
    have hh : ContDiffAt ℝ 3 (fun t => P.solution (d t)) ((4:ℝ) • (d q)) := by
      rw [hpoint]
      exact hC3q
    exact hh.comp (d q) ((contDiffAt_id : ContDiffAt ℝ 3 (fun t : CostaGTPlane => t) (d q)).const_smul (4:ℝ))
  have hid : (fun t : CostaGTPlane => P.solution (d ((4:ℝ) • t))) = P.solution := by
    funext t
    simp [d,costaGTSpatialDilation,smul_smul]
  have hC3y : ContDiffAt ℝ 3 P.solution (d q) := by rwa [hid] at hcomp
  have hj (a b : CostaGTPlane) : J.hessian z ![a,b] = (1/1024:ℝ) *
      fderiv ℝ P.solutionHessian (d q) (1,0) ![a,b] := by
    have hh := costaGTQuarter_rescaledTangential_hessian K P v hv hread J z hz hC3y hy a b
    rw [costaGTFlatObliqueProblem_hessian_fderiv_cycle K P (d q) hy hC3y a b (1,0)] at hh
    exact hh
  have he := hbulk q hq
  change P.a11 (d q) * _ + P.a12 (d q) * _ + P.a22 (d q) * _ = F q at he
  change P.a11 (d q) * _ + P.a12 (d q) * _ + P.a22 (d q) * _ = (1/1024:ℝ) * F q
  rw [hj (1,0) (1,0),hj (1,0) (0,1),hj (0,1) (1,0),hj (0,1) (0,1)]
  linarith

end SteklovLean.Costa
