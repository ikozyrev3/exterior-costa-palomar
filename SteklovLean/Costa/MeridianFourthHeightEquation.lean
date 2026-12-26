module

public import SteklovLean.Costa.MeridianFourthEllipticBootstrap

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 30000
set_option maxSynthPendingDepth 8

/-- The full second within-derivative of the thrice-scaled actual solution
is the original stored Hessian with the exact factor 1/4096. -/
theorem costaGTQuarter_tripleScaled_secondWithin
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (z : CostaGTPlane) (hz : z ∈ costaGTQuarterHalfSquare) (a b : CostaGTPlane) :
    let d := costaGTSpatialDilation (1/4)
    let f := fun q => P.solution (d (d (d q)))
    fderivWithin ℝ (fderivWithin ℝ f costaGTQuarterHalfSquare) costaGTQuarterHalfSquare z a b =
      (1/4096:ℝ) * P.solutionHessian (d (d (d z))) ![a,b] := by
  intro d f
  let S := costaGTQuarterHalfSquare
  let p := fun q => d (d (d q))
  let L : CostaGTPlane →L[ℝ] CostaGTPlane := (1/64:ℝ) • ContinuousLinearMap.id ℝ CostaGTPlane
  let G := fun q => P.solutionGradient (p q)
  have hL : p = L := by
    funext q
    simp [p,d,L,costaGTSpatialDilation,smul_smul]
    norm_num
  have hsub : S ⊆ costaGTOuterHalfSquare := costaGTQuarterHalfSquare_subset_inner.trans
    (fun q hq => (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hq).1)
  have hmap : MapsTo p S costaGTOuterHalfSquare := by
    intro q hq
    have h1 : d q ∈ S := costaGTQuarterDilation_outer_to_quarter (hsub hq)
    have h2 : d (d q) ∈ S := costaGTQuarterDilation_outer_to_quarter (hsub h1)
    exact hsub (costaGTQuarterDilation_outer_to_quarter (hsub h2))
  have hp (q : CostaGTPlane) : HasFDerivWithinAt p L S q := by
    rw [hL]
    exact L.hasFDerivAt.hasFDerivWithinAt
  have hD (q : CostaGTPlane) (hq : q ∈ S) :
      fderivWithin ℝ f S q = (1/64:ℝ) • G q := by
    have hh := (costaGTFlatObliqueProblem_solution_hasFDerivWithinAt K P (p q) (hmap hq)).comp q (hp q) hmap
    have he : (P.solutionGradient (p q)).comp L = (1/64:ℝ) • P.solutionGradient (p q) := by
      apply ContinuousLinearMap.ext
      intro w
      simp [L]
    change HasFDerivWithinAt f _ S q at hh
    rw [he] at hh
    exact hh.fderivWithin (costaGTQuarter_uniqueDiffOn q hq)
  have hG : HasFDerivWithinAt (fun q => (1/64:ℝ) • G q)
      ((1/4096:ℝ) • costaGTHessianCurry (P.solutionHessian (p z))) S z := by
    have hh := ((costaGTFlatObliqueProblem_gradient_hasFDerivWithinAt K P (p z) (hmap hz)).comp z (hp z) hmap).const_smul (1/64:ℝ)
    have he : (1/64:ℝ) • (costaGTHessianCurry (P.solutionHessian (p z))).comp L =
        (1/4096:ℝ) • costaGTHessianCurry (P.solutionHessian (p z)) := by
      apply ContinuousLinearMap.ext
      intro w
      simp [L,smul_smul]
      norm_num
    change HasFDerivWithinAt _ _ S z at hh
    rw [he] at hh
    exact hh
  have hG' : HasFDerivWithinAt (fderivWithin ℝ f S)
      ((1/4096:ℝ) • costaGTHessianCurry (P.solutionHessian (p z))) S z := by
    apply hG.congr
    · intro q hq
      exact hD q hq
    · exact hD z hz
  rw [hG'.fderivWithin (costaGTQuarter_uniqueDiffOn z hz)]
  simp [costaGTHessianCurry_apply,p,smul_eq_mul]

/-- The zero-lower-order non-divergence equation extends to the closed
half-square by continuity of the actual coefficients, Hessian and source. -/
theorem costaGTFlatObliqueProblem_equation_hessian_closed
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (hb1 : P.b1 = 0) (hb2 : P.b2 = 0) (hc : P.c = 0) :
    ∀ z ∈ costaGTOuterHalfSquare,
      P.a11 z * P.solutionHessian z ![(1,0),(1,0)] +
      P.a12 z * (P.solutionHessian z ![(1,0),(0,1)] + P.solutionHessian z ![(0,1),(1,0)]) +
      P.a22 z * P.solutionHessian z ![(0,1),(0,1)] = P.source z := by
  let S := costaGTOuterHalfSquare
  let E (a b : CostaGTPlane) := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ ![a,b]
  have hH (a b : CostaGTPlane) : ContinuousOn (fun z => P.solutionHessian z ![a,b]) S :=
    (E a b).continuous.comp_continuousOn P.solution_hessian_continuous
  let F := fun z => P.a11 z * P.solutionHessian z ![(1,0),(1,0)] +
      P.a12 z * (P.solutionHessian z ![(1,0),(0,1)] + P.solutionHessian z ![(0,1),(1,0)]) +
      P.a22 z * P.solutionHessian z ![(0,1),(0,1)]
  have hF : ContinuousOn F S :=
    (((P.a11_holder.continuousOn K.alpha_pos).mul (hH (1,0) (1,0))).add
      ((P.a12_holder.continuousOn K.alpha_pos).mul ((hH (1,0) (0,1)).add (hH (0,1) (1,0))))).add
        ((P.a22_holder.continuousOn K.alpha_pos).mul (hH (0,1) (0,1)))
  have hi : Set.EqOn F P.source (interior S) := by
    intro z hz
    have hh := P.equation z hz
    rw [hb1,hb2,hc] at hh
    simpa only [costaGTFlatOperator,Pi.zero_apply,zero_mul,add_zero,
      ← P.solution_hessian_eq_iteratedFDeriv z hz,F,add_assoc] using hh
  have hclosure : closure (interior S) = S := by
    dsimp [S]
    unfold costaGTOuterHalfSquare
    rw [interior_prod_eq,closure_prod_eq,
      closure_interior_Icc (by norm_num : (-(1/32:ℝ)) ≠ (1/32:ℝ)),
      closure_interior_Icc (by norm_num : (-(1/32:ℝ)) ≠ (0:ℝ))]
  exact hi.of_subset_closure hF (P.source_holder.continuousOn K.alpha_pos)
    interior_subset (by rw [hclosure])

/-- The exact original elliptic equation on the thrice-scaled quarter chart. -/
theorem costaGTQuarter_tripleScaled_heightEquation
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (hb1 : P.b1 = 0) (hb2 : P.b2 = 0) (hc : P.c = 0)
    (z : CostaGTPlane) (hz : z ∈ costaGTQuarterHalfSquare) :
    let d := costaGTSpatialDilation (1/4)
    let f := fun q => P.solution (d (d (d q)))
    let D := fderivWithin ℝ (fderivWithin ℝ f costaGTQuarterHalfSquare) costaGTQuarterHalfSquare z
    let y := d (d (d z))
    P.a11 y * D (1,0) (1,0) + P.a12 y * (D (1,0) (0,1) + D (0,1) (1,0)) +
      P.a22 y * D (0,1) (0,1) = (1/4096:ℝ) * P.source y := by
  intro d f D y
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare := costaGTQuarterHalfSquare_subset_inner.trans
    (fun q hq => (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hq).1)
  have h1 : d z ∈ costaGTQuarterHalfSquare := costaGTQuarterDilation_outer_to_quarter (hsub hz)
  have h2 : d (d z) ∈ costaGTQuarterHalfSquare := costaGTQuarterDilation_outer_to_quarter (hsub h1)
  have hy : y ∈ costaGTOuterHalfSquare := hsub (costaGTQuarterDilation_outer_to_quarter (hsub h2))
  have he := costaGTFlatObliqueProblem_equation_hessian_closed K P hb1 hb2 hc y hy
  have hD (a b : CostaGTPlane) : D a b = (1/4096:ℝ) * P.solutionHessian y ![a,b] :=
    costaGTQuarter_tripleScaled_secondWithin K P z hz a b
  rw [hD,hD,hD,hD]
  nlinarith [he]

/-- The exact height equation closes the C⁴ bootstrap for the actual
zero-lower-order oblique problem on the thrice-scaled quarter chart. -/
theorem costaGTQuarter_tripleScaled_solution_C4
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (hb1 : P.b1 = 0) (hb2 : P.b2 = 0) (hc : P.c = 0)
    (hf3 : ContDiffOn ℝ 3 (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hA : ContDiffOn ℝ 2 (fun q => (P.a11 (costaGTSpatialDilation (1/4) q),
      P.a12 (costaGTSpatialDilation (1/4) q),P.a22 (costaGTSpatialDilation (1/4) q))) costaGTQuarterHalfSquare)
    (hs : ContDiffOn ℝ 2 (fun q => P.source (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hg : let d := costaGTSpatialDilation (1/4)
      let f := fun z => P.solution (d (d (d z)))
      ContDiffOn ℝ 3 (fun z => fderivWithin ℝ f costaGTQuarterHalfSquare z (1,0)) costaGTQuarterHalfSquare) :
    let d := costaGTSpatialDilation (1/4)
    ContDiffOn ℝ 4 (fun z => P.solution (d (d (d z)))) costaGTQuarterHalfSquare := by
  intro d
  let S := costaGTQuarterHalfSquare
  let f := fun z => P.solution (d (d (d z)))
  let A := fun z => (P.a11 (d (d (d z))),P.a12 (d (d (d z))),P.a22 (d (d (d z))))
  let s := fun z => (1/4096:ℝ) * P.source (d (d (d z)))
  let L : CostaGTPlane →L[ℝ] CostaGTPlane := (1/16:ℝ) • ContinuousLinearMap.id ℝ CostaGTPlane
  let m := fun z => d (d z)
  have hm : m = L := by
    funext z
    simp [m,d,L,costaGTSpatialDilation,smul_smul]
    norm_num
  have hsub : S ⊆ costaGTOuterHalfSquare := costaGTQuarterHalfSquare_subset_inner.trans
    (fun z hz => (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1)
  have hmap : MapsTo m S S := by
    intro z hz
    have h1 : d z ∈ S := costaGTQuarterDilation_outer_to_quarter (hsub hz)
    exact costaGTQuarterDilation_outer_to_quarter (hsub h1)
  have hmcont : ContDiffOn ℝ ∞ m S := by rw [hm]; exact L.contDiff.contDiffOn
  have hf3' : ContDiffOn ℝ 3 f S := hf3.comp (hmcont.of_le (by simp)) hmap
  have hA' : ContDiffOn ℝ 2 A S := hA.comp (hmcont.of_le (by simp)) hmap
  have hs' : ContDiffOn ℝ 2 s S := by
    simpa only [smul_eq_mul,Function.comp_def] using
      (hs.comp (hmcont.of_le (by simp)) hmap).const_smul (1/4096:ℝ)
  have ha : ContDiffOn ℝ 2 (fun z => P.a11 (d (d (d z)))) S := hA'.fst
  have hb : ContDiffOn ℝ 2 (fun z => P.a12 (d (d (d z)))) S := hA'.snd.fst
  have hc' : ContDiffOn ℝ 2 (fun z => P.a22 (d (d (d z)))) S := hA'.snd.snd
  have hnz (z : CostaGTPlane) (hz : z ∈ S) : P.a22 (d (d (d z))) ≠ 0 := by
    have hy : d (d (d z)) ∈ costaGTOuterHalfSquare :=
      hsub (costaGTQuarterDilation_outer_to_quarter (hsub (hmap hz)))
    have hh := (P.elliptic (d (d (d z))) hy (0,1)).1
    have hl := K.ellipticityLower_pos
    norm_num at hh
    linarith
  apply costaGTQuarter_C4_of_tangential_C3_and_elliptic f
    (fun z => P.a11 (d (d (d z)))) (fun z => P.a12 (d (d (d z))))
    (fun z => P.a22 (d (d (d z)))) s hf3' hg ha hb hc' hs' hnz
  intro z hz
  exact costaGTQuarter_tripleScaled_heightEquation K P hb1 hb2 hc z hz

end SteklovLean.Costa
