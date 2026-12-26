module

public import SteklovLean.Costa.MeridianFourthHeightEquation

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 50000
set_option maxSynthPendingDepth 8


theorem costaGTQuarter_iterate_maps (m : ℕ) :
    MapsTo ((costaGTSpatialDilation (1/4))^[m]) costaGTQuarterHalfSquare costaGTQuarterHalfSquare := by
  apply MapsTo.iterate
  intro z hz
  exact costaGTQuarterDilation_outer_to_quarter
    (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) (costaGTQuarterHalfSquare_subset_inner hz)).1

theorem costaGTQuarter_iterate_apply (m : ℕ) (z : CostaGTPlane) :
    (costaGTSpatialDilation (1/4))^[m] z = ((1/4:ℝ)^m) • z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [costaGTSpatialDilation,smul_smul,pow_succ']

/-- Exact second within-derivative at the iteratively scaled chart. -/
theorem costaGTQuarter_iterated_secondWithin (m : ℕ)
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (z : CostaGTPlane) (hz : z ∈ costaGTQuarterHalfSquare) (a b : CostaGTPlane) :
    let d := costaGTSpatialDilation (1/4)
    let f := fun q => P.solution (d (d (d^[m] q)))
    fderivWithin ℝ (fderivWithin ℝ f costaGTQuarterHalfSquare) costaGTQuarterHalfSquare z a b =
      ((1/4:ℝ)^(m+2))^2 * P.solutionHessian (d (d (d^[m] z))) ![a,b] := by
  intro d f
  let S := costaGTQuarterHalfSquare
  let p := fun q => d (d (d^[m] q))
  let L : CostaGTPlane →L[ℝ] CostaGTPlane := ((1/4:ℝ)^(m+2)) • ContinuousLinearMap.id ℝ CostaGTPlane
  let G := fun q => P.solutionGradient (p q)
  have hL : p = L := by
    funext q
    dsimp [p,d]
    rw [costaGTQuarter_iterate_apply]
    simp [L,costaGTSpatialDilation,smul_smul,pow_succ']
  have hsub : S ⊆ costaGTOuterHalfSquare := costaGTQuarterHalfSquare_subset_inner.trans
    (fun q hq => (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hq).1)
  have hmap : MapsTo p S costaGTOuterHalfSquare := by
    intro q hq
    exact hsub (costaGTQuarter_iterate_maps 2 (costaGTQuarter_iterate_maps m hq))
  have hp (q : CostaGTPlane) : HasFDerivWithinAt p L S q := by
    rw [hL]
    exact L.hasFDerivAt.hasFDerivWithinAt
  have hD (q : CostaGTPlane) (hq : q ∈ S) :
      fderivWithin ℝ f S q = ((1/4:ℝ)^(m+2)) • G q := by
    have hh := (costaGTFlatObliqueProblem_solution_hasFDerivWithinAt K P (p q) (hmap hq)).comp q (hp q) hmap
    have he : (P.solutionGradient (p q)).comp L = ((1/4:ℝ)^(m+2)) • P.solutionGradient (p q) := by
      apply ContinuousLinearMap.ext
      intro w
      simp [L]
    change HasFDerivWithinAt f _ S q at hh
    rw [he] at hh
    exact hh.fderivWithin (costaGTQuarter_uniqueDiffOn q hq)
  have hG : HasFDerivWithinAt (fun q => ((1/4:ℝ)^(m+2)) • G q)
      (((1/4:ℝ)^(m+2))^2 • costaGTHessianCurry (P.solutionHessian (p z))) S z := by
    have hh := ((costaGTFlatObliqueProblem_gradient_hasFDerivWithinAt K P (p z) (hmap hz)).comp z (hp z) hmap).const_smul ((1/4:ℝ)^(m+2))
    have he : ((1/4:ℝ)^(m+2)) • (costaGTHessianCurry (P.solutionHessian (p z))).comp L =
        ((1/4:ℝ)^(m+2))^2 • costaGTHessianCurry (P.solutionHessian (p z)) := by
      apply ContinuousLinearMap.ext
      intro w
      simp [L,smul_smul,pow_two]
    change HasFDerivWithinAt _ _ S z at hh
    rw [he] at hh
    exact hh
  have hG' : HasFDerivWithinAt (fderivWithin ℝ f S)
      (((1/4:ℝ)^(m+2))^2 • costaGTHessianCurry (P.solutionHessian (p z))) S z := by
    apply hG.congr
    · intro q hq
      exact hD q hq
    · exact hD z hz
  rw [hG'.fderivWithin (costaGTQuarter_uniqueDiffOn z hz)]
  simp [costaGTHessianCurry_apply,p,smul_eq_mul]

/-- The exact original elliptic equation on the iteratively scaled quarter chart. -/
theorem costaGTQuarter_iterated_heightEquation (m : ℕ)
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (hb1 : P.b1 = 0) (hb2 : P.b2 = 0) (hc : P.c = 0)
    (z : CostaGTPlane) (hz : z ∈ costaGTQuarterHalfSquare) :
    let d := costaGTSpatialDilation (1/4)
    let f := fun q => P.solution (d (d (d^[m] q)))
    let D := fderivWithin ℝ (fderivWithin ℝ f costaGTQuarterHalfSquare) costaGTQuarterHalfSquare z
    let y := d (d (d^[m] z))
    P.a11 y * D (1,0) (1,0) + P.a12 y * (D (1,0) (0,1) + D (0,1) (1,0)) +
      P.a22 y * D (0,1) (0,1) = ((1/4:ℝ)^(m+2))^2 * P.source y := by
  intro d f D y
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare := costaGTQuarterHalfSquare_subset_inner.trans
    (fun q hq => (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hq).1)
  have hy : y ∈ costaGTOuterHalfSquare :=
    hsub (costaGTQuarter_iterate_maps 2 (costaGTQuarter_iterate_maps m hz))
  have he := costaGTFlatObliqueProblem_equation_hessian_closed K P hb1 hb2 hc y hy
  have hD (a b : CostaGTPlane) : D a b = ((1/4:ℝ)^(m+2))^2 * P.solutionHessian y ![a,b] :=
    costaGTQuarter_iterated_secondWithin m K P z hz a b
  rw [hD,hD,hD,hD]
  rw [← he]
  ring


end SteklovLean.Costa
