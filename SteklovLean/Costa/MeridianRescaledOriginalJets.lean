module

public import SteklovLean.Costa.MeridianFourthHeightEquation
public import SteklovLean.Costa.MeridianTangentialRescaledJets
public import SteklovLean.Costa.MeridianTangentialRobinRescale

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 30000
set_option maxSynthPendingDepth 8

/-- The actual original solution, twice quarter-scaled onto the standard outer
square, has genuine one-sided jets with the exact chain-rule factors. -/
theorem costaGTTwiceQuarter_originalSolution_jets
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K) (C : ℝ≥0)
    (hf : ContDiffOn ℝ 2 (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hH : HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 2
      (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) :
    let d := costaGTSpatialDilation (1/4)
    let V := fun z => P.solution (d (d z))
    ∃ J : CostaGTClosedOneSidedJets V, ∃ A : ℝ≥0,
      HolderOnWith A K.alpha J.hessian costaGTOuterHalfSquare ∧
      (∀ z ∈ costaGTOuterHalfSquare, ∀ w : CostaGTPlane,
        J.gradient z w = (1/16:ℝ) * P.solutionGradient (d (d z)) w) ∧
      (∀ z ∈ costaGTOuterHalfSquare,
        J.hessian z = (1/256:ℝ) • P.solutionHessian (d (d z))) := by
  intro d V
  let f := fun q => P.solution (d q)
  let L : CostaGTPlane →L[ℝ] CostaGTPlane := (1/4:ℝ) • ContinuousLinearMap.id ℝ CostaGTPlane
  have hd : d = L := by funext z; simp [d,L,costaGTSpatialDilation]
  have hmap : MapsTo d costaGTOuterHalfSquare costaGTQuarterHalfSquare := costaGTQuarterDilation_outer_to_quarter
  obtain ⟨J,A,hJ,hJscale⟩ := costaGTQuarter_rescaled_C2Holder_jets K.alpha C f hf hH
  have hV : ContDiffOn ℝ 2 V costaGTOuterHalfSquare := by
    exact hf.comp L.contDiff.contDiffOn (by simpa only [← hd] using hmap)
  have hgrad (z : CostaGTPlane) (hz : z ∈ costaGTOuterHalfSquare) (w : CostaGTPlane) :
      J.gradient z w = (1/16:ℝ) * P.solutionGradient (d (d z)) w := by
    have hfder := costaGTQuarter_compWithinDerivative P.solution P.solutionGradient
      (costaGTFlatObliqueProblem_solution_hasFDerivWithinAt K P) (d z) (hmap hz)
    have hdder : HasFDerivWithinAt d L costaGTOuterHalfSquare z := by rw [hd]; exact L.hasFDerivAt.hasFDerivWithinAt
    have hcomp := hfder.comp z hdder hmap
    have hcompEq : ((1/4:ℝ) • P.solutionGradient (d (d z))).comp L =
        (1/16:ℝ) • P.solutionGradient (d (d z)) := by
      apply ContinuousLinearMap.ext
      intro a
      simp [L,smul_eq_mul]
      ring
    change HasFDerivWithinAt V _ costaGTOuterHalfSquare z at hcomp
    rw [hcompEq] at hcomp
    have hJgrad := costaGTClosedOneSidedJets_gradient_eq_within V hV J z hz
    change J.gradient z = fderivWithin ℝ V costaGTOuterHalfSquare z at hJgrad
    rw [hJgrad,hcomp.fderivWithin (costaGTOuterHalfSquare_uniqueDiffOn z hz)]
    simp [smul_eq_mul]
  refine ⟨J,A,hJ,hgrad,?_⟩
  intro z hz
  rw [hJscale z hz]
  rw [costaGTScaledSolution_iteratedFDerivWithin_two K P (d z) (hmap hz)]
  rw [smul_smul]
  norm_num [d]

/-- The exact original equation and Robin condition survive twice quarter scaling. -/
theorem costaGTTwiceQuarter_originalSolution_jets_equations
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (hb1 : P.b1 = 0) (hb2 : P.b2 = 0) (hc : P.c = 0) (C : ℝ≥0)
    (hf : ContDiffOn ℝ 2 (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hH : HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 2
      (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) :
    let d := costaGTSpatialDilation (1/4)
    let V := fun z => P.solution (d (d z))
    ∃ J : CostaGTClosedOneSidedJets V, ∃ A : ℝ≥0,
      HolderOnWith A K.alpha J.hessian costaGTOuterHalfSquare ∧
      (∀ z ∈ costaGTOuterHalfSquare, ∀ w : CostaGTPlane,
        J.gradient z w = (1/16:ℝ) * P.solutionGradient (d (d z)) w) ∧
      (∀ z ∈ costaGTOuterHalfSquare,
        J.hessian z = (1/256:ℝ) • P.solutionHessian (d (d z))) ∧
      (∀ z ∈ costaGTOuterHalfSquareInterior,
        P.a11 (d (d z)) * J.hessian z ![(1,0),(1,0)] +
        P.a12 (d (d z)) * (J.hessian z ![(1,0),(0,1)] + J.hessian z ![(0,1),(1,0)]) +
        P.a22 (d (d z)) * J.hessian z ![(0,1),(0,1)] = (1/256:ℝ) * P.source (d (d z))) ∧
      (∀ x ∈ costaGTBoundaryInterval,
        costaGTScaledBeta1 (1/4) (costaGTScaledBeta1 (1/4) P.beta1) x * J.gradient (x,0) (1,0) +
        costaGTScaledBeta2 (1/4) (costaGTScaledBeta2 (1/4) P.beta2) x * J.gradient (x,0) (0,1) +
        V (x,0) = P.boundaryData ((1/16:ℝ)*x)) := by
  intro d V
  obtain ⟨J,A,hJ,hgrad,hhess⟩ := costaGTTwiceQuarter_originalSolution_jets K P C hf hH
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
    costaGTQuarterHalfSquare_subset_inner.trans (fun z hz => (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1)
  refine ⟨J,A,hJ,hgrad,hhess,?_,?_⟩
  · intro z hz
    have h1 := costaGTQuarterDilation_outer_to_quarter (interior_subset hz)
    have h2 := costaGTQuarterDilation_outer_to_quarter (hsub h1)
    have he := costaGTFlatObliqueProblem_equation_hessian_closed K P hb1 hb2 hc (d (d z)) (hsub h2)
    rw [hhess z (interior_subset hz)]
    simp only [ContinuousMultilinearMap.smul_apply, smul_eq_mul]
    nlinarith [he]
  · intro x hx
    have hxouter : (x,0) ∈ costaGTOuterHalfSquare := by
      change x ∈ Icc (-(1/32:ℝ)) (1/32) at hx
      change x ∈ Icc (-(1/32:ℝ)) (1/32) ∧ (0:ℝ) ∈ Icc (-(1/32:ℝ)) 0
      exact ⟨hx,by norm_num⟩
    have hy : (1/16:ℝ)*x ∈ costaGTBoundaryInterval := by
      change x ∈ Icc (-(1/32:ℝ)) (1/32) at hx
      change (1/16:ℝ)*x ∈ Icc (-(1/32:ℝ)) (1/32)
      constructor <;> linarith [hx.1,hx.2]
    have he := P.robin_boundary ((1/16:ℝ)*x) hy
    rw [hgrad (x,0) hxouter (1,0),hgrad (x,0) hxouter (0,1)]
    simp only [V,d,costaGTSpatialDilation,Prod.smul_mk,smul_eq_mul,mul_zero,
      costaGTScaledBeta1,costaGTScaledBeta2] at *
    norm_num at *
    convert he using 1 <;> ring

end SteklovLean.Costa
