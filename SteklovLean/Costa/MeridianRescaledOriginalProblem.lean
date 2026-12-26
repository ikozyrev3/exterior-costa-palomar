module

public import SteklovLean.Costa.MeridianRescaledOriginalJets
public import SteklovLean.Costa.MeridianTangentialTwiceAssembly

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 50000
set_option maxSynthPendingDepth 8

/-- The actual zero-lower-order problem can be restricted by two quarter
scalings, retaining its original solution, equation and Robin data. -/
theorem costaGTTwiceQuarter_rescale_original_problem
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (hb1 : P.b1 = 0) (hb2 : P.b2 = 0) (hc : P.c = 0)
    (B H : ℝ≥0) (hP : CostaGTBoundaryVectorFirstOrderControls K P B H) (C : ℝ≥0)
    (hf : ContDiffOn ℝ 2 (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hH : HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 2
      (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) :
    let d := costaGTSpatialDilation (1/4)
    ∃ Q : CostaGTFlatObliqueProblem (costaGTQuarterControls (costaGTQuarterControls K)),
      Q.a11 = costaGTScaledA11 (1/4) (costaGTScaledA11 (1/4) P.a11) ∧
      Q.a12 = costaGTScaledA12 (1/4) (costaGTScaledA12 (1/4) P.a12) ∧
      Q.a22 = costaGTScaledA22 (1/4) (costaGTScaledA22 (1/4) P.a22) ∧
      Q.b1 = 0 ∧ Q.b2 = 0 ∧ Q.c = 0 ∧
      Q.beta1 = costaGTScaledBeta1 (1/4) (costaGTScaledBeta1 (1/4) P.beta1) ∧
      Q.beta2 = costaGTScaledBeta2 (1/4) (costaGTScaledBeta2 (1/4) P.beta2) ∧
      Q.solution = (fun z => P.solution (d (d z))) ∧
      (∀ z ∈ costaGTOuterHalfSquare, ∀ w : CostaGTPlane,
        Q.solutionGradient z w = (1/16:ℝ) * P.solutionGradient (d (d z)) w) ∧
      (∀ z ∈ costaGTOuterHalfSquare,
        Q.solutionHessian z = (1/256:ℝ) • P.solutionHessian (d (d z))) ∧
      Q.source = (fun z => (1/256:ℝ) * P.source (d (d z))) ∧
      Q.boundaryData = (fun x => P.boundaryData ((1/16:ℝ)*x)) ∧
      Q.boundaryDerivative = (fun x => (1/16:ℝ)*P.boundaryDerivative ((1/16:ℝ)*x)) ∧
      CostaGTBoundaryVectorFirstOrderControls (costaGTQuarterControls (costaGTQuarterControls K)) Q B H := by
  intro d
  let V := fun z => P.solution (d (d z))
  let F := fun z => (1/256:ℝ)*P.source (d (d z))
  let g := fun x : ℝ => P.boundaryData ((1/16:ℝ)*x)
  let dg := fun x : ℝ => (1/16:ℝ)*P.boundaryDerivative ((1/16:ℝ)*x)
  obtain ⟨J,A,hJ,hgrad,hhess,heq,hrobin⟩ :=
    costaGTTwiceQuarter_originalSolution_jets_equations K P hb1 hb2 hc C hf hH
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
    costaGTQuarterHalfSquare_subset_inner.trans (fun z hz => (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1)
  have hmap : MapsTo (fun z => d (d z)) costaGTOuterHalfSquare costaGTOuterHalfSquare := by
    intro z hz
    exact hsub (costaGTQuarterDilation_outer_to_quarter (hsub (costaGTQuarterDilation_outer_to_quarter hz)))
  have hdist (x y : CostaGTPlane) : dist (d (d x)) (d (d y)) ≤ dist x y := by
    change dist ((1/4:ℝ) • ((1/4:ℝ) • x)) ((1/4:ℝ) • ((1/4:ℝ) • y)) ≤ _
    rw [dist_smul₀,dist_smul₀]
    norm_num
    nlinarith [dist_nonneg (x := x) (y := y)]
  have hsource : HolderOnWith P.sourceHolder K.alpha (fun z => P.source (d (d z))) costaGTOuterHalfSquare := by
    have hh := costaHolderOnWith_of_dist_bound costaGTOuterHalfSquare K.alpha P.sourceHolder _ (by
      intro x hx y hy
      have hp := Real.rpow_le_rpow dist_nonneg (hdist x y) K.alpha.coe_nonneg
      exact (P.source_holder.dist_le (hmap hx) (hmap hy)).trans (mul_le_mul_of_nonneg_left hp P.sourceHolder.coe_nonneg))
    simpa using hh
  let LF : ℝ →L[ℝ] ℝ := (1/256:ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hLF : LipschitzOnWith ‖LF‖₊ LF Set.univ := LF.lipschitzWith.lipschitzOnWith
  have hF : HolderOnWith (‖LF‖₊ * P.sourceHolder) K.alpha F costaGTOuterHalfSquare := by
    simpa [LF,F,Function.comp_def,smul_eq_mul] using hLF.holderOnWith.comp hsource (by intro z hz; trivial)
  have hbmap : MapsTo (fun x : ℝ => (1/16:ℝ)*x) costaGTBoundaryInterval costaGTBoundaryInterval := by
    intro x hx
    change x ∈ Icc (-(1/32:ℝ)) (1/32) at hx
    change (1/16:ℝ)*x ∈ Icc (-(1/32:ℝ)) (1/32)
    constructor <;> linarith [hx.1,hx.2]
  have hbdist (x y : ℝ) : dist ((1/16:ℝ)*x) ((1/16:ℝ)*y) ≤ dist x y := by
    change dist ((1/16:ℝ) • x) ((1/16:ℝ) • y) ≤ _
    rw [dist_smul₀]
    norm_num
    nlinarith [dist_nonneg (x := x) (y := y)]
  have hD : HolderOnWith P.boundaryDerivativeHolder K.alpha
      (fun x : ℝ => P.boundaryDerivative ((1/16:ℝ)*x)) costaGTBoundaryInterval := by
    have hh := costaHolderOnWith_of_dist_bound costaGTBoundaryInterval K.alpha P.boundaryDerivativeHolder _ (by
      intro x hx y hy
      have hp := Real.rpow_le_rpow dist_nonneg (hbdist x y) K.alpha.coe_nonneg
      exact (P.boundary_derivative_holder.dist_le (hbmap hx) (hbmap hy)).trans
        (mul_le_mul_of_nonneg_left hp P.boundaryDerivativeHolder.coe_nonneg))
    simpa using hh
  let LD : ℝ →L[ℝ] ℝ := (1/16:ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hLD : LipschitzOnWith ‖LD‖₊ LD Set.univ := LD.lipschitzWith.lipschitzOnWith
  have hdg : HolderOnWith (‖LD‖₊ * P.boundaryDerivativeHolder) K.alpha dg costaGTBoundaryInterval := by
    simpa [LD,dg,Function.comp_def,smul_eq_mul] using hLD.holderOnWith.comp hD (by intro z hz; trivial)
  have hg : ∀ x ∈ costaGTBoundaryInterval, HasDerivAt g (dg x) x := by
    intro x hx
    have hy : (1/16:ℝ)*x ∈ costaGTBoundaryIntervalInterior := by
      change x ∈ Icc (-(1/32:ℝ)) (1/32) at hx
      change (1/16:ℝ)*x ∈ interior (Icc (-(1/32:ℝ)) (1/32))
      rw [interior_Icc]
      constructor <;> linarith [hx.1,hx.2]
    have hd0 : HasDerivAt P.boundaryData (P.boundaryDerivative ((1/16:ℝ)*x)) ((1/16:ℝ)*x) := by
      have hh := (P.boundary_regular_interior _ hy).contDiffAt (isOpen_interior.mem_nhds hy)
      rw [P.boundary_derivative_eq_deriv _ hy]
      exact (hh.differentiableAt (by norm_num)).hasDerivAt
    have hs : HasDerivAt (fun t : ℝ => (1/16:ℝ)*t) (1/16:ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (1/16:ℝ)
    simpa [g,dg,Function.comp_def,mul_comm] using hd0.comp x hs
  obtain ⟨Q,ha11,ha12,ha22,hb1Q,hb2Q,hcQ,hβ1,hβ2,hsol,hgradQ,hhessQ,hsrc,hdata,hdataD,hctrl⟩ :=
    costaGTTwiceQuarter_assemble_zeroLowerOrder_problem K P B H hP V J ⟨A,hJ⟩ F _ hF g dg _ hg hdg heq hrobin
  refine ⟨Q,ha11,ha12,ha22,hb1Q,hb2Q,hcQ,hβ1,hβ2,hsol,?_,?_,hsrc,hdata,hdataD,hctrl⟩
  · simpa [d,hgradQ] using hgrad
  · simpa [d,hhessQ] using hhess

end SteklovLean.Costa
