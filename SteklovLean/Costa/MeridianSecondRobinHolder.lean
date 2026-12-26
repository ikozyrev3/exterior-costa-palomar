module

public import SteklovLean.Costa.MeridianDifferentiatedRobinHolder
public import SteklovLean.Costa.MeridianSecondRobinFromC3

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

/-- A finite supremum and Hölder bound on the standard boundary segment. -/
def CostaGTBoundaryFiniteHolder (α : ℝ≥0) (f : ℝ → ℝ) : Prop :=
  ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ costaGTRealHolderBound costaGTBoundaryInterval α M L f

theorem costaGTBoundaryFiniteHolder_of_holderOnWith
    (α C : ℝ≥0) (hα : 0 < α) (f : ℝ → ℝ)
    (hf : HolderOnWith C α f costaGTBoundaryInterval) : CostaGTBoundaryFiniteHolder α f := by
  have hcompact : IsCompact costaGTBoundaryInterval := isCompact_Icc
  obtain ⟨M,hM⟩ := hcompact.exists_bound_of_continuousOn (hf.continuousOn hα)
  refine ⟨max M 0,C,le_max_right _ _,NNReal.coe_nonneg _,?_,?_⟩
  · intro x hx
    exact (hM x hx).trans (le_max_left _ _)
  · intro x hx y hy
    exact hf.dist_le hx hy

theorem costaGTBoundaryFiniteHolder_add {α : ℝ≥0} {f g : ℝ → ℝ}
    (hf : CostaGTBoundaryFiniteHolder α f) (hg : CostaGTBoundaryFiniteHolder α g) :
    CostaGTBoundaryFiniteHolder α (fun x => f x+g x) := by
  obtain ⟨M,L,hM,hL,hf⟩ := hf
  obtain ⟨N,T,hN,hT,hg⟩ := hg
  exact ⟨M+N,L+T,add_nonneg hM hN,add_nonneg hL hT,costaGTRealHolderBound_add hf hg⟩

theorem costaGTBoundaryFiniteHolder_sub {α : ℝ≥0} {f g : ℝ → ℝ}
    (hf : CostaGTBoundaryFiniteHolder α f) (hg : CostaGTBoundaryFiniteHolder α g) :
    CostaGTBoundaryFiniteHolder α (fun x => f x-g x) := by
  obtain ⟨M,L,hM,hL,hf⟩ := hf
  obtain ⟨N,T,hN,hT,hg⟩ := hg
  exact ⟨M+N,L+T,add_nonneg hM hN,add_nonneg hL hT,costaGTRealHolderBound_sub hf hg⟩

theorem costaGTBoundaryFiniteHolder_mul {α : ℝ≥0} {f g : ℝ → ℝ}
    (hf : CostaGTBoundaryFiniteHolder α f) (hg : CostaGTBoundaryFiniteHolder α g) :
    CostaGTBoundaryFiniteHolder α (fun x => f x*g x) := by
  obtain ⟨M,L,hM,hL,hf⟩ := hf
  obtain ⟨N,T,hN,hT,hg⟩ := hg
  exact ⟨M*N,M*T+N*L,mul_nonneg hM hN,add_nonneg (mul_nonneg hM hT) (mul_nonneg hN hL),
    costaGTRealHolderBound_mul hM hN hf hg⟩

theorem costaGTBoundaryFiniteHolder_oneSixteenth
    (α : ℝ≥0) (f : ℝ → ℝ)
    (hf : ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      costaGTRealHolderBound (Icc (-(1/128:ℝ)) (1/128)) α M L f) :
    CostaGTBoundaryFiniteHolder α (fun x => f ((1/16:ℝ)*x)) := by
  obtain ⟨M,L,hM,hL,hf⟩ := hf
  exact ⟨M,L,hM,hL,costaGTBoundary_oneSixteenth_realHolder α M L α.coe_nonneg hL f hf⟩

/-- Reading any fixed pair from a Hölder third-jet trace remains Hölder after
quarter dilation to the standard boundary segment. -/
theorem costaGTBoundaryFiniteHolder_thirdTrace
    (α A : ℝ≥0) (hα : 0 < α)
    (T : CostaGTPlane → (CostaGTPlane [×2]→L[ℝ] ℝ))
    (hT : HolderOnWith A α T costaGTQuarterHalfSquare) (a b : CostaGTPlane) :
    CostaGTBoundaryFiniteHolder α (fun x =>
      T (costaGTSpatialDilation (1/4) (x,0)) ![a,b]) := by
  let q : ℝ → CostaGTPlane := fun x => costaGTSpatialDilation (1/4) (x,0)
  have hmap : MapsTo q costaGTBoundaryInterval costaGTQuarterHalfSquare := by
    intro x hx
    apply costaGTQuarterDilation_outer_to_quarter
    exact ⟨hx,by norm_num [costaGTOuterHalfSquare]⟩
  have hdist (x y : ℝ) : dist (q x) (q y) ≤ dist x y := by
    change dist ((1/4:ℝ) • ((x,0):CostaGTPlane)) ((1/4:ℝ) • ((y,0):CostaGTPlane)) ≤ _
    rw [dist_smul₀]
    simp only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/4),Prod.dist_eq,dist_self]
    rw [max_eq_left dist_nonneg]
    nlinarith [dist_nonneg (x := x) (y := y)]
  have hTq : HolderOnWith A α (fun x => T (q x)) costaGTBoundaryInterval := by
    have hh := costaHolderOnWith_of_dist_bound costaGTBoundaryInterval α (A:ℝ) (fun x => T (q x)) (by
      intro x hx y hy
      have hp := Real.rpow_le_rpow dist_nonneg (hdist x y) α.coe_nonneg
      exact (hT.dist_le (hmap hx) (hmap hy)).trans (mul_le_mul_of_nonneg_left hp A.coe_nonneg))
    simpa using hh
  let E := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ ![a,b]
  have hE : LipschitzOnWith ‖E‖₊ E Set.univ := E.lipschitzWith.lipschitzOnWith
  have hholder := hE.holderOnWith.comp hTq (by intro x hx; trivial)
  apply costaGTBoundaryFiniteHolder_of_holderOnWith α (‖E‖₊*A) hα
  simpa [E,q,Function.comp_def] using hholder


/-- A locally C¹ function on the inner segment pulls back to a finite
Hölder field on the standard segment. -/
theorem costaGTBoundaryFiniteHolder_oneSixteenth_of_smooth
    (α : ℝ≥0) (hα : α ≤ 1) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Icc (-(1/128:ℝ)) (1/128), ContDiffAt ℝ 1 f x) :
    CostaGTBoundaryFiniteHolder α (fun x => f ((1/16:ℝ)*x)) :=
  costaGTBoundaryFiniteHolder_oneSixteenth α f (costaGTBoundary_small_smooth_holder α hα f hf)

/-- Under the true C³,α height and smooth boundary coefficients, the
already twice-scaled Robin derivative has a Hölder derivative on the closed
inner segment. -/
theorem costaGTTwiceScaledRobinDerivative_C1Holder_of_C3Holder
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (B H : ℝ≥0) (hP : CostaGTBoundaryVectorFirstOrderControls K P B H)
    (hβ : ∀ x ∈ costaGTBoundaryInterval,
      ContDiffAt ℝ ∞ P.beta1 x ∧ ContDiffAt ℝ ∞ P.beta2 x)
    (hd : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ P.boundaryDerivative x)
    (C : ℝ≥0)
    (hf : ContDiffOn ℝ 3 (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hthird : HolderOnWith C K.alpha
      (iteratedFDerivWithin ℝ 3 (fun q => P.solution (costaGTSpatialDilation (1/4) q))
        costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) :
    let g := fun t : ℝ => (1/64:ℝ) * deriv (costaGTTangentialRobinData K P) ((1/16:ℝ)*t)
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      (∀ x ∈ Icc (-(1/128:ℝ)) (1/128), DifferentiableAt ℝ g x) ∧
      costaGTRealHolderBound (Icc (-(1/128:ℝ)) (1/128)) K.alpha M L (deriv g) := by
  intro g
  have htrace0 := costaGTTwiceScaledRobinDerivative_hasDerivAt_of_C3Holder K P hβ hd C hf hthird
  obtain ⟨A,T,hT,hder⟩ := htrace0
  have hsub : Icc (-(1/128:ℝ)) (1/128) ⊆ costaGTBoundaryInterval := by
    intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hβ1 (x : ℝ) (hx : x ∈ Icc (-(1/128:ℝ)) (1/128)) : ContDiffAt ℝ ∞ P.beta1 x :=
    (hβ x (hsub hx)).1
  have hβ2 (x : ℝ) (hx : x ∈ Icc (-(1/128:ℝ)) (1/128)) : ContDiffAt ℝ ∞ P.beta2 x :=
    (hβ x (hsub hx)).2
  have hd0 (x : ℝ) (hx : x ∈ Icc (-(1/128:ℝ)) (1/128)) : ContDiffAt ℝ ∞ P.boundaryDerivative x :=
    hd x (hsub hx)
  have hαle : K.alpha ≤ 1 := K.alpha_lt_one.le
  have hb11 : CostaGTBoundaryFiniteHolder K.alpha (fun x => deriv P.beta1 ((1/16:ℝ)*x)) :=
    costaGTBoundaryFiniteHolder_oneSixteenth_of_smooth K.alpha hαle _ (by
      intro x hx; exact (hβ1 x hx).derivWithin (m := 1) (by simp))
  have hb12 : CostaGTBoundaryFiniteHolder K.alpha (fun x => deriv (deriv P.beta1) ((1/16:ℝ)*x)) :=
    costaGTBoundaryFiniteHolder_oneSixteenth_of_smooth K.alpha hαle _ (by
      intro x hx; exact ((hβ1 x hx).derivWithin (m := 2) (by simp)).derivWithin (m := 1) (by norm_num))
  have hb13 : CostaGTBoundaryFiniteHolder K.alpha (fun x => deriv (deriv (deriv P.beta1)) ((1/16:ℝ)*x)) :=
    costaGTBoundaryFiniteHolder_oneSixteenth_of_smooth K.alpha hαle _ (by
      intro x hx; exact (((hβ1 x hx).derivWithin (m := 3) (by simp)).derivWithin (m := 2) (by norm_num)).derivWithin (m := 1) (by norm_num))
  have hb21 : CostaGTBoundaryFiniteHolder K.alpha (fun x => deriv P.beta2 ((1/16:ℝ)*x)) :=
    costaGTBoundaryFiniteHolder_oneSixteenth_of_smooth K.alpha hαle _ (by
      intro x hx; exact (hβ2 x hx).derivWithin (m := 1) (by simp))
  have hb22 : CostaGTBoundaryFiniteHolder K.alpha (fun x => deriv (deriv P.beta2) ((1/16:ℝ)*x)) :=
    costaGTBoundaryFiniteHolder_oneSixteenth_of_smooth K.alpha hαle _ (by
      intro x hx; exact ((hβ2 x hx).derivWithin (m := 2) (by simp)).derivWithin (m := 1) (by norm_num))
  have hb23 : CostaGTBoundaryFiniteHolder K.alpha (fun x => deriv (deriv (deriv P.beta2)) ((1/16:ℝ)*x)) :=
    costaGTBoundaryFiniteHolder_oneSixteenth_of_smooth K.alpha hαle _ (by
      intro x hx; exact (((hβ2 x hx).derivWithin (m := 3) (by simp)).derivWithin (m := 2) (by norm_num)).derivWithin (m := 1) (by norm_num))
  have hd2 : CostaGTBoundaryFiniteHolder K.alpha (fun x => deriv (deriv P.boundaryDerivative) ((1/16:ℝ)*x)) :=
    costaGTBoundaryFiniteHolder_oneSixteenth_of_smooth K.alpha hαle _ (by
      intro x hx; exact ((hd0 x hx).derivWithin (m := 2) (by simp)).derivWithin (m := 1) (by norm_num))
  have hjets0 := costaGTQuarter_boundary_shifted_jet_bounds_schauder_corrected O K P B H hP
  obtain ⟨N,LN,hN,hLN,hjets⟩ := hjets0
  have hg1 : CostaGTBoundaryFiniteHolder K.alpha (fun x => P.solutionGradient (((1/16:ℝ)*x),0) (1,0)) := by
    apply costaGTBoundaryFiniteHolder_oneSixteenth K.alpha (fun y => P.solutionGradient (y,0) (1,0))
    refine ⟨N,LN,hN,hLN,?_⟩
    simpa only [add_zero] using hjets 0 (by norm_num) (fun x => P.solutionGradient (x+0,0) (1,0)) (by simp)
  have hg2 : CostaGTBoundaryFiniteHolder K.alpha (fun x => P.solutionGradient (((1/16:ℝ)*x),0) (0,1)) := by
    apply costaGTBoundaryFiniteHolder_oneSixteenth K.alpha (fun y => P.solutionGradient (y,0) (0,1))
    refine ⟨N,LN,hN,hLN,?_⟩
    simpa only [add_zero] using hjets 0 (by norm_num) (fun x => P.solutionGradient (x+0,0) (0,1)) (by simp)
  have hh1 : CostaGTBoundaryFiniteHolder K.alpha (fun x => P.solutionHessian (((1/16:ℝ)*x),0) ![(1,0),(1,0)]) := by
    apply costaGTBoundaryFiniteHolder_oneSixteenth K.alpha (fun y => P.solutionHessian (y,0) ![(1,0),(1,0)])
    refine ⟨N,LN,hN,hLN,?_⟩
    simpa only [add_zero] using hjets 0 (by norm_num) (fun x => P.solutionHessian (x+0,0) ![(1,0),(1,0)]) (by simp)
  have hh2 : CostaGTBoundaryFiniteHolder K.alpha (fun x => P.solutionHessian (((1/16:ℝ)*x),0) ![(1,0),(0,1)]) := by
    apply costaGTBoundaryFiniteHolder_oneSixteenth K.alpha (fun y => P.solutionHessian (y,0) ![(1,0),(0,1)])
    refine ⟨N,LN,hN,hLN,?_⟩
    simpa only [add_zero] using hjets 0 (by norm_num) (fun x => P.solutionHessian (x+0,0) ![(1,0),(0,1)]) (by simp)
  have ht1 := costaGTBoundaryFiniteHolder_thirdTrace K.alpha A K.alpha_pos T hT (1,0) (1,0)
  have ht2 := costaGTBoundaryFiniteHolder_thirdTrace K.alpha A K.alpha_pos T hT (1,0) (0,1)
  have hsum1 := costaGTBoundaryFiniteHolder_add (costaGTBoundaryFiniteHolder_mul hb13 hg1)
    (costaGTBoundaryFiniteHolder_mul hb12 hh1)
  have hsum2 := costaGTBoundaryFiniteHolder_add (costaGTBoundaryFiniteHolder_mul hb12 hh1)
    (costaGTBoundaryFiniteHolder_mul hb11 ht1)
  have hsum3 := costaGTBoundaryFiniteHolder_add (costaGTBoundaryFiniteHolder_mul hb23 hg2)
    (costaGTBoundaryFiniteHolder_mul hb22 hh2)
  have hsum4 := costaGTBoundaryFiniteHolder_add (costaGTBoundaryFiniteHolder_mul hb22 hh2)
    (costaGTBoundaryFiniteHolder_mul hb21 ht2)
  have hexpr : CostaGTBoundaryFiniteHolder K.alpha (fun x => costaGTSecondRobinExpression K P
      (T (costaGTSpatialDilation (1/4) (x,0))) ((1/16:ℝ)*x)) := by
    simpa only [costaGTSecondRobinExpression] using
      (costaGTBoundaryFiniteHolder_sub
        (costaGTBoundaryFiniteHolder_sub hd2 (costaGTBoundaryFiniteHolder_add hsum1 hsum2))
        (costaGTBoundaryFiniteHolder_add hsum3 hsum4))
  have hconst : CostaGTBoundaryFiniteHolder K.alpha (fun _ => (1/1024:ℝ)) := by
    refine ⟨1,0,by norm_num,by norm_num,?_⟩
    constructor
    · intro x hx
      norm_num
    · intro x hx y hy
      simp
  have hscaled := costaGTBoundaryFiniteHolder_mul hconst hexpr
  obtain ⟨M,L,hM,hL,hbound⟩ := hscaled
  refine ⟨M,L,hM,hL,?_,?_⟩
  · intro x hx
    exact (hder x hx).differentiableAt
  · constructor
    · intro x hx
      rw [(hder x hx).deriv]
      exact hbound.1 x (hsub hx)
    · intro x hx y hy
      rw [(hder x hx).deriv,(hder y hy).deriv]
      exact hbound.2 x (hsub hx) y (hsub hy)

end SteklovLean.Costa
