module

public import SteklovLean.Costa.BoundaryCorrectedDifferenceData
public import SteklovLean.Costa.BoundaryCorrectedDifferenceSchauder
public import SteklovLean.Costa.BoundaryDifferenceQuarterSource
public import SteklovLean.Costa.BoundaryHessianDerivative
public import SteklovLean.Costa.BoundaryHessianDyadic
public import SteklovLean.Costa.BoundaryHessianDyadicLimit
public import SteklovLean.Costa.BoundaryHessianInteriorSmooth
public import SteklovLean.Costa.BoundaryHessianLimitHolder
public import SteklovLean.Costa.BoundaryQuarterFirstOrderControls
public import SteklovLean.Costa.BoundaryQuarterUniform

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric Filter
open scoped NNReal Topology ContDiff

/-- A planar tangential difference quotient requires only a derivative along
horizontal lines, including on a one-sided boundary. -/
theorem costaGTTangentialDifference_uniform_of_trace
    (f df : CostaGTPlane → ℝ) (S J : Set CostaGTPlane) (M L α h : ℝ) (hh : h ≠ 0)
    (hstrip : ∀ z ∈ S, ∀ t ∈ closedBall (0:ℝ) |h|, z+(t,0) ∈ J)
    (hf : ∀ z ∈ J, HasDerivAt (fun t : ℝ => f (z+(t,0))) (df z) 0)
    (hbound : ∀ z ∈ J, ‖df z‖ ≤ M)
    (hholder : ∀ x ∈ J, ∀ y ∈ J,
      dist (df x) (df y) ≤ L * dist x y ^ α) :
    (∀ z ∈ S, ‖costaGTTangentialDifference h f z‖ ≤ M) ∧
    ∀ x ∈ S, ∀ y ∈ S,
      dist (costaGTTangentialDifference h f x) (costaGTTangentialDifference h f y) ≤ L * dist x y ^ α := by
  have hcurve (z : CostaGTPlane) (hz : z ∈ S) (t : ℝ) (ht : t ∈ closedBall (0:ℝ) |h|) :
      HasDerivAt (fun s : ℝ => f (z+(s,0))) (df (z+(t,0))) t := by
    have hdf : HasDerivAt (fun r : ℝ => f (z+(t,0)+(r,0))) (df (z+(t,0))) (t-t) := by
      simpa using hf (z+(t,0)) (hstrip z hz t ht)
    have hg : HasDerivAt (fun s : ℝ => s-t) 1 t := (hasDerivAt_id t).sub_const t
    have hd := HasDerivAt.comp (h := fun s : ℝ => s-t) t hdf hg
    convert hd using 1
    · funext s
      congr 1
      ext <;> simp <;> ring
    · simp
  have hhabs : |h| ≠ 0 := abs_ne_zero.mpr hh
  constructor
  · intro z hz
    let G : ℝ → ℝ := fun t => f (z+(t,0))
    have hd (t : ℝ) (ht : t ∈ closedBall (0:ℝ) |h|) : DifferentiableAt ℝ G t :=
      (hcurve z hz t ht).differentiableAt
    have hb (t : ℝ) (ht : t ∈ closedBall (0:ℝ) |h|) : ‖deriv G t‖ ≤ M := by
      rw [(hcurve z hz t ht).deriv]
      exact hbound _ (hstrip z hz t ht)
    have hv := (convex_closedBall (0:ℝ) |h|).norm_image_sub_le_of_norm_deriv_le hd hb
      (mem_closedBall_self (abs_nonneg h)) (show h ∈ closedBall (0:ℝ) |h| by simp)
    change ‖h⁻¹ * (f (z+(h,0)) - f z)‖ ≤ M
    rw [norm_mul,Real.norm_eq_abs,abs_inv]
    have he : f (z+(h,0)) - f z = G h - G 0 := by simp [G,Prod.mk_zero_zero]
    rw [he]
    calc
      |h|⁻¹ * ‖G h-G 0‖ ≤ |h|⁻¹ * (M * |h|) :=
        mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hv) (inv_nonneg.mpr (abs_nonneg h))
      _ = M := by field_simp
  · intro x hx y hy
    let G : ℝ → ℝ := fun t => f (x+(t,0)) - f (y+(t,0))
    have hd (t : ℝ) (ht : t ∈ closedBall (0:ℝ) |h|) : DifferentiableAt ℝ G t :=
      ((hcurve x hx t ht).sub (hcurve y hy t ht)).differentiableAt
    have hb (t : ℝ) (ht : t ∈ closedBall (0:ℝ) |h|) : ‖deriv G t‖ ≤ L * dist x y ^ α := by
      have hd' := (hcurve x hx t ht).sub (hcurve y hy t ht)
      have he : deriv G t = df (x+(t,0)) - df (y+(t,0)) := by
        convert hd'.deriv using 1
      rw [he,← dist_eq_norm]
      simpa only [dist_add_right] using hholder (x+(t,0)) (hstrip x hx t ht)
        (y+(t,0)) (hstrip y hy t ht)
    have hv := (convex_closedBall (0:ℝ) |h|).norm_image_sub_le_of_norm_deriv_le hd hb
      (mem_closedBall_self (abs_nonneg h)) (show h ∈ closedBall (0:ℝ) |h| by simp)
    have hid : (f (x+(h,0))-f x) - (f (y+(h,0))-f y) = G h - G 0 := by simp only [G,Prod.mk_zero_zero,add_zero]; ring
    rw [dist_eq_norm]
    change ‖h⁻¹ * (f (x+(h,0))-f x) - h⁻¹ * (f (y+(h,0))-f y)‖ ≤ _
    rw [← mul_sub,hid,norm_mul,Real.norm_eq_abs,abs_inv,← Real.norm_eq_abs]
    calc
      |h|⁻¹ * ‖G h-G 0‖ ≤ |h|⁻¹ * ((L * dist x y ^ α) * |h|) :=
        mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hv) (inv_nonneg.mpr (abs_nonneg h))
      _ = L * dist x y ^ α := by field_simp


/-- A continuous one-sided derivative field on the outer half-square
provides the exact horizontal derivative trace on its closed inner square. -/
theorem costaGTInner_tangentialTrace_of_oneSidedJet
    (f : CostaGTPlane → ℝ) (D : CostaGTPlane → CostaGTPlane →L[ℝ] ℝ)
    (hf : ContinuousOn f costaGTOuterHalfSquare)
    (hD : ContinuousOn D costaGTOuterHalfSquare)
    (hder : ∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt f (D z) z) :
    ∀ z ∈ costaGTInnerHalfSquare,
      HasDerivAt (fun t : ℝ => f (z+(t,0))) (D z (1,0)) 0 := by
  intro z hz
  rcases z with ⟨x,y⟩
  have hx : x ∈ costaGTBoundaryIntervalInterior := by
    change x ∈ interior (Icc (-(1/32:ℝ)) (1/32))
    rw [interior_Icc]
    exact ⟨by have := hz.1.1; linarith, by have := hz.1.2; linarith⟩
  have hy : y ∈ Ioc (-(1/32:ℝ)) 0 := ⟨by have := hz.2.1; linarith,hz.2.2⟩
  have h := costaGTHorizontalSlice_hasDerivAt f D hf hD hder x y hx hy
  have h' : HasDerivAt (fun t => f (t,y)) (D (x,y) (1,0)) (x+0) := by simpa using h
  have ht := HasDerivAt.comp (h := fun t : ℝ => x+t) 0 h'
    ((hasDerivAt_id 0).const_add x)
  simpa [Prod.mk_add_mk,Function.comp_def] using ht

/-- The quarter-square difference estimate using a tangential derivative trace. -/
theorem costaGTQuarter_tangentialDifference_uniform_of_trace
    (f df : CostaGTPlane → ℝ) (M L α h : ℝ) (hh : h ≠ 0) (hs : |h| ≤ 1/256)
    (hf : ∀ z ∈ costaGTInnerHalfSquare, HasDerivAt (fun t : ℝ => f (z+(t,0))) (df z) 0)
    (hbound : ∀ z ∈ costaGTInnerHalfSquare, ‖df z‖ ≤ M)
    (hholder : ∀ x ∈ costaGTInnerHalfSquare, ∀ y ∈ costaGTInnerHalfSquare,
      dist (df x) (df y) ≤ L * dist x y ^ α) :
    (∀ z ∈ costaGTQuarterHalfSquare, ‖costaGTTangentialDifference h f z‖ ≤ M) ∧
    ∀ x ∈ costaGTQuarterHalfSquare, ∀ y ∈ costaGTQuarterHalfSquare,
      dist (costaGTTangentialDifference h f x) (costaGTTangentialDifference h f y) ≤ L * dist x y ^ α := by
  apply costaGTTangentialDifference_uniform_of_trace f df costaGTQuarterHalfSquare
    costaGTInnerHalfSquare M L α h hh ?_ hf hbound hholder
  intro z hz t ht
  have ht' : |t| ≤ |h| := by simpa [mem_closedBall,Real.dist_eq] using ht
  exact costaGTQuarterHalfSquare_shift_subset_inner t (ht'.trans hs) hz

/-- The actual difference-equation forcing inherits explicit uniform bounds
from its seven coefficient quotients and six shifted solution fields. -/
theorem costaGTTangentialDifferenceSource_uniform_of_trace
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (M L N T h : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N) (hh : h ≠ 0) (hs : |h| ≤ 1/256)
    (hc : ∀ f ∈ [P.source,P.a11,P.a12,P.a22,P.b1,P.b2,P.c],
      ∃ df : CostaGTPlane → ℝ,
      (∀ z ∈ costaGTInnerHalfSquare, HasDerivAt (fun t : ℝ => f (z+(t,0))) (df z) 0) ∧
      (∀ z ∈ costaGTInnerHalfSquare, ‖df z‖ ≤ M) ∧
      (∀ x ∈ costaGTInnerHalfSquare, ∀ y ∈ costaGTInnerHalfSquare,
        dist (df x) (df y) ≤ L * dist x y ^ (K.alpha : ℝ)))
    (hj : ∀ f ∈ [
      (fun z => P.solutionHessian (costaGTTangentialShift h z) ![(1,0),(1,0)]),
      (fun z => P.solutionHessian (costaGTTangentialShift h z) ![(1,0),(0,1)] +
        P.solutionHessian (costaGTTangentialShift h z) ![(0,1),(1,0)]),
      (fun z => P.solutionHessian (costaGTTangentialShift h z) ![(0,1),(0,1)]),
      (fun z => P.solutionGradient (costaGTTangentialShift h z) (1,0)),
      (fun z => P.solutionGradient (costaGTTangentialShift h z) (0,1)),
      (fun z => P.solution (costaGTTangentialShift h z))],
      costaGTRealHolderBound costaGTQuarterHalfSquare K.alpha N T f) :
    costaGTRealHolderBound costaGTQuarterHalfSquare K.alpha (M+6*(M*N))
      (L+6*(M*T+N*L)) (costaGTTangentialDifferenceSource K P h) := by
  have hq (f : CostaGTPlane → ℝ) (hf : f ∈ [P.source,P.a11,P.a12,P.a22,P.b1,P.b2,P.c]) :
      costaGTRealHolderBound costaGTQuarterHalfSquare K.alpha M L (costaGTTangentialDifference h f) := by
    rcases hc f hf with ⟨df,hd,hb,ht⟩
    exact costaGTQuarter_tangentialDifference_uniform_of_trace f df M L K.alpha h hh hs hd hb ht
  have q0 := hq P.source (by simp)
  have q1 := hq P.a11 (by simp)
  have q2 := hq P.a12 (by simp)
  have q3 := hq P.a22 (by simp)
  have q4 := hq P.b1 (by simp)
  have q5 := hq P.b2 (by simp)
  have q6 := hq P.c (by simp)
  have j1 := hj (fun z => P.solutionHessian (costaGTTangentialShift h z) ![(1,0),(1,0)]) (by simp)
  have j2 := hj (fun z => P.solutionHessian (costaGTTangentialShift h z) ![(1,0),(0,1)] + P.solutionHessian (costaGTTangentialShift h z) ![(0,1),(1,0)]) (by simp)
  have j3 := hj (fun z => P.solutionHessian (costaGTTangentialShift h z) ![(0,1),(0,1)]) (by simp)
  have j4 := hj (fun z => P.solutionGradient (costaGTTangentialShift h z) (1,0)) (by simp)
  have j5 := hj (fun z => P.solutionGradient (costaGTTangentialShift h z) (0,1)) (by simp)
  have j6 := hj (fun z => P.solution (costaGTTangentialShift h z)) (by simp)
  have h1 := costaGTRealHolderBound_mul hM hN q1 j1
  have h2 := costaGTRealHolderBound_mul hM hN q2 j2
  have h3 := costaGTRealHolderBound_mul hM hN q3 j3
  have h4 := costaGTRealHolderBound_mul hM hN q4 j4
  have h5 := costaGTRealHolderBound_mul hM hN q5 j5
  have h6 := costaGTRealHolderBound_mul hM hN q6 j6
  have he := costaGTRealHolderBound_sub (costaGTRealHolderBound_sub
    (costaGTRealHolderBound_sub (costaGTRealHolderBound_sub
      (costaGTRealHolderBound_sub (costaGTRealHolderBound_sub q0 h1) h2) h3) h4) h5) h6
  convert he using 1 <;> try { ring } <;> rfl

theorem costaGTTangentialDifferenceSource_uniform_schauder_of_trace
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) (K : CostaGTFlatObliqueControls)
    (P : CostaGTFlatObliqueProblem K) (B H : ℝ≥0)
    (hP : CostaGTBoundaryVectorFirstOrderControls K P B H) (M L : ℝ) (hM : 0 ≤ M)
    (hc : ∀ f ∈ [P.source,P.a11,P.a12,P.a22,P.b1,P.b2,P.c],
      ∃ df : CostaGTPlane → ℝ,
      (∀ z ∈ costaGTInnerHalfSquare, HasDerivAt (fun t : ℝ => f (z+(t,0))) (df z) 0) ∧
      (∀ z ∈ costaGTInnerHalfSquare, ‖df z‖ ≤ M) ∧
      (∀ x ∈ costaGTInnerHalfSquare, ∀ y ∈ costaGTInnerHalfSquare,
        dist (df x) (df y) ≤ L * dist x y ^ (K.alpha : ℝ))) :
    ∃ N T : ℝ, 0 ≤ N ∧ 0 ≤ T ∧ ∀ h : ℝ, h ≠ 0 → |h| ≤ 1/256 →
      costaGTRealHolderBound costaGTQuarterHalfSquare K.alpha (M+6*(M*N))
        (L+6*(M*T+N*L)) (costaGTTangentialDifferenceSource K P h) := by
  obtain ⟨N,T,hN,hT,hjets⟩ := costaGTQuarter_shifted_jet_bounds_schauder_corrected O K P B H hP
  exact ⟨N,T,hN,hT,fun h hh hs =>
    costaGTTangentialDifferenceSource_uniform_of_trace K P M L N T h hM hN hh hs hc (by
      intro f hf
      apply hjets h hs f
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf ⊢
      tauto)⟩


theorem costaGTQuarterScaledDifferenceSource_uniform_schauder_of_trace
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) (K : CostaGTFlatObliqueControls)
    (P : CostaGTFlatObliqueProblem K) (B H : ℝ≥0)
    (hP : CostaGTBoundaryVectorFirstOrderControls K P B H) (M L : ℝ) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hc : ∀ f ∈ [P.source,P.a11,P.a12,P.a22,P.b1,P.b2,P.c],
      ∃ df : CostaGTPlane → ℝ,
      (∀ z ∈ costaGTInnerHalfSquare, HasDerivAt (fun t : ℝ => f (z+(t,0))) (df z) 0) ∧
      (∀ z ∈ costaGTInnerHalfSquare, ‖df z‖ ≤ M) ∧
      (∀ x ∈ costaGTInnerHalfSquare, ∀ y ∈ costaGTInnerHalfSquare,
        dist (df x) (df y) ≤ L * dist x y ^ (K.alpha : ℝ))) :
    ∃ N T : ℝ, 0 ≤ N ∧ 0 ≤ T ∧ ∀ h : ℝ, h ≠ 0 → |h| ≤ 1/256 →
      costaGTRealHolderBound costaGTOuterHalfSquare K.alpha (M+6*(M*N))
        (L+6*(M*T+N*L))
        (costaGTScaledSource (1/4) (costaGTTangentialDifferenceSource K P h)) := by
  obtain ⟨N,T,hN,hT,hsource⟩ := costaGTTangentialDifferenceSource_uniform_schauder_of_trace O K P B H hP M L hM hc
  refine ⟨N,T,hN,hT,?_⟩
  intro h hh hs
  apply costaGTQuarterScaledSource_holder K.alpha _ _ (NNReal.coe_nonneg _) (by positivity) (by positivity)
  exact hsource h hh hs

theorem costaGTQuarter_normalized_problem_uniform_schauder_of_trace
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) (K : CostaGTFlatObliqueControls)
    (P : CostaGTFlatObliqueProblem K) (B H : ℝ≥0)
    (hP : CostaGTBoundaryVectorFirstOrderControls K P B H) (MC LC MB LB : ℝ)
    (hMC : 0 ≤ MC) (hLC : 0 ≤ LC) (hMB : 0 ≤ MB) (hLB : 0 ≤ LB)
    (hcoeff : ∀ f ∈ [P.source,P.a11,P.a12,P.a22,P.b1,P.b2,P.c],
      ∃ df : CostaGTPlane → ℝ,
      (∀ z ∈ costaGTInnerHalfSquare, HasDerivAt (fun t : ℝ => f (z+(t,0))) (df z) 0) ∧
      (∀ z ∈ costaGTInnerHalfSquare, ‖df z‖ ≤ MC) ∧
      (∀ x ∈ costaGTInnerHalfSquare, ∀ y ∈ costaGTInnerHalfSquare,
        dist (df x) (df y) ≤ LC * dist x y ^ (K.alpha : ℝ)))
    (hbeta : ∀ b ∈ [P.beta1,P.beta2],
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ b z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ (deriv b) z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv b z‖ ≤ MB) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv (deriv b) z‖ ≤ MB) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv b x) (deriv b y) ≤ LB * dist x y ^ (K.alpha : ℝ)) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv (deriv b) x) (deriv (deriv b) y) ≤ LB * dist x y ^ (K.alpha : ℝ)))
    (hd : (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ P.boundaryDerivative z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv P.boundaryDerivative z‖ ≤ MB) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv P.boundaryDerivative x) (deriv P.boundaryDerivative y) ≤ LB * dist x y ^ (K.alpha : ℝ)))
    : ∃ U F FH G D DH : ℝ≥0, ∀ h : ℝ, h ≠ 0 → |h| ≤ 1/256 →
      ∃ Q : CostaGTFlatObliqueProblem (costaGTQuarterControls K),
        Q.solution = costaGTQuarterRescaledDifferenceValue K P h ∧
        Q.solutionGradient = costaGTQuarterRescaledDifferenceGradient K P h ∧
        Q.solutionHessian = costaGTQuarterRescaledDifferenceHessian K P h ∧
        Q.source = costaGTScaledSource (1/4) (costaGTTangentialDifferenceSource K P h) ∧
        Q.boundaryData = costaGTScaledBoundaryData (1/4) (costaGTTangentialDifferenceBoundarySource K P h) ∧
        Q.solutionSup = U ∧ Q.sourceSup = F ∧ Q.sourceHolder = FH ∧
        Q.boundarySup = G ∧ Q.boundaryDerivativeSup = D ∧ Q.boundaryDerivativeHolder = DH ∧
      Q.beta1 = costaGTScaledBeta1 (1/4) P.beta1 ∧
      Q.beta2 = costaGTScaledBeta2 (1/4) P.beta2 := by
  obtain ⟨U,hU,hvalue⟩ := costaGTQuarterRescaledDifference_uniform_value_gradient K P
  obtain ⟨N,T,hN,hT,hsource⟩ := costaGTQuarterScaledDifferenceSource_uniform_schauder_of_trace O K P B H hP MC LC hMC hLC hcoeff
  obtain ⟨A,NB,TB,hA,hNB,hTB,hboundary⟩ :=
    costaGTQuarterScaledDifferenceBoundary_C1Holder_schauder_corrected O K P B H hP MB LB hMB hLB hbeta hd
  let F : ℝ := MC+6*(MC*N)
  let FH : ℝ := LC+6*(MC*T+N*LC)
  let D : ℝ := MB+4*(MB*NB)
  let DH : ℝ := LB+4*(MB*TB+NB*LB)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hFH : 0 ≤ FH := by dsimp [FH]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hDH : 0 ≤ DH := by dsimp [DH]; positivity
  refine ⟨U.toNNReal,F.toNNReal,FH.toNNReal,A.toNNReal,D.toNNReal,DH.toNNReal,?_⟩
  intro h hh hs
  have hs' : |h| ≤ (1/128:ℝ) := hs.trans (by norm_num)
  have hv : ∀ z ∈ costaGTOuterHalfSquare, ‖costaGTQuarterRescaledDifferenceValue K P h z‖ ≤ (U.toNNReal:ℝ) := by
    intro z hz
    simpa [Real.coe_toNNReal U hU] using (hvalue h hh hs' z hz).1
  have hf : costaGTRealHolderBound costaGTOuterHalfSquare K.alpha (F.toNNReal:ℝ) (FH.toNNReal:ℝ)
      (costaGTScaledSource (1/4) (costaGTTangentialDifferenceSource K P h)) := by
    simpa [Real.coe_toNNReal F hF, Real.coe_toNNReal FH hFH,F,FH] using hsource h hh hs
  obtain ⟨hg,hd'⟩ := hboundary h hh hs
  have hg' : ∀ x ∈ costaGTBoundaryInterval,
      ‖costaGTScaledBoundaryData (1/4) (costaGTTangentialDifferenceBoundarySource K P h) x‖ ≤ (A.toNNReal:ℝ) ∧
      HasDerivAt (costaGTScaledBoundaryData (1/4) (costaGTTangentialDifferenceBoundarySource K P h))
        ((1/4:ℝ)*costaGTTangentialDifferenceBoundaryDerivative K P h ((1/4:ℝ)*x)) x := by
    simpa [Real.coe_toNNReal A hA] using hg
  have hd'' : costaGTRealHolderBound costaGTBoundaryInterval K.alpha (D.toNNReal:ℝ) (DH.toNNReal:ℝ)
      (fun x => (1/4:ℝ)*costaGTTangentialDifferenceBoundaryDerivative K P h ((1/4:ℝ)*x)) := by
    simpa [Real.coe_toNNReal D hD,Real.coe_toNNReal DH hDH,D,DH] using hd'
  exact costaGTQuarter_normalized_problem_of_bounds_corrected K P h hs' U.toNNReal F.toNNReal FH.toNNReal
    A.toNNReal D.toNNReal DH.toNNReal hv hf hg' hd''

/-- Applying the oblique Schauder estimate to the whole normalized quotient
family gives one step-independent Hessian supremum and Hölder constant. -/

theorem costaGTQuarter_normalized_difference_hessian_schauder_of_trace
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) (K : CostaGTFlatObliqueControls)
    (P : CostaGTFlatObliqueProblem K) (B H : ℝ≥0)
    (hP : CostaGTBoundaryVectorFirstOrderControls K P B H) (MC LC MB LB : ℝ)
    (hMC : 0 ≤ MC) (hLC : 0 ≤ LC) (hMB : 0 ≤ MB) (hLB : 0 ≤ LB)
    (hcoeff : ∀ f ∈ [P.source,P.a11,P.a12,P.a22,P.b1,P.b2,P.c],
      ∃ df : CostaGTPlane → ℝ,
      (∀ z ∈ costaGTInnerHalfSquare, HasDerivAt (fun t : ℝ => f (z+(t,0))) (df z) 0) ∧
      (∀ z ∈ costaGTInnerHalfSquare, ‖df z‖ ≤ MC) ∧
      (∀ x ∈ costaGTInnerHalfSquare, ∀ y ∈ costaGTInnerHalfSquare,
        dist (df x) (df y) ≤ LC * dist x y ^ (K.alpha : ℝ)))
    (hbeta : ∀ b ∈ [P.beta1,P.beta2],
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ b z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ (deriv b) z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv b z‖ ≤ MB) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv (deriv b) z‖ ≤ MB) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv b x) (deriv b y) ≤ LB * dist x y ^ (K.alpha : ℝ)) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv (deriv b) x) (deriv (deriv b) y) ≤ LB * dist x y ^ (K.alpha : ℝ)))
    (hd : (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ P.boundaryDerivative z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv P.boundaryDerivative z‖ ≤ MB) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv P.boundaryDerivative x) (deriv P.boundaryDerivative y) ≤ LB * dist x y ^ (K.alpha : ℝ)))
    : ∃ C : ℝ≥0, ∀ h : ℝ, h ≠ 0 → |h| ≤ 1/256 →
      (∀ z ∈ costaGTInnerHalfSquare, ‖costaGTQuarterRescaledDifferenceHessian K P h z‖ ≤ (C:ℝ)) ∧
      HolderOnWith C K.alpha (costaGTQuarterRescaledDifferenceHessian K P h) costaGTInnerHalfSquare := by
  obtain ⟨U,F,FH,G,D,DH,hproblems⟩ :=
    costaGTQuarter_normalized_problem_uniform_schauder_of_trace O K P B H hP MC LC MB LB hMC hLC hMB hLB hcoeff hbeta hd
  obtain ⟨C,hC,hestimate⟩ := O.apply (costaGTQuarterControls K) B H
  refine ⟨C*(U+F+FH+G+D+DH),?_⟩
  intro h hh hs
  obtain ⟨Q,hv,hgrad,hhess,hsource,hdata,hU,hF,hFH,hG,hD,hDH,hβ1,hβ2⟩ := hproblems h hh hs
  have he := hestimate Q (costaGTQuarter_boundary_firstOrderControls K P Q B H hP hβ1 hβ2)
  rw [costaGTFlatObliqueConclusion] at he
  rw [hU,hF,hFH,hG,hD,hDH,hhess] at he
  exact ⟨fun z hz => (he.1 z hz).2.2,he.2⟩


theorem costaGTQuarter_original_hessian_differences_schauder_of_trace
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) (K : CostaGTFlatObliqueControls)
    (P : CostaGTFlatObliqueProblem K) (B H : ℝ≥0)
    (hP : CostaGTBoundaryVectorFirstOrderControls K P B H) (MC LC MB LB : ℝ)
    (hMC : 0 ≤ MC) (hLC : 0 ≤ LC) (hMB : 0 ≤ MB) (hLB : 0 ≤ LB)
    (hcoeff : ∀ f ∈ [P.source,P.a11,P.a12,P.a22,P.b1,P.b2,P.c],
      ∃ df : CostaGTPlane → ℝ,
      (∀ z ∈ costaGTInnerHalfSquare, HasDerivAt (fun t : ℝ => f (z+(t,0))) (df z) 0) ∧
      (∀ z ∈ costaGTInnerHalfSquare, ‖df z‖ ≤ MC) ∧
      (∀ x ∈ costaGTInnerHalfSquare, ∀ y ∈ costaGTInnerHalfSquare,
        dist (df x) (df y) ≤ LC * dist x y ^ (K.alpha : ℝ)))
    (hbeta : ∀ b ∈ [P.beta1,P.beta2],
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ b z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ (deriv b) z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv b z‖ ≤ MB) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv (deriv b) z‖ ≤ MB) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv b x) (deriv b y) ≤ LB * dist x y ^ (K.alpha : ℝ)) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv (deriv b) x) (deriv (deriv b) y) ≤ LB * dist x y ^ (K.alpha : ℝ)))
    (hd : (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ P.boundaryDerivative z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv P.boundaryDerivative z‖ ≤ MB) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv P.boundaryDerivative x) (deriv P.boundaryDerivative y) ≤ LB * dist x y ^ (K.alpha : ℝ)))
    : ∃ C : ℝ≥0, ∀ h : ℝ, h ≠ 0 → |h| ≤ 1/256 →
      (∀ z ∈ costaGTInnerHalfSquare,
        ‖costaGTTangentialDifferenceHessian h P.solutionHessian (costaGTSpatialDilation (1/4) z)‖ ≤ (C:ℝ)) ∧
      HolderOnWith C K.alpha
        (fun z => costaGTTangentialDifferenceHessian h P.solutionHessian (costaGTSpatialDilation (1/4) z))
        costaGTInnerHalfSquare := by
  obtain ⟨C,hbound⟩ := costaGTQuarter_normalized_difference_hessian_schauder_of_trace O K P B H hP MC LC MB LB hMC hLC hMB hLB hcoeff hbeta hd
  refine ⟨16*C,?_⟩
  intro h hh hs
  obtain ⟨hn,hholder⟩ := hbound h hh hs
  constructor
  · intro z hz
    have he := hn z hz
    change ‖(1/4:ℝ)^2 • costaGTTangentialDifferenceHessian h P.solutionHessian (costaGTSpatialDilation (1/4) z)‖ ≤ (C:ℝ) at he
    rw [norm_smul] at he
    norm_num at he
    push_cast
    nlinarith
  · have he := costaHolderOnWith_of_dist_bound costaGTInnerHalfSquare K.alpha (16*(C:ℝ))
      (fun z => costaGTTangentialDifferenceHessian h P.solutionHessian (costaGTSpatialDilation (1/4) z)) (by
        intro x hx y hy
        have hb := hholder.dist_le hx hy
        have hdil : dist (costaGTQuarterRescaledDifferenceHessian K P h x)
            (costaGTQuarterRescaledDifferenceHessian K P h y) =
            (1/16:ℝ) * dist
              (costaGTTangentialDifferenceHessian h P.solutionHessian (costaGTSpatialDilation (1/4) x))
              (costaGTTangentialDifferenceHessian h P.solutionHessian (costaGTSpatialDilation (1/4) y)) := by
          change dist ((1/4:ℝ)^2 • costaGTTangentialDifferenceHessian h P.solutionHessian (costaGTSpatialDilation (1/4) x))
            ((1/4:ℝ)^2 • costaGTTangentialDifferenceHessian h P.solutionHessian (costaGTSpatialDilation (1/4) y)) = _
          have ht := dist_smul₀ ((1/4:ℝ)^2)
            (costaGTTangentialDifferenceHessian h P.solutionHessian (costaGTSpatialDilation (1/4) x))
            (costaGTTangentialDifferenceHessian h P.solutionHessian (costaGTSpatialDilation (1/4) y))
          norm_num at ht ⊢
          exact ht
        rw [hdil] at hb
        nlinarith)
    have heq : (16*(C:ℝ)).toNNReal = 16*C := by
      apply NNReal.eq
      simp
    simpa only [heq] using he


theorem costaGTHessianDifference_dyadic_schauder_of_trace
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) (K : CostaGTFlatObliqueControls)
    (P : CostaGTFlatObliqueProblem K) (B H : ℝ≥0)
    (hP : CostaGTBoundaryVectorFirstOrderControls K P B H) (MC LC MB LB : ℝ)
    (hMC : 0 ≤ MC) (hLC : 0 ≤ LC) (hMB : 0 ≤ MB) (hLB : 0 ≤ LB)
    (hcoeff : ∀ f ∈ [P.source,P.a11,P.a12,P.a22,P.b1,P.b2,P.c],
      ∃ df : CostaGTPlane → ℝ,
      (∀ z ∈ costaGTInnerHalfSquare, HasDerivAt (fun t : ℝ => f (z+(t,0))) (df z) 0) ∧
      (∀ z ∈ costaGTInnerHalfSquare, ‖df z‖ ≤ MC) ∧
      (∀ x ∈ costaGTInnerHalfSquare, ∀ y ∈ costaGTInnerHalfSquare,
        dist (df x) (df y) ≤ LC * dist x y ^ (K.alpha : ℝ)))
    (hbeta : ∀ b ∈ [P.beta1,P.beta2],
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ b z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ (deriv b) z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv b z‖ ≤ MB) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv (deriv b) z‖ ≤ MB) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv b x) (deriv b y) ≤ LB * dist x y ^ (K.alpha : ℝ)) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv (deriv b) x) (deriv (deriv b) y) ≤ LB * dist x y ^ (K.alpha : ℝ)))
    (hd : (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ P.boundaryDerivative z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv P.boundaryDerivative z‖ ≤ MB) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv P.boundaryDerivative x) (deriv P.boundaryDerivative y) ≤ LB * dist x y ^ (K.alpha : ℝ)))
    : ∃ C : ℝ≥0, ∀ h : ℝ, h ≠ 0 → |h| ≤ 1/256 →
      ∀ z ∈ costaGTQuarterHalfSquare,
        ‖costaGTTangentialDifferenceHessian h P.solutionHessian (costaGTSpatialDilation (1/4) z) -
          costaGTTangentialDifferenceHessian (h/2) P.solutionHessian (costaGTSpatialDilation (1/4) z)‖ ≤
          (C:ℝ) * |2*h| ^ (K.alpha:ℝ) := by
  obtain ⟨C,hbound⟩ := costaGTQuarter_original_hessian_differences_schauder_of_trace O K P B H hP MC LC MB LB hMC hLC hMB hLB hcoeff hbeta hd
  refine ⟨C,?_⟩
  intro h hh hs
  have hn : h/2 ≠ 0 := div_ne_zero hh (by norm_num)
  have hs' : |h/2| ≤ (1/256:ℝ) := by
    rw [abs_div]
    norm_num
    nlinarith [abs_nonneg h]
  exact costaGTHessianDifference_dyadic_holder P.solutionHessian K.alpha C h hh hs (hbound (h/2) hn hs').2


theorem costaGTHessianDifference_dyadic_converges_schauder_of_trace
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) (K : CostaGTFlatObliqueControls)
    (P : CostaGTFlatObliqueProblem K) (B H : ℝ≥0)
    (hP : CostaGTBoundaryVectorFirstOrderControls K P B H) (MC LC MB LB : ℝ)
    (hMC : 0 ≤ MC) (hLC : 0 ≤ LC) (hMB : 0 ≤ MB) (hLB : 0 ≤ LB)
    (hcoeff : ∀ f ∈ [P.source,P.a11,P.a12,P.a22,P.b1,P.b2,P.c],
      ∃ df : CostaGTPlane → ℝ,
      (∀ z ∈ costaGTInnerHalfSquare, HasDerivAt (fun t : ℝ => f (z+(t,0))) (df z) 0) ∧
      (∀ z ∈ costaGTInnerHalfSquare, ‖df z‖ ≤ MC) ∧
      (∀ x ∈ costaGTInnerHalfSquare, ∀ y ∈ costaGTInnerHalfSquare,
        dist (df x) (df y) ≤ LC * dist x y ^ (K.alpha : ℝ)))
    (hbeta : ∀ b ∈ [P.beta1,P.beta2],
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ b z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ (deriv b) z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv b z‖ ≤ MB) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv (deriv b) z‖ ≤ MB) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv b x) (deriv b y) ≤ LB * dist x y ^ (K.alpha : ℝ)) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv (deriv b) x) (deriv (deriv b) y) ≤ LB * dist x y ^ (K.alpha : ℝ)))
    (hd : (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ P.boundaryDerivative z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv P.boundaryDerivative z‖ ≤ MB) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv P.boundaryDerivative x) (deriv P.boundaryDerivative y) ≤ LB * dist x y ^ (K.alpha : ℝ)))
    : ∀ h₀ : ℝ, h₀ ≠ 0 → |h₀| ≤ 1/256 → ∀ z ∈ costaGTQuarterHalfSquare,
      ∃ T : CostaGTPlane [×2]→L[ℝ] ℝ,
        Tendsto (fun n : ℕ => costaGTTangentialDifferenceHessian (h₀ * (1/2:ℝ)^n) P.solutionHessian
          (costaGTSpatialDilation (1/4) z)) atTop (𝓝 T) := by
  obtain ⟨C,hbound⟩ := costaGTHessianDifference_dyadic_schauder_of_trace O K P B H hP MC LC MB LB hMC hLC hMB hLB hcoeff hbeta hd
  intro h₀ h₀ne h₀small
  exact costaGTHessianDifference_dyadic_converges P.solutionHessian K.alpha C K.alpha_pos h₀ h₀ne h₀small hbound


theorem costaGTHessianDifference_dyadic_limit_holder_schauder_of_trace
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) (K : CostaGTFlatObliqueControls)
    (P : CostaGTFlatObliqueProblem K) (B H : ℝ≥0)
    (hP : CostaGTBoundaryVectorFirstOrderControls K P B H) (MC LC MB LB : ℝ)
    (hMC : 0 ≤ MC) (hLC : 0 ≤ LC) (hMB : 0 ≤ MB) (hLB : 0 ≤ LB)
    (hcoeff : ∀ f ∈ [P.source,P.a11,P.a12,P.a22,P.b1,P.b2,P.c],
      ∃ df : CostaGTPlane → ℝ,
      (∀ z ∈ costaGTInnerHalfSquare, HasDerivAt (fun t : ℝ => f (z+(t,0))) (df z) 0) ∧
      (∀ z ∈ costaGTInnerHalfSquare, ‖df z‖ ≤ MC) ∧
      (∀ x ∈ costaGTInnerHalfSquare, ∀ y ∈ costaGTInnerHalfSquare,
        dist (df x) (df y) ≤ LC * dist x y ^ (K.alpha : ℝ)))
    (hbeta : ∀ b ∈ [P.beta1,P.beta2],
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ b z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ (deriv b) z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv b z‖ ≤ MB) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv (deriv b) z‖ ≤ MB) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv b x) (deriv b y) ≤ LB * dist x y ^ (K.alpha : ℝ)) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv (deriv b) x) (deriv (deriv b) y) ≤ LB * dist x y ^ (K.alpha : ℝ)))
    (hd : (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ P.boundaryDerivative z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv P.boundaryDerivative z‖ ≤ MB) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv P.boundaryDerivative x) (deriv P.boundaryDerivative y) ≤ LB * dist x y ^ (K.alpha : ℝ)))
    : ∃ C : ℝ≥0, ∀ h₀ : ℝ, h₀ ≠ 0 → |h₀| ≤ 1/256 →
      ∃ T : CostaGTPlane → (CostaGTPlane [×2]→L[ℝ] ℝ),
        (∀ z ∈ costaGTQuarterHalfSquare,
          Tendsto (fun n : ℕ => costaGTTangentialDifferenceHessian (h₀ * (1/2:ℝ)^n) P.solutionHessian
            (costaGTSpatialDilation (1/4) z)) atTop (𝓝 (T z))) ∧
        HolderOnWith C K.alpha T costaGTQuarterHalfSquare := by
  obtain ⟨C,hbounds⟩ := costaGTQuarter_original_hessian_differences_schauder_of_trace O K P B H hP MC LC MB LB hMC hLC hMB hLB hcoeff hbeta hd
  have hlimits := costaGTHessianDifference_dyadic_converges_schauder_of_trace O K P B H hP MC LC MB LB hMC hLC hMB hLB hcoeff hbeta hd
  refine ⟨C,?_⟩
  intro h₀ h₀ne h₀small
  apply costaHolderOnWith_pointwise_limit costaGTQuarterHalfSquare K.alpha C
    (fun n z => costaGTTangentialDifferenceHessian (h₀ * (1/2:ℝ)^n) P.solutionHessian
      (costaGTSpatialDilation (1/4) z))
  · intro n
    have hn : h₀ * (1/2:ℝ)^n ≠ 0 := mul_ne_zero h₀ne (pow_ne_zero n (by norm_num))
    have hs : |h₀ * (1/2:ℝ)^n| ≤ (1/256:ℝ) := by
      have hp : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hp0 : 0 ≤ (1/2:ℝ)^n := pow_nonneg (by norm_num) _
      rw [abs_mul,abs_of_nonneg hp0]
      nlinarith [abs_nonneg h₀]
    exact ((hbounds _ hn hs).2).mono costaGTQuarterHalfSquare_subset_inner
  · exact hlimits h₀ h₀ne h₀small


theorem costaGTHessianDifference_derivative_schauder_of_trace
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) (K : CostaGTFlatObliqueControls)
    (P : CostaGTFlatObliqueProblem K) (B H : ℝ≥0)
    (hP : CostaGTBoundaryVectorFirstOrderControls K P B H) (MC LC MB LB : ℝ)
    (hMC : 0 ≤ MC) (hLC : 0 ≤ LC) (hMB : 0 ≤ MB) (hLB : 0 ≤ LB)
    (hcoeff : ∀ f ∈ [P.source,P.a11,P.a12,P.a22,P.b1,P.b2,P.c],
      ∃ df : CostaGTPlane → ℝ,
      (∀ z ∈ costaGTInnerHalfSquare, HasDerivAt (fun t : ℝ => f (z+(t,0))) (df z) 0) ∧
      (∀ z ∈ costaGTInnerHalfSquare, ‖df z‖ ≤ MC) ∧
      (∀ x ∈ costaGTInnerHalfSquare, ∀ y ∈ costaGTInnerHalfSquare,
        dist (df x) (df y) ≤ LC * dist x y ^ (K.alpha : ℝ)))
    (hbeta : ∀ b ∈ [P.beta1,P.beta2],
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ b z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ (deriv b) z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv b z‖ ≤ MB) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv (deriv b) z‖ ≤ MB) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv b x) (deriv b y) ≤ LB * dist x y ^ (K.alpha : ℝ)) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv (deriv b) x) (deriv (deriv b) y) ≤ LB * dist x y ^ (K.alpha : ℝ)))
    (hd : (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ P.boundaryDerivative z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv P.boundaryDerivative z‖ ≤ MB) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv P.boundaryDerivative x) (deriv P.boundaryDerivative y) ≤ LB * dist x y ^ (K.alpha : ℝ)))
    (hreg : ∀ z ∈ interior costaGTQuarterHalfSquare,
      DifferentiableAt ℝ P.solutionHessian (costaGTSpatialDilation (1/4) z)) :
    ∃ A : ℝ≥0, ∃ T : CostaGTPlane → (CostaGTPlane [×2]→L[ℝ] ℝ),
      HolderOnWith A K.alpha T costaGTQuarterHalfSquare ∧
      ∀ z ∈ costaGTQuarterHalfSquare,
        HasDerivAt (fun t : ℝ => P.solutionHessian (costaGTSpatialDilation (1/4) z + (t,0))) (T z) 0 := by
  obtain ⟨C,hbound⟩ := costaGTHessianDifference_dyadic_schauder_of_trace O K P B H hP MC LC MB LB hMC hLC hMB hLB hcoeff hbeta hd
  obtain ⟨A,hfields⟩ := costaGTHessianDifference_dyadic_limit_holder_schauder_of_trace O K P B H hP MC LC MB LB hMC hLC hMB hLB hcoeff hbeta hd
  obtain ⟨T,hholder,hder⟩ := costaGTHessianDifference_derivative_of_dyadic_fields P.solutionHessian
    K.alpha C A K.alpha_pos hreg hbound hfields
  exact ⟨A,T,hholder,hder⟩


theorem costaGTHessianDifference_derivative_schauder_of_C3_of_trace
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) (K : CostaGTFlatObliqueControls)
    (P : CostaGTFlatObliqueProblem K) (B H : ℝ≥0)
    (hP : CostaGTBoundaryVectorFirstOrderControls K P B H) (MC LC MB LB : ℝ)
    (hMC : 0 ≤ MC) (hLC : 0 ≤ LC) (hMB : 0 ≤ MB) (hLB : 0 ≤ LB)
    (hcoeff : ∀ f ∈ [P.source,P.a11,P.a12,P.a22,P.b1,P.b2,P.c],
      ∃ df : CostaGTPlane → ℝ,
      (∀ z ∈ costaGTInnerHalfSquare, HasDerivAt (fun t : ℝ => f (z+(t,0))) (df z) 0) ∧
      (∀ z ∈ costaGTInnerHalfSquare, ‖df z‖ ≤ MC) ∧
      (∀ x ∈ costaGTInnerHalfSquare, ∀ y ∈ costaGTInnerHalfSquare,
        dist (df x) (df y) ≤ LC * dist x y ^ (K.alpha : ℝ)))
    (hbeta : ∀ b ∈ [P.beta1,P.beta2],
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ b z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ (deriv b) z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv b z‖ ≤ MB) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv (deriv b) z‖ ≤ MB) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv b x) (deriv b y) ≤ LB * dist x y ^ (K.alpha : ℝ)) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv (deriv b) x) (deriv (deriv b) y) ≤ LB * dist x y ^ (K.alpha : ℝ)))
    (hd : (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ P.boundaryDerivative z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv P.boundaryDerivative z‖ ≤ MB) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv P.boundaryDerivative x) (deriv P.boundaryDerivative y) ≤ LB * dist x y ^ (K.alpha : ℝ)))
    (hu : ∀ z ∈ interior costaGTQuarterHalfSquare,
      ContDiffAt ℝ 3 P.solution (costaGTSpatialDilation (1/4) z)) :
    ∃ A : ℝ≥0, ∃ T : CostaGTPlane → (CostaGTPlane [×2]→L[ℝ] ℝ),
      HolderOnWith A K.alpha T costaGTQuarterHalfSquare ∧
      ∀ z ∈ costaGTQuarterHalfSquare,
        HasDerivAt (fun t : ℝ => P.solutionHessian (costaGTSpatialDilation (1/4) z + (t,0))) (T z) 0 := by
  exact costaGTHessianDifference_derivative_schauder_of_trace O K P B H hP MC LC MB LB hMC hLC hMB hLB
    hcoeff hbeta hd (costaGTQuarter_hessian_differentiable_of_C3 K P hu)


end SteklovLean.Costa
