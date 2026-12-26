module

public import SteklovLean.Costa.BoundaryCorrectedShiftHolder
public import SteklovLean.Costa.BoundaryDifferenceBoundaryHolder
public import SteklovLean.Costa.BoundaryDifferenceQuarterBoundary

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric Filter
open scoped NNReal Topology ContDiff
set_option maxHeartbeats 10000000

theorem costaGTQuarter_shifted_jet_bounds_schauder_corrected
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) (K : CostaGTFlatObliqueControls)
    (P : CostaGTFlatObliqueProblem K) (B H : ℝ≥0)
    (hP : CostaGTBoundaryVectorFirstOrderControls K P B H) :
    ∃ N T : ℝ, 0 ≤ N ∧ 0 ≤ T ∧ ∀ h : ℝ, |h| ≤ 1/256 →
      ∀ f ∈ [
        (fun z => P.solutionHessian (costaGTTangentialShift h z) ![(1,0),(1,0)]),
        (fun z => P.solutionHessian (costaGTTangentialShift h z) ![(1,0),(0,1)] +
          P.solutionHessian (costaGTTangentialShift h z) ![(0,1),(1,0)]),
        (fun z => P.solutionHessian (costaGTTangentialShift h z) ![(0,1),(0,1)]),
        (fun z => P.solutionHessian (costaGTTangentialShift h z) ![(1,0),(0,1)]),
        (fun z => P.solutionGradient (costaGTTangentialShift h z) (1,0)),
        (fun z => P.solutionGradient (costaGTTangentialShift h z) (0,1)),
        (fun z => P.solution (costaGTTangentialShift h z))],
        costaGTRealHolderBound costaGTQuarterHalfSquare K.alpha N T f := by
  obtain ⟨C,hC,hest⟩ := O.apply K B H
  obtain ⟨Cg,hCg,hgrad⟩ := costaGTQuarter_shifted_gradient_schauder_corrected O K B H
  obtain ⟨Cs,hCs,hsol⟩ := costaGTQuarter_shifted_solution_schauder_corrected O K B H
  let R := P.solutionSup + P.sourceSup + P.sourceHolder + P.boundarySup +
    P.boundaryDerivativeSup + P.boundaryDerivativeHolder
  let A : ℝ := (C*R : ℝ≥0)
  let G : ℝ := (Cg*R : ℝ≥0)
  let B : ℝ := (Cs*R : ℝ≥0)
  have hA : 0 ≤ A := NNReal.coe_nonneg _
  have hG : 0 ≤ G := NNReal.coe_nonneg _
  have hB : 0 ≤ B := NNReal.coe_nonneg _
  refine ⟨2*A,2*(A+G+B),by positivity,by positivity,?_⟩
  intro h hh
  let H := P.solutionHessian ∘ costaGTTangentialShift h
  let D := P.solutionGradient ∘ costaGTTangentialShift h
  let u := P.solution ∘ costaGTTangentialShift h
  have hb (z : CostaGTPlane) (hz : z ∈ costaGTQuarterHalfSquare) :
      ‖u z‖ ≤ A ∧ ‖D z‖ ≤ A ∧ ‖H z‖ ≤ A := by
    simpa [u,D,H,Function.comp_def,A,R,costaGTFlatObliqueConclusion] using
      (hest P hP).1 _ (costaGTQuarterHalfSquare_shift_subset_inner h hh hz)
  have hH : ∀ x ∈ costaGTQuarterHalfSquare, ∀ y ∈ costaGTQuarterHalfSquare,
      dist (H x) (H y) ≤ A * dist x y ^ (K.alpha : ℝ) := by
    intro x hx y hy
    simpa [H,A,R] using
      (costaGTQuarter_shifted_hessian_holder K P (C*R) h hh (hest P hP).2).dist_le hx hy
  have hD : ∀ x ∈ costaGTQuarterHalfSquare, ∀ y ∈ costaGTQuarterHalfSquare,
      dist (D x) (D y) ≤ G * dist x y ^ (K.alpha : ℝ) := by
    intro x hx y hy
    simpa [D,G,R] using (hgrad P hP h hh).dist_le hx hy
  have hu : ∀ x ∈ costaGTQuarterHalfSquare, ∀ y ∈ costaGTQuarterHalfSquare,
      dist (u x) (u y) ≤ B * dist x y ^ (K.alpha : ℝ) := by
    intro x hx y hy
    simpa [u,B,R] using (hsol P hP h hh).dist_le hx hy
  have he1 : ‖((1,0):CostaGTPlane)‖ ≤ 1 := by norm_num
  have he2 : ‖((0,1):CostaGTPlane)‖ ≤ 1 := by norm_num
  have H11 := costaGTRealHolderBound_hessian_eval _ K.alpha A A H (1,0) (1,0) he1 he1 (fun z hz => (hb z hz).2.2) hH
  have H12 := costaGTRealHolderBound_hessian_eval _ K.alpha A A H (1,0) (0,1) he1 he2 (fun z hz => (hb z hz).2.2) hH
  have H21 := costaGTRealHolderBound_hessian_eval _ K.alpha A A H (0,1) (1,0) he2 he1 (fun z hz => (hb z hz).2.2) hH
  have H22 := costaGTRealHolderBound_hessian_eval _ K.alpha A A H (0,1) (0,1) he2 he2 (fun z hz => (hb z hz).2.2) hH
  have D1 := costaGTRealHolderBound_covector_eval _ K.alpha A G D (1,0) he1 (fun z hz => (hb z hz).2.1) hD
  have D2 := costaGTRealHolderBound_covector_eval _ K.alpha A G D (0,1) he2 (fun z hz => (hb z hz).2.1) hD
  have U : costaGTRealHolderBound costaGTQuarterHalfSquare K.alpha A B u := ⟨fun z hz => (hb z hz).1,hu⟩
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact costaGTRealHolderBound_mono H11 (by linarith) (by linarith)
  · exact costaGTRealHolderBound_mono (costaGTRealHolderBound_add H12 H21) (by linarith) (by linarith)
  · exact costaGTRealHolderBound_mono H22 (by linarith) (by linarith)
  · exact costaGTRealHolderBound_mono H12 (by linarith) (by linarith)
  · exact costaGTRealHolderBound_mono D1 (by linarith) (by linarith)
  · exact costaGTRealHolderBound_mono D2 (by linarith) (by linarith)
  · exact costaGTRealHolderBound_mono U (by linarith) (by linarith)


theorem costaGTQuarter_boundary_shifted_jet_bounds_schauder_corrected
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) (K : CostaGTFlatObliqueControls)
    (P : CostaGTFlatObliqueProblem K) (B H : ℝ≥0)
    (hP : CostaGTBoundaryVectorFirstOrderControls K P B H) :
    ∃ N T : ℝ, 0 ≤ N ∧ 0 ≤ T ∧ ∀ h : ℝ, |h| ≤ 1/256 →
      ∀ f ∈ [
        (fun x => P.solutionGradient (x+h,0) (1,0)),
        (fun x => P.solutionGradient (x+h,0) (0,1)),
        (fun x => P.solutionHessian (x+h,0) ![(1,0),(1,0)]),
        (fun x => P.solutionHessian (x+h,0) ![(1,0),(0,1)])],
      costaGTRealHolderBound (Icc (-(1/128:ℝ)) (1/128)) K.alpha N T f := by
  obtain ⟨N,T,hN,hT,hjets⟩ := costaGTQuarter_shifted_jet_bounds_schauder_corrected O K P B H hP
  refine ⟨N,T,hN,hT,?_⟩
  intro h hh f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · have he := hjets h hh (fun z => P.solutionGradient (costaGTTangentialShift h z) (1,0)) (by simp)
    simpa [costaGTTangentialShift,Prod.mk_add_mk] using costaGTQuarterHolder_restrict_boundary K.alpha N T _ he
  · have he := hjets h hh (fun z => P.solutionGradient (costaGTTangentialShift h z) (0,1)) (by simp)
    simpa [costaGTTangentialShift,Prod.mk_add_mk] using costaGTQuarterHolder_restrict_boundary K.alpha N T _ he
  · have he := hjets h hh (fun z => P.solutionHessian (costaGTTangentialShift h z) ![(1,0),(1,0)]) (by simp)
    simpa [costaGTTangentialShift,Prod.mk_add_mk] using costaGTQuarterHolder_restrict_boundary K.alpha N T _ he
  · have he := hjets h hh (fun z => P.solutionHessian (costaGTTangentialShift h z) ![(1,0),(0,1)]) (by simp)
    simpa [costaGTTangentialShift,Prod.mk_add_mk] using costaGTQuarterHolder_restrict_boundary K.alpha N T _ he

/-- Uniform C⁰,α control of the actual derivative of the differenced Robin
datum, with shifted solution fields supplied by the oblique Schauder estimate. -/

theorem costaGTTangentialDifferenceBoundaryDerivative_uniform_schauder_corrected
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) (K : CostaGTFlatObliqueControls)
    (P : CostaGTFlatObliqueProblem K) (B H : ℝ≥0)
    (hP : CostaGTBoundaryVectorFirstOrderControls K P B H) (M L : ℝ) (hM : 0 ≤ M)
    (hc : ∀ b ∈ [P.beta1,P.beta2],
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ b z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ (deriv b) z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv b z‖ ≤ M) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv (deriv b) z‖ ≤ M) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv b x) (deriv b y) ≤ L * dist x y ^ (K.alpha : ℝ)) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv (deriv b) x) (deriv (deriv b) y) ≤ L * dist x y ^ (K.alpha : ℝ)))
    (hd : (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ P.boundaryDerivative z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv P.boundaryDerivative z‖ ≤ M) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv P.boundaryDerivative x) (deriv P.boundaryDerivative y) ≤ L * dist x y ^ (K.alpha : ℝ)))
    : ∃ N T : ℝ, 0 ≤ N ∧ 0 ≤ T ∧ ∀ h : ℝ, h ≠ 0 → |h| ≤ 1/256 →
      (∀ x ∈ Icc (-(1/128:ℝ)) (1/128),
        HasDerivAt (costaGTTangentialDifferenceBoundarySource K P h)
          (costaGTTangentialDifferenceBoundaryDerivative K P h x) x) ∧
      costaGTRealHolderBound (Icc (-(1/128:ℝ)) (1/128)) K.alpha (M+4*(M*N))
        (L+4*(M*T+N*L)) (costaGTTangentialDifferenceBoundaryDerivative K P h) := by
  obtain ⟨N,T,hN,hT,hjets⟩ := costaGTQuarter_boundary_shifted_jet_bounds_schauder_corrected O K P B H hP
  exact ⟨N,T,hN,hT,fun h hh hs =>
    costaGTTangentialDifferenceBoundaryDerivative_uniform K P M L N T h hM hN hh hs hc hd (hjets h hs)⟩


theorem costaGTTangentialDifferenceBoundarySource_uniform_schauder_corrected
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) (K : CostaGTFlatObliqueControls)
    (P : CostaGTFlatObliqueProblem K) (B H : ℝ≥0)
    (hP : CostaGTBoundaryVectorFirstOrderControls K P B H) (M : ℝ) (hM : 0 ≤ M)
    (hc : ∀ b ∈ [P.beta1,P.beta2],
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ b z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv b z‖ ≤ M)) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ h : ℝ, h ≠ 0 → |h| ≤ 1/256 →
      ∀ x ∈ Icc (-(1/128:ℝ)) (1/128),
        ‖costaGTTangentialDifferenceBoundarySource K P h x‖ ≤ (P.boundaryDerivativeSup : ℝ) + 2*M*N := by
  obtain ⟨N,T,hN,hT,hjets⟩ := costaGTQuarter_boundary_shifted_jet_bounds_schauder_corrected O K P B H hP
  refine ⟨N,hN,?_⟩
  intro h hh hs x hx
  let S : Set ℝ := Icc (-(1/128:ℝ)) (1/128)
  let J : Set ℝ := Ioo (-(1/32:ℝ)) (1/32)
  have hstrip : ∀ x ∈ S, ∀ t ∈ closedBall (0:ℝ) |h|, x+t ∈ J := by
    intro y hy t ht
    have ht' : |t| ≤ |h| := by simpa [mem_closedBall,Real.dist_eq] using ht
    have ht'' := abs_le.mp (ht'.trans hs)
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hdata (z : ℝ) (hz : z ∈ J) : z ∈ costaGTBoundaryIntervalInterior := by
    change z ∈ interior (Icc (-(1/32:ℝ)) (1/32))
    exact mem_interior_iff_mem_nhds.mpr (Icc_mem_nhds hz.1 hz.2)
  have hd (z : ℝ) (hz : z ∈ J) : DifferentiableAt ℝ P.boundaryData z :=
    (P.boundary_regular_interior.contDiffAt (isOpen_interior.mem_nhds (hdata z hz))).differentiableAt (by norm_num)
  have hdBound (z : ℝ) (hz : z ∈ J) : ‖deriv P.boundaryData z‖ ≤ (P.boundaryDerivativeSup : ℝ) := by
    rw [← P.boundary_derivative_eq_deriv z (hdata z hz)]
    exact P.boundary_derivative_bound z (interior_subset (hdata z hz))
  have hg := costaGTBoundaryDifference_norm_le_of_derivative P.boundaryData S J
    P.boundaryDerivativeSup h hh hstrip hd hdBound x hx
  have hb1 := costaGTBoundaryDifference_norm_le_of_derivative P.beta1 S J M h hh hstrip
    (hc P.beta1 (by simp)).1 (hc P.beta1 (by simp)).2 x hx
  have hb2 := costaGTBoundaryDifference_norm_le_of_derivative P.beta2 S J M h hh hstrip
    (hc P.beta2 (by simp)).1 (hc P.beta2 (by simp)).2 x hx
  have hg1 := (hjets h hs (fun x => P.solutionGradient (x+h,0) (1,0)) (by simp)).1 x hx
  have hg2 := (hjets h hs (fun x => P.solutionGradient (x+h,0) (0,1)) (by simp)).1 x hx
  have hp1 : ‖costaGTBoundaryDifference h P.beta1 x * P.solutionGradient (x+h,0) (1,0)‖ ≤ M*N := by
    rw [norm_mul]
    exact mul_le_mul hb1 hg1 (norm_nonneg _) hM
  have hp2 : ‖costaGTBoundaryDifference h P.beta2 x * P.solutionGradient (x+h,0) (0,1)‖ ≤ M*N := by
    rw [norm_mul]
    exact mul_le_mul hb2 hg2 (norm_nonneg _) hM
  unfold costaGTTangentialDifferenceBoundarySource
  calc
    _ ≤ (‖costaGTBoundaryDifference h P.boundaryData x‖ +
          ‖costaGTBoundaryDifference h P.beta1 x * P.solutionGradient (x+h,0) (1,0)‖) +
          ‖costaGTBoundaryDifference h P.beta2 x * P.solutionGradient (x+h,0) (0,1)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (P.boundaryDerivativeSup : ℝ) + 2*M*N := by nlinarith

/-- Uniform bounds for the differenced Robin datum and its genuine tangential
derivative, with the Hölder bound on that derivative. -/

theorem costaGTTangentialDifferenceBoundarySource_C1Holder_schauder_corrected
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) (K : CostaGTFlatObliqueControls)
    (P : CostaGTFlatObliqueProblem K) (B H : ℝ≥0)
    (hP : CostaGTBoundaryVectorFirstOrderControls K P B H) (M L : ℝ) (hM : 0 ≤ M)
    (hc : ∀ b ∈ [P.beta1,P.beta2],
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ b z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ (deriv b) z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv b z‖ ≤ M) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv (deriv b) z‖ ≤ M) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv b x) (deriv b y) ≤ L * dist x y ^ (K.alpha : ℝ)) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv (deriv b) x) (deriv (deriv b) y) ≤ L * dist x y ^ (K.alpha : ℝ)))
    (hd : (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ P.boundaryDerivative z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv P.boundaryDerivative z‖ ≤ M) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv P.boundaryDerivative x) (deriv P.boundaryDerivative y) ≤ L * dist x y ^ (K.alpha : ℝ)))
    : ∃ A N T : ℝ, 0 ≤ A ∧ 0 ≤ N ∧ 0 ≤ T ∧ ∀ h : ℝ, h ≠ 0 → |h| ≤ 1/256 →
      (∀ x ∈ Icc (-(1/128:ℝ)) (1/128),
        ‖costaGTTangentialDifferenceBoundarySource K P h x‖ ≤ A ∧
        HasDerivAt (costaGTTangentialDifferenceBoundarySource K P h)
          (costaGTTangentialDifferenceBoundaryDerivative K P h x) x) ∧
      costaGTRealHolderBound (Icc (-(1/128:ℝ)) (1/128)) K.alpha (M+4*(M*N))
        (L+4*(M*T+N*L)) (costaGTTangentialDifferenceBoundaryDerivative K P h) := by
  have hc' : ∀ b ∈ [P.beta1,P.beta2],
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ b z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv b z‖ ≤ M) :=
    fun b hb => ⟨(hc b hb).1,(hc b hb).2.2.1⟩
  obtain ⟨Q,hQ,hsource⟩ := costaGTTangentialDifferenceBoundarySource_uniform_schauder_corrected O K P B H hP M hM hc'
  obtain ⟨N,T,hN,hT,hder⟩ := costaGTTangentialDifferenceBoundaryDerivative_uniform_schauder_corrected O K P B H hP M L hM hc hd
  refine ⟨(P.boundaryDerivativeSup : ℝ) + 2*M*Q,N,T,by positivity,hN,hT,?_⟩
  intro h hh hs
  obtain ⟨hderiv,hholder⟩ := hder h hh hs
  exact ⟨fun x hx => ⟨hsource h hh hs x hx,hderiv x hx⟩,hholder⟩


theorem costaGTQuarterScaledDifferenceBoundary_C1Holder_schauder_corrected
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) (K : CostaGTFlatObliqueControls)
    (P : CostaGTFlatObliqueProblem K) (B H : ℝ≥0)
    (hP : CostaGTBoundaryVectorFirstOrderControls K P B H) (M L : ℝ) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hc : ∀ b ∈ [P.beta1,P.beta2],
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ b z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ (deriv b) z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv b z‖ ≤ M) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv (deriv b) z‖ ≤ M) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv b x) (deriv b y) ≤ L * dist x y ^ (K.alpha : ℝ)) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv (deriv b) x) (deriv (deriv b) y) ≤ L * dist x y ^ (K.alpha : ℝ)))
    (hd : (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ P.boundaryDerivative z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv P.boundaryDerivative z‖ ≤ M) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv P.boundaryDerivative x) (deriv P.boundaryDerivative y) ≤ L * dist x y ^ (K.alpha : ℝ)))
    : ∃ A N T : ℝ, 0 ≤ A ∧ 0 ≤ N ∧ 0 ≤ T ∧ ∀ h : ℝ, h ≠ 0 → |h| ≤ 1/256 →
      (∀ x ∈ costaGTBoundaryInterval,
        ‖costaGTScaledBoundaryData (1/4) (costaGTTangentialDifferenceBoundarySource K P h) x‖ ≤ A ∧
        HasDerivAt (costaGTScaledBoundaryData (1/4) (costaGTTangentialDifferenceBoundarySource K P h))
          ((1/4:ℝ)*costaGTTangentialDifferenceBoundaryDerivative K P h ((1/4:ℝ)*x)) x) ∧
      costaGTRealHolderBound costaGTBoundaryInterval K.alpha (M+4*(M*N))
        (L+4*(M*T+N*L))
        (fun x => (1/4:ℝ)*costaGTTangentialDifferenceBoundaryDerivative K P h ((1/4:ℝ)*x)) := by
  obtain ⟨A,N,T,hA,hN,hT,hdata⟩ :=
    costaGTTangentialDifferenceBoundarySource_C1Holder_schauder_corrected O K P B H hP M L hM hc hd
  refine ⟨A,N,T,hA,hN,hT,?_⟩
  intro h hh hs
  obtain ⟨hvalue,hholder⟩ := hdata h hh hs
  constructor
  · intro x hx
    have hx' := costaGTQuarterDilation_boundary_to_quarter hx
    obtain ⟨hb,hd'⟩ := hvalue _ hx'
    constructor
    · exact hb
    · have ht : HasDerivAt (fun y : ℝ => (1/4:ℝ)*y) (1/4:ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul (1/4:ℝ)
      have he := hd'.comp x ht
      change HasDerivAt (fun y => costaGTTangentialDifferenceBoundarySource K P h ((1/4:ℝ)*y)) _ x
      simpa [Function.comp_def,mul_comm] using he
  · apply costaGTQuarterBoundaryScaledDerivative_holder K.alpha _ _ (NNReal.coe_nonneg _) (by positivity) (by positivity)
    exact hholder


end SteklovLean.Costa
