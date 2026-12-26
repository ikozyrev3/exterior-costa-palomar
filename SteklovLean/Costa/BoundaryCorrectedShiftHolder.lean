module

public import SteklovLean.Costa.BoundaryDifferenceHolderDomain
public import SteklovLean.Costa.BoundaryDifferenceOverlap
public import SteklovLean.Costa.BoundaryGradientWithin
public import SteklovLean.Costa.ExternalObliqueSchauderFirstOrder
public import SteklovLean.Costa.FlowHeightFlatHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter Metric
open scoped Topology NNReal
set_option maxHeartbeats 8000000

theorem costaGTFlatObliqueProblem_gradient_lipschitz_of_schauder_corrected
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) (K : CostaGTFlatObliqueControls) (B H : ℝ≥0) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ P : CostaGTFlatObliqueProblem K, CostaGTBoundaryVectorFirstOrderControls K P B H →
      LipschitzOnWith (C * (P.solutionSup + P.sourceSup + P.sourceHolder + P.boundarySup +
        P.boundaryDerivativeSup + P.boundaryDerivativeHolder)) P.solutionGradient costaGTInnerHalfSquare := by
  obtain ⟨C,hC,hest⟩ := O.apply K B H
  refine ⟨C,hC,?_⟩
  intro P hP
  have hsub : costaGTInnerHalfSquare ⊆ costaGTOuterHalfSquare :=
    fun z hz => (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1
  have hc : Convex ℝ costaGTInnerHalfSquare := (convex_Icc _ _).prod (convex_Icc _ _)
  apply hc.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le (𝕜 := ℝ)
    (f' := fun z => costaGTHessianCurry (P.solutionHessian z))
  · intro z hz
    exact (costaGTFlatObliqueProblem_gradient_hasFDerivWithinAt K P z (hsub hz)).mono hsub
  · intro z hz
    rw [← NNReal.coe_le_coe,coe_nnnorm]
    exact (costaGTHessianCurry_norm_le (P.solutionHessian z)).trans ((hest P hP).1 z hz).2.2

/-- The shifted gradient has a step-independent Hölder bound on the same
quarter-square as the shifted Hessian, obtained from the Schauder estimate. -/

theorem costaGTQuarter_shifted_gradient_schauder_corrected
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) (K : CostaGTFlatObliqueControls) (B H : ℝ≥0) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (P : CostaGTFlatObliqueProblem K), CostaGTBoundaryVectorFirstOrderControls K P B H → ∀ (h : ℝ), |h| ≤ 1/256 →
      HolderOnWith (C * (P.solutionSup + P.sourceSup + P.sourceHolder + P.boundarySup +
        P.boundaryDerivativeSup + P.boundaryDerivativeHolder)) K.alpha
        (P.solutionGradient ∘ costaGTTangentialShift h) costaGTQuarterHalfSquare := by
  obtain ⟨C,hC,hgrad⟩ := costaGTFlatObliqueProblem_gradient_lipschitz_of_schauder_corrected O K B H
  refine ⟨C,hC,?_⟩
  intro P hP h hh
  let A := C * (P.solutionSup + P.sourceSup + P.sourceHolder + P.boundarySup +
    P.boundaryDerivativeSup + P.boundaryDerivativeHolder)
  have hlip : LipschitzOnWith A (P.solutionGradient ∘ costaGTTangentialShift h) costaGTQuarterHalfSquare := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have he := (hgrad P hP).dist_le_mul _ (costaGTQuarterHalfSquare_shift_subset_inner h hh hx)
      _ (costaGTQuarterHalfSquare_shift_subset_inner h hh hy)
    simpa [A,costaGTTangentialShift,Function.comp_def] using he
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
    costaGTQuarterHalfSquare_subset_inner.trans (fun z hz => (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1)
  have hdiam : ∀ x ∈ costaGTQuarterHalfSquare, ∀ y ∈ costaGTQuarterHalfSquare,
      edist x y ≤ ((1 : ℝ≥0) : ENNReal) := by
    intro x hx y hy
    rw [edist_dist]
    simpa using ENNReal.ofReal_le_ofReal (costaGTOuterHalfSquare_diameter x (hsub hx) y (hsub hy))
  have hα : K.alpha ≤ 1 := by exact_mod_cast (le_of_lt K.alpha_lt_one)
  simpa [A] using HolderOnWith.of_le (D := 1) hdiam hlip.holderOnWith hα

/-- The recorded one-sided gradient is the within-derivative of the solution
on the entire closed half-square. -/

theorem costaGTFlatObliqueProblem_solution_lipschitz_of_schauder_corrected
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) (K : CostaGTFlatObliqueControls) (B H : ℝ≥0) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ P : CostaGTFlatObliqueProblem K, CostaGTBoundaryVectorFirstOrderControls K P B H →
      LipschitzOnWith (C * (P.solutionSup + P.sourceSup + P.sourceHolder + P.boundarySup +
        P.boundaryDerivativeSup + P.boundaryDerivativeHolder)) P.solution costaGTInnerHalfSquare := by
  obtain ⟨C,hC,hest⟩ := O.apply K B H
  refine ⟨C,hC,?_⟩
  intro P hP
  have hsub : costaGTInnerHalfSquare ⊆ costaGTOuterHalfSquare :=
    fun z hz => (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1
  have hc : Convex ℝ costaGTInnerHalfSquare := (convex_Icc _ _).prod (convex_Icc _ _)
  apply hc.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le (𝕜 := ℝ) (f' := P.solutionGradient)
  · intro z hz
    exact (costaGTFlatObliqueProblem_solution_hasFDerivWithinAt K P z (hsub hz)).mono hsub
  · intro z hz
    rw [← NNReal.coe_le_coe,coe_nnnorm]
    exact ((hest P hP).1 z hz).2.1

/-- The shifted solution has a step-independent Hölder bound on the same
quarter-square as its shifted gradient and Hessian. -/

theorem costaGTQuarter_shifted_solution_schauder_corrected
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) (K : CostaGTFlatObliqueControls) (B H : ℝ≥0) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (P : CostaGTFlatObliqueProblem K), CostaGTBoundaryVectorFirstOrderControls K P B H → ∀ (h : ℝ), |h| ≤ 1/256 →
      HolderOnWith (C * (P.solutionSup + P.sourceSup + P.sourceHolder + P.boundarySup +
        P.boundaryDerivativeSup + P.boundaryDerivativeHolder)) K.alpha
        (P.solution ∘ costaGTTangentialShift h) costaGTQuarterHalfSquare := by
  obtain ⟨C,hC,hsol⟩ := costaGTFlatObliqueProblem_solution_lipschitz_of_schauder_corrected O K B H
  refine ⟨C,hC,?_⟩
  intro P hP h hh
  let A := C * (P.solutionSup + P.sourceSup + P.sourceHolder + P.boundarySup +
    P.boundaryDerivativeSup + P.boundaryDerivativeHolder)
  have hlip : LipschitzOnWith A (P.solution ∘ costaGTTangentialShift h) costaGTQuarterHalfSquare := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have he := (hsol P hP).dist_le_mul _ (costaGTQuarterHalfSquare_shift_subset_inner h hh hx)
      _ (costaGTQuarterHalfSquare_shift_subset_inner h hh hy)
    simpa [A,costaGTTangentialShift,Function.comp_def] using he
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
    costaGTQuarterHalfSquare_subset_inner.trans (fun z hz => (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1)
  have hdiam : ∀ x ∈ costaGTQuarterHalfSquare, ∀ y ∈ costaGTQuarterHalfSquare,
      edist x y ≤ ((1 : ℝ≥0) : ENNReal) := by
    intro x hx y hy
    rw [edist_dist]
    simpa using ENNReal.ofReal_le_ofReal (costaGTOuterHalfSquare_diameter x (hsub hx) y (hsub hy))
  have hα : K.alpha ≤ 1 := by exact_mod_cast (le_of_lt K.alpha_lt_one)
  simpa [A] using HolderOnWith.of_le (D := 1) hdiam hlip.holderOnWith hα


end SteklovLean.Costa
