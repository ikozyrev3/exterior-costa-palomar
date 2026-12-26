module

public import SteklovLean.Costa.BoundaryDifferenceQuarterTraces
public import SteklovLean.Costa.BoundaryTangentialSlice

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set

/-- The normalized quotient and its one-sided gradient have a common
step-independent supremum bound on the whole standard Schauder square. -/
theorem costaGTQuarterRescaledDifference_uniform_value_gradient
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h : ℝ, h ≠ 0 → |h| ≤ 1/128 →
      ∀ z ∈ costaGTOuterHalfSquare,
        ‖costaGTQuarterRescaledDifferenceValue K P h z‖ ≤ M ∧
        ‖costaGTQuarterRescaledDifferenceGradient K P h z‖ ≤ M := by
  obtain ⟨M,hM,hbound⟩ := costaGTFlatObliqueProblem_tangentialDifference_uniform_norms K P
  refine ⟨M,hM,?_⟩
  intro h hh hs z hz
  have hy := costaGTQuarterDilation_outer_to_inner hz
  obtain ⟨hv,hg⟩ := hbound h hh hs _ hy
  constructor
  · exact hv
  · change ‖(1/4:ℝ) • costaGTTangentialDifferenceGradient h P.solutionGradient
      (costaGTSpatialDilation (1/4) z)‖ ≤ M
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
    nlinarith

end SteklovLean.Costa
