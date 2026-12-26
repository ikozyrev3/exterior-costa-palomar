module

public import SteklovLean.Costa.ExternalObliqueSchauder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set
open scoped NNReal

/-- First-order Hölder controls for both coefficients of the oblique
boundary vector. Derivatives are genuine derivatives on the open interval
and have continuous, Hölder-controlled traces on the closed interval. -/
def CostaGTBoundaryVectorFirstOrderControls (K : CostaGTFlatObliqueControls)
    (P : CostaGTFlatObliqueC2Problem K) (B H : ℝ≥0) : Prop :=
  ∃ d₁ d₂ : ℝ → ℝ,
    ContinuousOn d₁ costaGTBoundaryInterval ∧
    ContinuousOn d₂ costaGTBoundaryInterval ∧
    (∀ x ∈ costaGTBoundaryIntervalInterior, HasDerivAt P.beta1 (d₁ x) x) ∧
    (∀ x ∈ costaGTBoundaryIntervalInterior, HasDerivAt P.beta2 (d₂ x) x) ∧
    (∀ x ∈ costaGTBoundaryInterval, ‖d₁ x‖ ≤ (B : ℝ)) ∧
    (∀ x ∈ costaGTBoundaryInterval, ‖d₂ x‖ ≤ (B : ℝ)) ∧
    HolderOnWith H K.alpha d₁ costaGTBoundaryInterval ∧
    HolderOnWith H K.alpha d₂ costaGTBoundaryInterval


/-- **The a priori `C²,α` estimate at a flat boundary with
an oblique condition** (compare Gilbarg and Trudinger, 1983 edition, Section 6.7). It is proved in
`InputFree.ObliqueFree` (`obliqueSchauderHolder`).

The solution is assumed to have Hölder second derivatives up to the boundary,
with some constant `A`. The constant `C` is chosen before the problem and so
depends neither on `A` nor on the solution; it depends on the exponent, the
ellipticity, the coefficient bounds, the lower bound of the oblique component
and the first-order Hölder bounds of the boundary vector.  -/
def GilbargTrudinger1983FlatObliqueSchauderHolder : Prop :=
  ∀ (K : CostaGTFlatObliqueControls) (B H : ℝ≥0),
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ P : CostaGTFlatObliqueC2Problem K,
        (∃ A : ℝ≥0, HolderOnWith A K.alpha P.solutionHessian costaGTOuterHalfSquare) →
        CostaGTBoundaryVectorFirstOrderControls K P B H →
        costaGTFlatObliqueConclusion K P C


/-- The estimate for the problems of the class `C²,α`. -/
theorem GilbargTrudinger1983FlatObliqueSchauderHolder.apply
    (h : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (K : CostaGTFlatObliqueControls) (B H : ℝ≥0) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ P : CostaGTFlatObliqueProblem K,
        CostaGTBoundaryVectorFirstOrderControls K P B H →
        costaGTFlatObliqueConclusion K P C := by
  obtain ⟨C,hC,hest⟩ := h K B H
  exact ⟨C,hC,fun P => hest P P.solution_hessian_holder⟩


end SteklovLean.Costa
