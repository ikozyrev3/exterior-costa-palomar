module

public import SteklovLean.Costa.ArticleGreenShift
public import SteklovLean.Costa.ArticleRobinMixedWeakOperator

@[expose] public section

/-! Conversion between the explicit Green identity and the shifted weak
solution on the true energy completion. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory
open scoped NNReal

/-- The shifted volume datum for a classical source. -/
def costaArticleShiftedVolumeDatum
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (f : C(CostaPhysicalHoleCarrier ε, ℝ)) : C(CostaPhysicalHoleCarrier ε, ℝ) :=
  (costaCompactifiedPotentialSup + 1) • costaPhysicalHoleWeightedSourceValue hHM ε hε α u - f

/-- Under the explicit Green identity the classical source represents
the mixed shifted weak solution with the corresponding volume datum. -/
theorem costaArticleGreen_weakEquation
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (m : ℝ) (hm : 0 < m)
    (hfactor : ∀ q : CostaPhysicalHoleBoundary ε,
      m ≤ Real.exp (costaConformalLogFactor
        (costaPhysicalBoundaryToRegular hHM ε hεatlas q)))
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (f : C(CostaPhysicalHoleCarrier ε, ℝ))
    (g : C(CostaPhysicalHoleBoundary ε, ℝ))
    (hgreen : costaArticlePhysicalHoleGreenIdentity hHM ε hε hεatlas α u f g)
    (v : costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α) :
    inner ℝ
      (costaArticlePhysicalHoleEnergyCompletionEmbedding hHM ε hε hεatlas hεnormal α ⟨u⟩)
      (costaArticlePhysicalHoleEnergyCompletionEmbedding hHM ε hε hεatlas hεnormal α v) =
      costaArticlePhysicalHoleMixedForcing hHM ε hε hεatlas hεnormal m hm hfactor α
        (costaArticleShiftedVolumeDatum hHM ε hε α u f) g v := by
  rw [costaArticlePhysicalHoleEnergyCompletionEmbedding_inner]
  change costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α u v.toSource = _
  rw [costaArticlePhysicalHoleShiftedPairing_of_green hHM ε hε hεatlas α
    u v.toSource f g hgreen]
  rfl

/-- The unique Riesz representative agrees with the embedded classical
source whenever the stated Green identity is available. -/
theorem costaArticleGreen_weakSolution_eq
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (m : ℝ) (hm : 0 < m)
    (hfactor : ∀ q : CostaPhysicalHoleBoundary ε,
      m ≤ Real.exp (costaConformalLogFactor
        (costaPhysicalBoundaryToRegular hHM ε hεatlas q)))
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (f : C(CostaPhysicalHoleCarrier ε, ℝ))
    (g : C(CostaPhysicalHoleBoundary ε, ℝ))
    (hgreen : costaArticlePhysicalHoleGreenIdentity hHM ε hε hεatlas α u f g) :
    costaArticlePhysicalHoleMixedWeakSolution hHM ε hε hεatlas hεnormal m hm hfactor α
        (costaArticleShiftedVolumeDatum hHM ε hε α u f) g =
      costaArticlePhysicalHoleEnergyCompletionEmbedding hHM ε hε hεatlas hεnormal α ⟨u⟩ := by
  obtain ⟨W, hW, huniq⟩ :=
    costaArticlePhysicalHoleEnergyCompletion_weakSolution_existsUnique
      hHM ε hε hεatlas hεnormal α
      (costaArticlePhysicalHoleMixedForcing hHM ε hε hεatlas hεnormal m hm hfactor α
        (costaArticleShiftedVolumeDatum hHM ε hε α u f) g)
  have hleft := costaArticlePhysicalHoleMixedWeakSolution_weakEquation
    hHM ε hε hεatlas hεnormal m hm hfactor α
    (costaArticleShiftedVolumeDatum hHM ε hε α u f) g
  exact (huniq _ hleft).trans
    (huniq _ (costaArticleGreen_weakEquation hHM ε hε hεatlas hεnormal m hm
      hfactor α u f g hgreen)).symm

end SteklovLean.Costa
