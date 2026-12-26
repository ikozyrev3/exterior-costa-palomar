module

public import SteklovLean.Costa.ArticleCompactMassCorrection

@[expose] public section

/-! Identification of the mass correction's fixed vectors on the classical
source with the kernel of the shifted variational equation. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace SteklovLean.Costa

open MeasureTheory
open scoped NNReal

theorem costaArticlePhysicalHoleMassCorrection_fixed_iff
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    (costaArticlePhysicalHoleEnergyCompletionEmbedding hHM ε hε hεatlas hεnormal α ⟨u⟩ =
      (costaCompactifiedPotentialSup + 1) •
        costaArticlePhysicalHoleMassCorrection hHM ε hε hεatlas hεnormal α u) ↔
      ∀ v : CostaPhysicalHoleWeightedSource hHM ε hε α,
        costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α u v =
          ∫ q, ((costaCompactifiedPotentialSup + 1) *
            costaPhysicalHoleWeightedSourceValue hHM ε hε α u q) *
              costaPhysicalHoleWeightedSourceValue hHM ε hε α v q
                ∂costaPhysicalHoleFlatAreaMeasure ε := by
  let W := costaCompactifiedPotentialSup + 1
  let U := costaPhysicalHoleWeightedSourceValue hHM ε hε α u
  let f : C(CostaPhysicalHoleCarrier ε, ℝ) := W • U
  obtain ⟨V, hV, huniq⟩ :=
    costaArticlePhysicalHoleEnergyCompletion_weakSolution_forcing_existsUnique
      hHM ε hε hεatlas hεnormal α f
  have hright : ∀ v : costaArticlePhysicalHoleEnergySource
      hHM ε hε hεatlas hεnormal α,
      inner ℝ ((costaCompactifiedPotentialSup + 1) •
        costaArticlePhysicalHoleMassCorrection hHM ε hε hεatlas hεnormal α u)
        (costaArticlePhysicalHoleEnergyCompletionEmbedding
          hHM ε hε hεatlas hεnormal α v) =
        ∫ q, f q * costaPhysicalHoleWeightedSourceValue hHM ε hε α v.toSource q
          ∂costaPhysicalHoleFlatAreaMeasure ε := by
    intro v
    rw [real_inner_smul_left, costaArticlePhysicalHoleMassCorrection_weakEquation]
    change W * (∫ q, U q * costaPhysicalHoleWeightedSourceValue
      hHM ε hε α v.toSource q ∂costaPhysicalHoleFlatAreaMeasure ε) = _
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with q
    change W * (U q * _) = (W * U q) * _
    ring
  constructor
  · intro he v
    have h := hright (⟨v⟩ : costaArticlePhysicalHoleEnergySource
      hHM ε hε hεatlas hεnormal α)
    rw [← he, costaArticlePhysicalHoleEnergyCompletionEmbedding_inner] at h
    exact h
  · intro h
    have hleft : ∀ v : costaArticlePhysicalHoleEnergySource
        hHM ε hε hεatlas hεnormal α,
        inner ℝ (costaArticlePhysicalHoleEnergyCompletionEmbedding
          hHM ε hε hεatlas hεnormal α ⟨u⟩)
          (costaArticlePhysicalHoleEnergyCompletionEmbedding
            hHM ε hε hεatlas hεnormal α v) =
          ∫ q, f q * costaPhysicalHoleWeightedSourceValue hHM ε hε α v.toSource q
            ∂costaPhysicalHoleFlatAreaMeasure ε := by
      intro v
      rw [costaArticlePhysicalHoleEnergyCompletionEmbedding_inner]
      exact h v.toSource
    exact (huniq _ hleft).trans (huniq _ hright).symm

end SteklovLean.Costa
