module

public import SteklovLean.Costa.ArticleCompactMassCorrection

@[expose] public section

/-! The actual shifted mass correction is symmetric on energy-source
vectors, with respect to the shifted energy inner product. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace SteklovLean.Costa
open MeasureTheory
open scoped NNReal

theorem costaArticlePhysicalHoleMassCorrection_symmetric
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (u v : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    inner ℝ (costaArticlePhysicalHoleMassCorrection hHM ε hε hεatlas hεnormal α u)
      (costaArticlePhysicalHoleEnergyCompletionEmbedding hHM ε hε hεatlas hεnormal α ⟨v⟩) =
    inner ℝ (costaArticlePhysicalHoleMassCorrection hHM ε hε hεatlas hεnormal α v)
      (costaArticlePhysicalHoleEnergyCompletionEmbedding hHM ε hε hεatlas hεnormal α ⟨u⟩) := by
  rw [costaArticlePhysicalHoleMassCorrection_weakEquation,
    costaArticlePhysicalHoleMassCorrection_weakEquation]
  apply integral_congr_ae
  filter_upwards [] with q
  exact mul_comm _ _


end SteklovLean.Costa
