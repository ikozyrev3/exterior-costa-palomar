module

public import SteklovLean.Costa.ArticleEnergyFredholm

@[expose] public section

/-! The closed energy subspace of the actual article character. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace SteklovLean.Costa
open scoped NNReal

def costaArticleCharacterEnergySubmodule
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0) :
    Submodule ℝ (costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α) :=
  ((costaArticlePhysicalHoleEnergySourceToCompletion hHM ε hε ha hn α).toLinearMap.comp
    (costaPhysicalHoleArticleWeightedSource hHM ε hε α).subtype).range.topologicalClosure

theorem costaArticleCharacterEnergySubmodule_coe
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0) :
    (costaArticleCharacterEnergySubmodule hHM ε hε ha hn α).carrier =
      closure (costaArticleCharacterEnergyRange hHM ε hε ha hn α) :=
  Submodule.topologicalClosure_coe _

theorem costaArticleCharacterEnergySubmodule_closed
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0) :
    IsClosed (costaArticleCharacterEnergySubmodule hHM ε hε ha hn α).carrier :=
  Submodule.isClosed_topologicalClosure _


end SteklovLean.Costa
