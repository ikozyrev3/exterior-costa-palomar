module

public import SteklovLean.Costa.ArticleEnergyMassExtension
public import SteklovLean.Costa.ArticleVariationalKernel

@[expose] public section

/-! Kernel of the completed shifted mass correction on embedded sources. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace SteklovLean.Costa
open scoped NNReal

/-- The completed fixed-point equation on a classical source is exactly
the unshifted variational equation on all classical test sources. -/
theorem costaArticlePhysicalHoleCompletedMassCorrection_fixed_iff
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    ((costaCompactifiedPotentialSup + 1) •
        costaArticlePhysicalHoleCompletedMassCorrection hHM ε hε hεatlas hεnormal α
          (costaArticlePhysicalHoleEnergyCompletionEmbedding
            hHM ε hε hεatlas hεnormal α ⟨u⟩) =
      costaArticlePhysicalHoleEnergyCompletionEmbedding hHM ε hε hεatlas hεnormal α ⟨u⟩) ↔
      ∀ v : CostaPhysicalHoleWeightedSource hHM ε hε α,
        costaArticlePhysicalHoleRobinPairing hHM ε hε hεatlas α u v = 0 := by
  rw [costaArticlePhysicalHoleCompletedMassCorrection_apply]
  exact eq_comm.trans (costaArticlePhysicalHoleRobinPairing_kernel_iff
    hHM ε hε hεatlas hεnormal α u).symm

/-- Vanishing of the unshifted variational pairing extends from the
classical test carrier to the full shifted energy completion. -/
theorem costaArticlePhysicalHoleCompletedMassCorrection_fixed_of_pairing
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (hu : ∀ v : CostaPhysicalHoleWeightedSource hHM ε hε α,
      costaArticlePhysicalHoleRobinPairing hHM ε hε hεatlas α u v = 0) :
    (costaCompactifiedPotentialSup + 1) •
        costaArticlePhysicalHoleCompletedMassCorrection hHM ε hε hεatlas hεnormal α
          (costaArticlePhysicalHoleEnergyCompletionEmbedding
            hHM ε hε hεatlas hεnormal α ⟨u⟩) =
      costaArticlePhysicalHoleEnergyCompletionEmbedding hHM ε hε hεatlas hεnormal α ⟨u⟩ :=
  (costaArticlePhysicalHoleCompletedMassCorrection_fixed_iff
    hHM ε hε hεatlas hεnormal α u).2 hu


end SteklovLean.Costa
