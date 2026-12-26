module

public import SteklovLean.Costa.ArticleMassFixedSpace

@[expose] public section

/-! The unshifted variational kernel and the compact mass correction. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace SteklovLean.Costa

open MeasureTheory
open scoped NNReal

/-- The unshifted Jacobi form including the actual Robin boundary term. -/
def costaArticlePhysicalHoleRobinPairing
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM) (α : ℝ≥0)
    (u v : CostaPhysicalHoleWeightedSource hHM ε hε α) : ℝ :=
  (∫ q, costaArticlePhysicalHoleJacobiPairingDensity hHM ε hε α u v q
    ∂costaPhysicalHoleFlatAreaMeasure ε) +
  ∫ q, costaArticlePhysicalHoleShiftedBoundaryPairingDensity
    hHM ε hε hεatlas α u v q
      ∂costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas

theorem costaArticlePhysicalHoleShiftedPairing_eq_robin_add_mass
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM) (α : ℝ≥0)
    (u v : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α u v =
      costaArticlePhysicalHoleRobinPairing hHM ε hε hεatlas α u v +
        (costaCompactifiedPotentialSup + 1) *
          (∫ q, costaPhysicalHoleWeightedSourceValue hHM ε hε α u q *
            costaPhysicalHoleWeightedSourceValue hHM ε hε α v q
              ∂costaPhysicalHoleFlatAreaMeasure ε) := by
  rw [costaArticlePhysicalHoleShiftedPairing_split]
  unfold costaArticlePhysicalHoleRobinPairing
  ring

/-- On the classical source, the unshifted variational kernel is precisely
the fixed space of the shifted compact mass correction. -/
theorem costaArticlePhysicalHoleRobinPairing_kernel_iff
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    (∀ v : CostaPhysicalHoleWeightedSource hHM ε hε α,
      costaArticlePhysicalHoleRobinPairing hHM ε hε hεatlas α u v = 0) ↔
      costaArticlePhysicalHoleEnergyCompletionEmbedding hHM ε hε hεatlas hεnormal α ⟨u⟩ =
        (costaCompactifiedPotentialSup + 1) •
          costaArticlePhysicalHoleMassCorrection hHM ε hε hεatlas hεnormal α u := by
  let W := costaCompactifiedPotentialSup + 1
  have hmul (v : CostaPhysicalHoleWeightedSource hHM ε hε α) :
      (∫ q, (W * costaPhysicalHoleWeightedSourceValue hHM ε hε α u q) *
        costaPhysicalHoleWeightedSourceValue hHM ε hε α v q
          ∂costaPhysicalHoleFlatAreaMeasure ε) =
      W * (∫ q, costaPhysicalHoleWeightedSourceValue hHM ε hε α u q *
        costaPhysicalHoleWeightedSourceValue hHM ε hε α v q
          ∂costaPhysicalHoleFlatAreaMeasure ε) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with q
    ring
  rw [costaArticlePhysicalHoleMassCorrection_fixed_iff]
  constructor
  · intro h v
    rw [costaArticlePhysicalHoleShiftedPairing_eq_robin_add_mass, h v, zero_add]
    exact (hmul v).symm
  · intro h v
    have hv := h v
    rw [costaArticlePhysicalHoleShiftedPairing_eq_robin_add_mass] at hv
    rw [hmul v] at hv
    linarith

/-- A homogeneous classical source with the physical Green identity lies
in the unshifted variational kernel. -/
theorem costaArticlePhysicalHoleRobinPairing_kernel_of_green
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (hgreen : costaArticlePhysicalHoleGreenIdentity hHM ε hε hεatlas α u 0 0) :
    ∀ v : CostaPhysicalHoleWeightedSource hHM ε hε α,
      costaArticlePhysicalHoleRobinPairing hHM ε hε hεatlas α u v = 0 := by
  apply (costaArticlePhysicalHoleRobinPairing_kernel_iff
    hHM ε hε hεatlas hεnormal α u).2
  exact costaArticlePhysicalHoleMassCorrection_green_fixed
    hHM ε hε hεatlas hεnormal α u hgreen

end SteklovLean.Costa
