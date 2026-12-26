module

public import SteklovLean.Costa.ArticleClassicalKernel
public import SteklovLean.Costa.ArticleCompletedKernel
public import SteklovLean.Costa.ArticleLaplacianPartsFromGlobalGreen

@[expose] public section

/-! The proved full-carrier Green identity supplies the Green identity in the classical-to-energy kernel reduction at sufficiently small
holes. -/

noncomputable section
set_option maxHeartbeats 3000000
namespace SteklovLean.Costa

/-- Every actual homogeneous Jacobi--Robin source at a sufficiently small
Costa hole yields a fixed vector of the completed shifted mass correction.
The proof obtains its actual Green identity from the full-carrier flux
theorem; the only geometric premise is the Hoffman--Meeks embeddedness
statement. The actual weighted source, Jacobi target, Robin target, and energy
completion remain explicit. -/
theorem costaArticlePhysicalHoleCompletedMassCorrection_fixed_of_classical_globalGreen
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (ε : ℝ) (hε : 0 < ε) (hεsmall : ε < ε₀)
        (hεop : ε < costaWeightedRobinOperatorRadius hHM)
        (hεvalue : ε < costaWeightedSourceValueHolderRadius hHM)
        (α : NNReal) (hα : α ≤ 1)
        (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
        (hJ : costaWeightedHoleJacobi hHM ε hε hεvalue α hα u = 0)
        (hR : costaWeightedSourceBoundaryRobinContinuousOperator hHM ε hε
          (hεop.trans_le (costaWeightedRobinOperatorRadius_le hHM)) α u = 0),
        (costaCompactifiedPotentialSup + 1) •
            costaArticlePhysicalHoleCompletedMassCorrection hHM ε hε
              ((hεop.trans_le (costaWeightedRobinOperatorRadius_le hHM)).trans_le
                (costaBoundaryNormalRadius_le hHM))
              (hεop.trans_le (costaWeightedRobinOperatorRadius_le hHM)) α
              (costaArticlePhysicalHoleEnergyCompletionEmbedding hHM ε hε
                ((hεop.trans_le (costaWeightedRobinOperatorRadius_le hHM)).trans_le
                  (costaBoundaryNormalRadius_le hHM))
                (hεop.trans_le (costaWeightedRobinOperatorRadius_le hHM)) α ⟨u⟩) =
          costaArticlePhysicalHoleEnergyCompletionEmbedding hHM ε hε
            ((hεop.trans_le (costaWeightedRobinOperatorRadius_le hHM)).trans_le
              (costaBoundaryNormalRadius_le hHM))
            (hεop.trans_le (costaWeightedRobinOperatorRadius_le hHM)) α ⟨u⟩ := by
  obtain ⟨ε₀, hε₀, _hε₀normal, hgreen⟩ :=
    costaArticlePhysicalHoleGreenIdentity_of_globalGreen hHM
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall hεop hεvalue α hα u hJ hR
  let hεnormal : ε < costaBoundaryNormalRadius hHM :=
    hεop.trans_le (costaWeightedRobinOperatorRadius_le hHM)
  let hεatlas : ε < costaBoundaryAtlasRadius hHM :=
    hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  have hzeroPairing : ∀ v : CostaPhysicalHoleWeightedSource hHM ε hε α,
      costaArticlePhysicalHoleRobinPairing hHM ε hε hεatlas α u v = 0 :=
    costaArticlePhysicalHoleRobinPairing_kernel_of_classical
      hHM ε hε hεop hεvalue α hα u hJ hR (hgreen ε hε hεsmall α u)
  exact costaArticlePhysicalHoleCompletedMassCorrection_fixed_of_pairing
    hHM ε hε hεatlas hεnormal α u hzeroPairing

end SteklovLean.Costa


