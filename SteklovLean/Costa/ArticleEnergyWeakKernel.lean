module

public import SteklovLean.Costa.ArticleClassicalKernelGlobalGreen
public import SteklovLean.Costa.ArticleMassFactorization

@[expose] public section

/-! The completed fixed-vector equation for the shifted mass correction is
exactly the weak shifted Jacobi equation on the whole energy completion. -/

noncomputable section
set_option maxHeartbeats 3000000
namespace SteklovLean.Costa

/-- Pairing the completed mass correction with an arbitrary energy vector is
the actual flat-area L² pairing of their completed physical values. -/
theorem costaArticlePhysicalHoleCompletedMassCorrection_inner_eq_valueL2
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : NNReal)
    (u v : costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α) :
    inner ℝ
      (costaArticlePhysicalHoleCompletedMassCorrection hHM ε hε hεatlas hεnormal α u) v =
    inner ℝ
      (costaArticlePhysicalHoleCompletedValueL2 hHM ε hε hεatlas hεnormal α u)
      (costaArticlePhysicalHoleCompletedValueL2 hHM ε hε hεatlas hεnormal α v) := by
  rw [costaArticlePhysicalHoleCompletedMassCorrection_eq_adjoint_comp,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]

/-- On the actual Costa energy completion, being a fixed vector of the
shifted mass correction is equivalent to the weak equation obtained by
testing against every completion vector. The equation keeps the physical
flat-area L² value map and the article's positive shift explicit. -/
theorem costaArticlePhysicalHoleCompletedMassCorrection_fixed_iff_weakEquation
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : NNReal)
    (U : costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α) :
    ((costaCompactifiedPotentialSup + 1) •
      costaArticlePhysicalHoleCompletedMassCorrection hHM ε hε hεatlas hεnormal α U = U) ↔
      ∀ v : costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α,
        inner ℝ U v = (costaCompactifiedPotentialSup + 1) *
          inner ℝ
            (costaArticlePhysicalHoleCompletedValueL2 hHM ε hε hεatlas hεnormal α U)
            (costaArticlePhysicalHoleCompletedValueL2 hHM ε hε hεatlas hεnormal α v) := by
  constructor
  · intro hfixed v
    have h := congrArg (fun x : costaArticlePhysicalHoleEnergyCompletion
        hHM ε hε hεatlas hεnormal α => inner ℝ x v) hfixed
    rw [real_inner_smul_left,
      costaArticlePhysicalHoleCompletedMassCorrection_inner_eq_valueL2] at h
    exact h.symm
  · intro hweak
    apply ext_inner_right ℝ
    intro v
    rw [real_inner_smul_left,
      costaArticlePhysicalHoleCompletedMassCorrection_inner_eq_valueL2]
    exact (hweak v).symm

/-- An actual homogeneous Costa Jacobi--Robin source satisfies the weak
shifted Jacobi equation against every vector in the energy completion, for
all sufficiently small holes. This combines the derived Green identity with
the fixed-point/weak-equation equivalence above. -/
theorem costaArticlePhysicalHoleClassicalKernel_satisfies_weakEquation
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
        ∃ hεnormal : ε < costaBoundaryNormalRadius hHM,
          ∃ hεatlas : ε < costaBoundaryAtlasRadius hHM,
            ∀ v : costaArticlePhysicalHoleEnergyCompletion hHM ε hε
                hεatlas hεnormal α,
              inner ℝ
                (costaArticlePhysicalHoleEnergyCompletionEmbedding hHM ε hε
                  hεatlas hεnormal α ⟨u⟩) v =
              (costaCompactifiedPotentialSup + 1) *
                inner ℝ
                  (costaArticlePhysicalHoleCompletedValueL2 hHM ε hε
                    hεatlas hεnormal α
                    (costaArticlePhysicalHoleEnergyCompletionEmbedding hHM ε hε
                      hεatlas hεnormal α ⟨u⟩))
                  (costaArticlePhysicalHoleCompletedValueL2 hHM ε hε
                    hεatlas hεnormal α v) := by
  obtain ⟨ε₀, hε₀, hfixed⟩ :=
    costaArticlePhysicalHoleCompletedMassCorrection_fixed_of_classical_globalGreen hHM
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall hεop hεvalue α hα u hJ hR
  let hεnormal : ε < costaBoundaryNormalRadius hHM :=
    hεop.trans_le (costaWeightedRobinOperatorRadius_le hHM)
  let hεatlas : ε < costaBoundaryAtlasRadius hHM :=
    hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  have hf := hfixed ε hε hεsmall hεop hεvalue α hα u hJ hR
  refine ⟨hεnormal, hεatlas, ?_⟩
  intro v
  exact (costaArticlePhysicalHoleCompletedMassCorrection_fixed_iff_weakEquation
    hHM ε hε hεatlas hεnormal α
    (costaArticlePhysicalHoleEnergyCompletionEmbedding hHM ε hε hεatlas hεnormal α ⟨u⟩)).1 hf v

end SteklovLean.Costa


