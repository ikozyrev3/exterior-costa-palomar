module

public import SteklovLean.Costa.ArticleEnergyL2

@[expose] public section

/-! The completed mass correction factors through the actual physical L²
value and its Hilbert adjoint. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace SteklovLean.Costa
open scoped NNReal

noncomputable def costaArticlePhysicalHoleCompletedValueL2
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0) :
    costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α →L[ℝ]
      MeasureTheory.Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure ε) :=
  (costaArticlePhysicalHoleEnergyValueL2 hHM ε hε hεatlas hεnormal α).fromCompletion

theorem costaArticlePhysicalHoleCompletedValueL2_apply
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (u : costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α) :
    costaArticlePhysicalHoleCompletedValueL2 hHM ε hε hεatlas hεnormal α
      (costaArticlePhysicalHoleEnergyCompletionEmbedding hHM ε hε hεatlas hεnormal α u) =
      costaPhysicalHoleValueL2 ε
        (costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource) := by
  change (costaArticlePhysicalHoleEnergyValueL2 hHM ε hε hεatlas hεnormal α).fromCompletion
    (u : UniformSpace.Completion _) = _
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

theorem costaArticlePhysicalHoleCompletedMassCorrection_eq_adjoint_comp
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0) :
    costaArticlePhysicalHoleCompletedMassCorrection hHM ε hε hεatlas hεnormal α =
      (ContinuousLinearMap.adjoint (costaArticlePhysicalHoleCompletedValueL2
        hHM ε hε hεatlas hεnormal α)).comp
        (costaArticlePhysicalHoleCompletedValueL2 hHM ε hε hεatlas hεnormal α) := by
  let E := costaArticlePhysicalHoleEnergyCompletionEmbedding hHM ε hε hεatlas hεnormal α
  let T := costaArticlePhysicalHoleCompletedMassCorrection hHM ε hε hεatlas hεnormal α
  let V := costaArticlePhysicalHoleCompletedValueL2 hHM ε hε hεatlas hεnormal α
  have hd : DenseRange E := UniformSpace.Completion.denseRange_coe
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  change inner ℝ (T u) v = inner ℝ ((ContinuousLinearMap.adjoint V) (V u)) v
  rw [ContinuousLinearMap.adjoint_inner_left]
  refine hd.induction_on u ?_ ?_
  · exact isClosed_eq ((T.continuous.inner continuous_const))
      ((V.continuous.inner continuous_const))
  · intro a
    refine hd.induction_on v ?_ ?_
    · exact isClosed_eq (continuous_const.inner continuous_id)
        (continuous_const.inner V.continuous)
    · intro b
      change inner ℝ (T (E a)) (E b) = inner ℝ (V (E a)) (V (E b))
      dsimp only [T, V, E]
      rw [costaArticlePhysicalHoleCompletedMassCorrection_apply,
        costaArticlePhysicalHoleCompletedValueL2_apply,
        costaArticlePhysicalHoleCompletedValueL2_apply,
        costaArticlePhysicalHoleMassCorrection_weakEquation,
        costaPhysicalHoleValueL2_inner]

/-- Compactness of the physical energy-to-L² inclusion suffices for
compactness of the completed mass correction. -/
theorem costaArticlePhysicalHoleCompletedMassCorrection_isCompact_of_valueL2
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (hV : IsCompactOperator (costaArticlePhysicalHoleCompletedValueL2
      hHM ε hε hεatlas hεnormal α)) :
    IsCompactOperator (costaArticlePhysicalHoleCompletedMassCorrection
      hHM ε hε hεatlas hεnormal α) := by
  rw [costaArticlePhysicalHoleCompletedMassCorrection_eq_adjoint_comp]
  exact hV.clm_comp (ContinuousLinearMap.adjoint
    (costaArticlePhysicalHoleCompletedValueL2 hHM ε hε hεatlas hεnormal α))

end SteklovLean.Costa
