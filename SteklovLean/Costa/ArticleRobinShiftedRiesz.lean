module

public import SteklovLean.Costa.ArticleRobinShiftedCompletion

@[expose] public section

/-! The fixed-hole shifted-energy completion represents every continuous
linear functional on its exact source carrier by one weak solution. -/

noncomputable section
set_option maxHeartbeats 1000000
namespace SteklovLean.Costa

open scoped NNReal

/-- Every continuous functional on the actual Costa energy source is represented
by a unique element of the shifted-energy completion. Testing against the
canonical embedded source is the weak variational identity for the actual
shifted Robin form. This does not yet show that every article `Y` datum induces
such a bounded functional, or identify the completion solution with a classical
Robin solution. -/
theorem costaArticlePhysicalHoleEnergyCompletion_weakSolution_existsUnique
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0)
    (L : costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α →L[ℝ] ℝ) :
    ∃! U : costaArticlePhysicalHoleEnergyCompletion
        hHM ε hε hεatlas hεnormal α,
      ∀ v : costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α,
        inner ℝ U
          (costaArticlePhysicalHoleEnergyCompletionEmbedding
            hHM ε hε hεatlas hεnormal α v) = L v := by
  let E := costaArticlePhysicalHoleEnergyCompletionEmbedding
    hHM ε hε hεatlas hεnormal α
  let Lc := L.fromCompletion
  let U := (InnerProductSpace.toDual ℝ
    (costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α)).symm Lc
  have hdense : DenseRange E := by
    simpa [E, costaArticlePhysicalHoleEnergyCompletionEmbedding] using
      (UniformSpace.Completion.denseRange_coe
        (α := costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α))
  have hUrep : ∀ v : costaArticlePhysicalHoleEnergySource
      hHM ε hε hεatlas hεnormal α,
      inner ℝ U (E v) = L v := by
    intro v
    rw [InnerProductSpace.toDual_symm_apply]
    change Lc (E v) = L v
    simpa [Lc, E, costaArticlePhysicalHoleEnergyCompletionEmbedding] using
      ContinuousLinearMap.fromCompletion_apply_coe L v
  refine ⟨U, hUrep, ?_⟩
  intro V hV
  have hfun : (innerSL ℝ V :
      costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α → ℝ) =
      innerSL ℝ U := hdense.equalizer
        (innerSL ℝ V).continuous (innerSL ℝ U).continuous (by
          ext v
          exact (hV v).trans (hUrep v).symm)
  have hinner : innerSL ℝ V = innerSL ℝ U := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrFun hfun v
  exact innerSL_inj.mp hinner

end SteklovLean.Costa
