module

public import SteklovLean.Costa.ArticleGreenWeak
public import SteklovLean.Costa.ArticleLaplacianPartsFromGlobalGreen

@[expose] public section

/-! The proved physical-hole Green identity identifies every actual weighted
source with the Riesz solution of its true shifted volume and Robin forcing.
This is the classical-to-weak direction; it makes no regularity claim about
arbitrary vectors in the energy completion. -/

noncomputable section
set_option maxHeartbeats 3000000
namespace SteklovLean.Costa

/-- For all sufficiently small actual holes, each actual weighted Costa
source agrees in the energy completion with the canonical mixed weak solution
whose volume and boundary data are its actual Jacobi and Robin readings. The
identity uses the full-carrier Green theorem, with the article carrier,
physical measures, and operator readings retained. -/
theorem costaArticlePhysicalHoleActualSource_mixedWeakSolution_eq
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ (ε : ℝ) (hε : 0 < ε) (hεsmall : ε < ε₀),
          ∃ hεnormal : ε < costaBoundaryNormalRadius hHM,
            ∃ hεatlas : ε < costaBoundaryAtlasRadius hHM,
          ∀ (α : NNReal) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
            (m : ℝ) (hm : 0 < m)
            (hfactor : ∀ q : CostaPhysicalHoleBoundary ε,
              m ≤ Real.exp (costaConformalLogFactor
                (costaPhysicalBoundaryToRegular hHM ε hεatlas q))),
            costaArticlePhysicalHoleMixedWeakSolution hHM ε hε hεatlas hεnormal
              m hm hfactor α
              (costaArticleShiftedVolumeDatum hHM ε hε α u
                (costaWeightedHoleJacobiContinuousOperator hHM ε hε α u))
              (costaWeightedSourceBoundaryRobinContinuousOperator
                hHM ε hε hεnormal α u) =
            costaArticlePhysicalHoleEnergyCompletionEmbedding hHM ε hε hεatlas
              hεnormal α ⟨u⟩ := by
  obtain ⟨ε₀, hε₀, _hε₀normal, hgreen⟩ :=
    costaArticlePhysicalHoleGreenIdentity_of_globalGreen hHM
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall
  let hεnormal : ε < costaBoundaryNormalRadius hHM := hεsmall.trans_le _hε₀normal
  let hεatlas : ε < costaBoundaryAtlasRadius hHM :=
    hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  refine ⟨hεnormal, hεatlas, ?_⟩
  intro α u m hm hfactor
  exact costaArticleGreen_weakSolution_eq hHM ε hε hεatlas hεnormal m hm
    hfactor α u
    (costaWeightedHoleJacobiContinuousOperator hHM ε hε α u)
    (costaWeightedSourceBoundaryRobinContinuousOperator hHM ε hε hεnormal α u)
    (hgreen ε hε hεsmall α u)

end SteklovLean.Costa


