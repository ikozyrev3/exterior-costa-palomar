module

public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import SteklovLean.Costa.ArticleRobinBoundaryWeakForcing
public import SteklovLean.Costa.ArticleRobinShiftedYWeak

@[expose] public section

/-! The mixed fixed-hole resolvent, bundled as a canonical weak solution. -/

noncomputable section
set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false
namespace SteklovLean.Costa

open MeasureTheory
open scoped NNReal

/-- The continuous functional formed by adding actual flat-area volume
forcing to actual Riemannian Robin-boundary forcing. -/
def costaArticlePhysicalHoleMixedForcing
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (m : ℝ) (hm : 0 < m)
    (hfactor : ∀ q : CostaPhysicalHoleBoundary ε,
      m ≤ Real.exp (costaConformalLogFactor
        (costaPhysicalBoundaryToRegular hHM ε hεatlas q)))
    (α : ℝ≥0)
    (f : C(CostaPhysicalHoleCarrier ε, ℝ))
    (g : C(CostaPhysicalHoleBoundary ε, ℝ)) :
    costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α →L[ℝ] ℝ :=
  costaArticlePhysicalHoleEnergyForcing hHM ε hε hεatlas hεnormal α f +
    costaArticlePhysicalHoleBoundaryForcing
      hHM ε hε hεatlas hεnormal m hm hfactor α g


/-- The canonical Riesz representative of the completed mixed forcing. -/
noncomputable def costaArticlePhysicalHoleMixedWeakSolution
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (m : ℝ) (hm : 0 < m)
    (hfactor : ∀ q : CostaPhysicalHoleBoundary ε,
      m ≤ Real.exp (costaConformalLogFactor
        (costaPhysicalBoundaryToRegular hHM ε hεatlas q)))
    (α : ℝ≥0)
    (f : C(CostaPhysicalHoleCarrier ε, ℝ))
    (g : C(CostaPhysicalHoleBoundary ε, ℝ)) :
    costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α := by
  let L := costaArticlePhysicalHoleMixedForcing
    hHM ε hε hεatlas hεnormal m hm hfactor α f g
  exact (InnerProductSpace.toDual ℝ
    (costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α)).symm
      L.fromCompletion

theorem costaArticlePhysicalHoleMixedWeakSolution_weakEquation
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (m : ℝ) (hm : 0 < m)
    (hfactor : ∀ q : CostaPhysicalHoleBoundary ε,
      m ≤ Real.exp (costaConformalLogFactor
        (costaPhysicalBoundaryToRegular hHM ε hεatlas q)))
    (α : ℝ≥0)
    (f : C(CostaPhysicalHoleCarrier ε, ℝ))
    (g : C(CostaPhysicalHoleBoundary ε, ℝ))
    (v : costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α) :
    inner ℝ (costaArticlePhysicalHoleMixedWeakSolution
        hHM ε hε hεatlas hεnormal m hm hfactor α f g)
      (costaArticlePhysicalHoleEnergyCompletionEmbedding
        hHM ε hε hεatlas hεnormal α v) =
      costaArticlePhysicalHoleMixedForcing
        hHM ε hε hεatlas hεnormal m hm hfactor α f g v := by
  rw [costaArticlePhysicalHoleMixedWeakSolution,
    InnerProductSpace.toDual_symm_apply]
  exact ContinuousLinearMap.fromCompletion_apply_coe _ _


end SteklovLean.Costa
