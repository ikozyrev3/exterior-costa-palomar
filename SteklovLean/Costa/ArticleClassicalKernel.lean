module

public import SteklovLean.Costa.ArticleVariationalKernel
public import SteklovLean.Costa.BoundedWeightedHoleJacobi

@[expose] public section

/-! The actual classical Jacobi and Robin readings imply membership in the
variational kernel when the physical Green identity is available. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace SteklovLean.Costa
open scoped NNReal

theorem costaArticlePhysicalHoleRobinPairing_kernel_of_classical
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεop : ε < costaWeightedRobinOperatorRadius hHM)
    (hεvalue : ε < costaWeightedSourceValueHolderRadius hHM)
    (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (hJ : costaWeightedHoleJacobi hHM ε hε hεvalue α hα u = 0)
    (hR : costaWeightedSourceBoundaryRobinContinuousOperator hHM ε hε
      (hεop.trans_le (costaWeightedRobinOperatorRadius_le hHM)) α u = 0)
    (hgreen : costaArticlePhysicalHoleGreenIdentity hHM ε hε
      (hεop.trans_le ((costaWeightedRobinOperatorRadius_le hHM).trans
        (costaBoundaryNormalRadius_le hHM))) α u
      (costaWeightedHoleJacobiContinuousOperator hHM ε hε α u)
      (costaWeightedSourceBoundaryRobinContinuousOperator hHM ε hε
        (hεop.trans_le (costaWeightedRobinOperatorRadius_le hHM)) α u)) :
    ∀ v : CostaPhysicalHoleWeightedSource hHM ε hε α,
      costaArticlePhysicalHoleRobinPairing hHM ε hε
        (hεop.trans_le ((costaWeightedRobinOperatorRadius_le hHM).trans
          (costaBoundaryNormalRadius_le hHM))) α u v = 0 := by
  let hnormal := hεop.trans_le (costaWeightedRobinOperatorRadius_le hHM)
  let hatlas := hnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  have hj : costaWeightedHoleJacobiContinuousOperator hHM ε hε α u = 0 := by
    rw [← costaWeightedHoleJacobi_read hHM ε hε hεvalue α hα u, hJ]
    exact map_zero _
  have hg : costaArticlePhysicalHoleGreenIdentity hHM ε hε hatlas α u 0 0 := by
    rw [hj, hR] at hgreen
    exact hgreen
  exact costaArticlePhysicalHoleRobinPairing_kernel_of_green
    hHM ε hε hatlas hnormal α u hg

end SteklovLean.Costa
