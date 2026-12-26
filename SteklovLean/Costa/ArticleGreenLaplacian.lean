module

public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.Costa.ArticleGreenShift

@[expose] public section

/-! Reduction of the physical Jacobi–Robin Green identity to the flat
Laplacian integration-by-parts identity. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace SteklovLean.Costa
open MeasureTheory
open scoped NNReal

/-- The boundary term in the flat integration-by-parts formula expressed
using the actual metric normal and Riemannian boundary measure. -/
def costaArticlePhysicalHoleLaplacianParts
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) : Prop :=
  ∀ v : CostaPhysicalHoleWeightedSource hHM ε hε α,
    (∫ q, ((u.val.2.1 q 1) * (v.val.2.1 q 1) +
      (u.val.2.1 q Complex.I) * (v.val.2.1 q Complex.I))
        ∂costaPhysicalHoleFlatAreaMeasure ε) =
      -(∫ q, costaPhysicalHoleHolderTargetToContinuous hHM ε hε α
        (costaWeightedHoleLaplacian hHM ε hε α u) q *
          costaPhysicalHoleWeightedSourceValue hHM ε hε α v q
            ∂costaPhysicalHoleFlatAreaMeasure ε) +
      ∫ q, Real.exp (costaConformalLogFactor
        (costaPhysicalBoundaryToRegular hHM ε hεatlas q)) *
        costaWeightedSourceBoundaryMNormalReading hHM ε hε hεatlas α u q *
          costaWeightedSourceBoundaryValue hHM ε hε α v q
            ∂costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas

theorem costaArticlePhysicalHoleGreenIdentity_of_laplacianParts
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (hparts : costaArticlePhysicalHoleLaplacianParts hHM ε hε
      (hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)) α u) :
    costaArticlePhysicalHoleGreenIdentity hHM ε hε
      (hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)) α u
      (costaWeightedHoleJacobiContinuousOperator hHM ε hε α u)
      (costaWeightedSourceBoundaryRobinContinuousOperator hHM ε hε hεnormal α u) := by
  let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  let μ := costaPhysicalHoleFlatAreaMeasure ε
  let ν := costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas
  let U := costaPhysicalHoleWeightedSourceValue hHM ε hε α u
  let L := costaPhysicalHoleHolderTargetToContinuous hHM ε hε α
    (costaWeightedHoleLaplacian hHM ε hε α u)
  let P := costaPhysicalHolePotential ε
  let E : C(CostaPhysicalHoleBoundary ε, ℝ) :=
    costaArticlePhysicalHoleShiftedRobinExponential hHM ε hε hεatlas
  let N := costaWeightedSourceBoundaryMNormalReading hHM ε hε hεatlas α u
  let b := costaWeightedSourceBoundaryValue hHM ε hε α u
  intro v
  let V := costaPhysicalHoleWeightedSourceValue hHM ε hε α v
  let c := costaWeightedSourceBoundaryValue hHM ε hε α v
  have heq : (∫ q, (costaWeightedHoleJacobiContinuousOperator hHM ε hε α u q -
      P q * U q) * V q ∂μ) = ∫ q, L q * V q ∂μ := by
    congr 1
    funext q
    rw [costaWeightedHoleJacobiContinuousOperator_apply]
    dsimp [L, P, U]
    change ((L q + P q * U q) - P q * U q) * V q = L q * V q
    ring
  have hb : (∫ q, E q * (costaWeightedSourceBoundaryRobinContinuousOperator
      hHM ε hε hεnormal α u q - ε⁻¹ * b q) * c q ∂ν) =
      ∫ q, E q * N q * c q ∂ν := by
    congr 1
    funext q
    rw [costaWeightedSourceBoundaryRobinContinuousOperator_apply]
    dsimp [costaWeightedSourceBoundaryRobinReading, N, b]
    ring
  change (∫ q, _ ∂μ) = - (∫ q, (_ - P q * U q) * V q ∂μ) +
    ∫ q, E q * (_ - ε⁻¹ * b q) * c q ∂ν
  rw [heq, hb]
  exact hparts v

end SteklovLean.Costa
