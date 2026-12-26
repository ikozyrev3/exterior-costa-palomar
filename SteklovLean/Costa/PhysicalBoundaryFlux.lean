module

public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.Costa.ArticleRobinBoundaryRiemannianMeasure
public import SteklovLean.Costa.WeightedRobinRegularity

@[expose] public section

/-! The conformal metric factor cancels the induced-metric scale in the
actual physical-boundary flux. -/
noncomputable section
namespace SteklovLean.Costa

open MeasureTheory
open scoped NNReal

/-- The article's conformal factor converts the actual metric conormal
reading exactly into the Euclidean flat-normal reading on the genuine
physical-hole boundary. -/
theorem costaPhysicalHoleBoundary_conformalFluxDensity_eq_flat
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (α : ℝ≥0)
    (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleBoundary ε) :
    Real.exp (costaConformalLogFactor
        (costaPhysicalBoundaryToRegular hHM ε hεatlas q)) *
      costaWeightedSourceBoundaryMNormalReading hHM ε hε hεatlas α u q *
      costaWeightedSourceBoundaryValue hHM ε hε α v q =
        costaWeightedSourceBoundaryFlatNormalReading hHM ε hε α u q *
          costaWeightedSourceBoundaryValue hHM ε hε α v q := by
  let p := costaPhysicalBoundaryToRegular hHM ε hεatlas q
  have hcancel : Real.exp (costaConformalLogFactor p) *
      costaBoundaryConormalScale hHM ε hεatlas q = 1 := by
    rw [costaBoundaryConormalScale_eq_exp_neg]
    rw [← Real.exp_add]
    simp [p]
  rw [costaWeightedSourceBoundaryMNormalReading]
  calc
    Real.exp (costaConformalLogFactor p) *
        (costaBoundaryConormalScale hHM ε hεatlas q *
          costaWeightedSourceBoundaryFlatNormalReading hHM ε hε α u q) *
        costaWeightedSourceBoundaryValue hHM ε hε α v q =
      (Real.exp (costaConformalLogFactor p) *
          costaBoundaryConormalScale hHM ε hεatlas q) *
        costaWeightedSourceBoundaryFlatNormalReading hHM ε hε α u q *
        costaWeightedSourceBoundaryValue hHM ε hε α v q := by ring
    _ = costaWeightedSourceBoundaryFlatNormalReading hHM ε hε α u q *
        costaWeightedSourceBoundaryValue hHM ε hε α v q := by
      rw [hcancel]
      ring

/-- The conformally weighted metric boundary term in `LaplacianParts` is
exactly the flat-normal flux, integrated against canonical Riemannian volume
on the actual frontier. -/
theorem costaPhysicalHoleBoundary_conformalFluxIntegral_eq_flat
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (α : ℝ≥0)
    (u v : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    (∫ q, Real.exp (costaConformalLogFactor
        (costaPhysicalBoundaryToRegular hHM ε hεatlas q)) *
      costaWeightedSourceBoundaryMNormalReading hHM ε hε hεatlas α u q *
      costaWeightedSourceBoundaryValue hHM ε hε α v q ∂
        costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas) =
    ∫ q, costaWeightedSourceBoundaryFlatNormalReading hHM ε hε α u q *
      costaWeightedSourceBoundaryValue hHM ε hε α v q ∂
        costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas := by
  apply integral_congr_ae
  filter_upwards with q
  exact costaPhysicalHoleBoundary_conformalFluxDensity_eq_flat
    hHM ε hε hεatlas α u v q

end SteklovLean.Costa
