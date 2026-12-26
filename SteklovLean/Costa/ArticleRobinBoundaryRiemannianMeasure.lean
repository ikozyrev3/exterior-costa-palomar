module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import SteklovLean.Costa.ArticleRobinSymmetry
public import SteklovLean.MeasureFinite

@[expose] public section

/-! The canonical Riemannian volume on the actual physical-hole boundary.
The metric is the previously constructed induced flat boundary metric.  This
provides its independent chart-density measure; comparison with the article
curve's parametric arclength measure is a separate change-of-variables step. -/

noncomputable section
set_option linter.style.haveILetI false
namespace SteklovLean.Costa

open MeasureTheory Manifold Bundle
open scoped Topology ContDiff ENNReal NNReal

/-- The one-dimensional model basis used to normalize the canonical
Riemannian volume of the Costa physical-hole boundary. -/
def costaPhysicalHoleBoundaryVolumeBasis : Module.Basis Unit ℝ ℝ :=
  Module.Basis.singleton Unit ℝ

/-- The Riemannian volume measure of the actual physical-hole boundary for
the induced flat metric.  Its source is the geometric frontier subtype, and
its density is constructed from the tangent metric in every boundary chart. -/
def costaPhysicalHoleBoundaryRiemannianMeasure
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM) :
    Measure (CostaPhysicalHoleBoundary ε) := by
  letI := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  letI := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  letI := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  letI := costaBoundaryFlatContinuousRiemannianBundle hHM ε hε hεatlas
  exact SteklovLean.riemannianMeasure (I := 𝓘(ℝ, ℝ))
    (M := CostaPhysicalHoleBoundary ε) (volume : Measure ℝ)
    costaPhysicalHoleBoundaryVolumeBasis

/-- On every actual boundary chart, the canonical measure has precisely the
square-root metric-density formula supplied by the general Riemannian-volume
construction. -/
theorem costaPhysicalHoleBoundaryRiemannianMeasure_restrict_chart
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (q : CostaPhysicalHoleBoundary ε) :
    letI := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
    letI := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
    letI := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
    letI := costaBoundaryFlatContinuousRiemannianBundle hHM ε hε hεatlas
    (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas).restrict
        (chartAt ℝ q).source =
      (Measure.map (extChartAt 𝓘(ℝ, ℝ) q).symm
        ((volume.withDensity (SteklovLean.riemannianChartDensity
          (𝓘(ℝ, ℝ)) costaPhysicalHoleBoundaryVolumeBasis q)).restrict
            (extChartAt 𝓘(ℝ, ℝ) q).target)).restrict (chartAt ℝ q).source := by
  letI := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  letI := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  letI := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  letI := costaBoundaryFlatContinuousRiemannianBundle hHM ε hε hεatlas
  change (SteklovLean.riemannianMeasure (I := 𝓘(ℝ, ℝ))
      (M := CostaPhysicalHoleBoundary ε) (volume : Measure ℝ)
      costaPhysicalHoleBoundaryVolumeBasis).restrict (chartAt ℝ q).source = _
  exact SteklovLean.riemannianMeasure_restrict (I := 𝓘(ℝ, ℝ))
    (M := CostaPhysicalHoleBoundary ε) (volume : Measure ℝ)
    costaPhysicalHoleBoundaryVolumeBasis q

/-- The canonical boundary volume is finite for each fixed small-hole
geometry: the physical frontier is compact and Riemannian volume is finite on
compact sets. -/
theorem costaPhysicalHoleBoundaryRiemannianMeasure_isFinite
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM) :
    IsFiniteMeasure (costaPhysicalHoleBoundaryRiemannianMeasure
      hHM ε hε hεatlas) := by
  letI := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  letI := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  letI := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  letI := costaBoundaryFlatContinuousRiemannianBundle hHM ε hε hεatlas
  letI : IsFiniteMeasureOnCompacts
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas) := by
    change IsFiniteMeasureOnCompacts
      (SteklovLean.riemannianMeasure (I := 𝓘(ℝ, ℝ))
        (M := CostaPhysicalHoleBoundary ε) (volume : Measure ℝ)
        costaPhysicalHoleBoundaryVolumeBasis)
    exact SteklovLean.isFiniteMeasureOnCompacts_riemannianMeasure
      (I := 𝓘(ℝ, ℝ)) (M := CostaPhysicalHoleBoundary ε)
      (volume : Measure ℝ) costaPhysicalHoleBoundaryVolumeBasis
  exact ⟨isCompact_univ.measure_lt_top⟩

/-- The actual article Robin quadratic density is integrable against the
independently constructed Riemannian boundary measure and has nonnegative
integral.  This is the boundary-form sign needed in the shifted energy
estimate. -/
theorem costaArticleRobinBoundaryQuadraticDensity_rie_integrable_nonneg
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    letI := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
    letI := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
    letI := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
    letI := costaBoundaryFlatContinuousRiemannianBundle hHM ε hε hεatlas
    let μ := costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas
    Integrable (costaArticleRobinBoundaryQuadraticDensity
      hHM ε hε hεatlas α u) μ ∧
      0 ≤ ∫ q, costaArticleRobinBoundaryQuadraticDensity
        hHM ε hε hεatlas α u q ∂μ := by
  letI := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  letI := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  letI := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  letI := costaBoundaryFlatContinuousRiemannianBundle hHM ε hε hεatlas
  let μ := costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas
  have hμcompact : IsFiniteMeasureOnCompacts μ := by
    change IsFiniteMeasureOnCompacts
      (SteklovLean.riemannianMeasure (I := 𝓘(ℝ, ℝ))
        (M := CostaPhysicalHoleBoundary ε) (volume : Measure ℝ)
        costaPhysicalHoleBoundaryVolumeBasis)
    exact SteklovLean.isFiniteMeasureOnCompacts_riemannianMeasure
      (I := 𝓘(ℝ, ℝ)) (M := CostaPhysicalHoleBoundary ε)
      (volume : Measure ℝ) costaPhysicalHoleBoundaryVolumeBasis
  letI : IsFiniteMeasureOnCompacts μ := hμcompact
  have hcontinuous : Continuous
      (costaArticleRobinBoundaryQuadraticDensity hHM ε hε hεatlas α u) := by
    change Continuous (fun q => ε⁻¹ * Real.exp
      (costaConformalLogFactor
        (costaPhysicalBoundaryToRegular hHM ε hεatlas q)) *
      (costaWeightedSourceBoundaryValue hHM ε hε α u q) ^ 2)
    exact (continuous_const.mul
      (Real.continuous_exp.comp
        (contMDiff_costaConformalLogFactor.continuous.comp
          (contMDiff_costaPhysicalBoundaryToRegular hHM ε hε hεatlas).continuous))).mul
      ((costaWeightedSourceBoundaryValue hHM ε hε α u).continuous.pow 2)
  have hintOn : IntegrableOn
      (costaArticleRobinBoundaryQuadraticDensity hHM ε hε hεatlas α u)
      Set.univ μ :=
    hcontinuous.continuousOn.integrableOn_compact (μ := μ) isCompact_univ
  have hint : Integrable
      (costaArticleRobinBoundaryQuadraticDensity hHM ε hε hεatlas α u) μ :=
    integrableOn_univ.mp hintOn
  refine ⟨hint, ?_⟩
  exact integral_nonneg (fun q =>
    costaArticleRobinBoundaryQuadraticDensity_nonneg
      hHM ε hε hεatlas α u q)


end SteklovLean.Costa
