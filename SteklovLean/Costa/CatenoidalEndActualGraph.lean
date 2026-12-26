module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Costa.CatenoidalEndInversionAdapter
public import SteklovLean.Costa.RegularEndGraphs

@[expose] public section

/-! The inverse half-period chart identifies the actual Costa immersion with
its graph in the compactified catenoidal end coordinate. -/

noncomputable section
namespace SteklovLean.Costa

open Complex Filter Metric
open scoped Topology ComplexConjugate ContDiff


/-- The full Costa lower-end height agrees, after inversion, with its smooth
logarithmic graph model near the compactification point. -/
lemma costaLowerEndHeight_eventually_eq_inversionCoordinateHeight :
    ∀ᶠ y in 𝓝[≠] (0 : ℂ),
      costaLowerEndHeight (costaEndPlaneCoordinate.symm (endInversion y)) =
        endInversionCoordinateHeight (-costaCatenoidLogCoefficient) 0
          costaHalfInvertedGraphCorrection y := by
  have hmodel : ∀ᶠ y in 𝓝[≠] (0 : ℂ),
      costaHalfGraphHeight =ᶠ[𝓝 (endInversion y)]
        endInversionGraphHeight (-costaCatenoidLogCoefficient) 0
          costaHalfInvertedGraphCorrection :=
    tendsto_endInversion_nhdsWithin_cobounded.eventually
      (eventuallyEq_nhds_of_eventuallyEq_cobounded
        costaHalfGraphHeight_eventually_eq_endInversionGraphHeight)
  filter_upwards [hmodel, self_mem_nhdsWithin] with y hyModel hymem
  have hy : y ≠ 0 := by simpa using hymem
  have hval := hyModel.self_of_nhds
  change costaHalfGraphHeight (endInversion y) = _ at hval
  calc
    costaLowerEndHeight (costaEndPlaneCoordinate.symm (endInversion y)) =
      costaHalfGraphHeight (endInversion y) := by
        simp [costaLowerEndHeight, costaEndPlaneCoordinate.apply_symm_apply]
    _ = endInversionGraphHeight (-costaCatenoidLogCoefficient) 0
        costaHalfInvertedGraphCorrection (endInversion y) := hval
    _ = endInversionCoordinateHeight (-costaCatenoidLogCoefficient) 0
        costaHalfInvertedGraphCorrection y :=
      (endInversionCoordinateHeight_eq_sourceHeight hy
        (-costaCatenoidLogCoefficient) 0 costaHalfInvertedGraphCorrection).symm


end SteklovLean.Costa
