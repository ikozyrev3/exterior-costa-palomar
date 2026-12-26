module

public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import SteklovLean.Costa.WeightedOpenLiftSource

@[expose] public section

/-! Holder assembly for the exact second derivative of the actual catenoidal
normal-to-vertical correction. -/

noncomputable section
namespace SteklovLean.Costa

open Filter Metric
open scoped Topology ContDiff NNReal


def costaCatenoidalEndWeightedSourceChartReadout
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ψ : ℂ → ℂ)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (z : ℂ) : ℝ :=
  openLiftReading (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε)
    (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
    (ψ z)


end SteklovLean.Costa
end
