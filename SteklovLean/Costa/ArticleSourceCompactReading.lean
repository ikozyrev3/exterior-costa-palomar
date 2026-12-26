module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.Costa.WeightedHoleJacobiReading

@[expose] public section

/-! Compactness of the actual weighted source value on a fixed physical hole. -/
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
namespace SteklovLean.Costa

open Metric Filter
open scoped Topology NNReal BoundedContinuousFunction

attribute [local instance] weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

/-- The weighted source value, read in the uniform topology. -/
def costaWeightedSourceBoundedReading
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) :
    CostaPhysicalHoleWeightedSource hHM ε hε α →ₗ[ℝ] (CostaPhysicalHoleCarrier ε →ᵇ ℝ) where
  toFun u := BoundedContinuousFunction.mkOfCompact
    (costaWeightedSourceValueContinuousOperator hHM ε hε α u)
  map_add' u v := by
    ext q
    exact congrArg (fun f : C(CostaPhysicalHoleCarrier ε, ℝ) => f q)
      ((costaWeightedSourceValueContinuousOperator hHM ε hε α).map_add u v)
  map_smul' c u := by
    ext q
    exact congrArg (fun f : C(CostaPhysicalHoleCarrier ε, ℝ) => f q)
      ((costaWeightedSourceValueContinuousOperator hHM ε hε α).map_smul c u)


end SteklovLean.Costa
