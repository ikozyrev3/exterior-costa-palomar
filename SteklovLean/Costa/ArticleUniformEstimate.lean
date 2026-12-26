module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.Costa.WeightedRobinContinuousOperator

@[expose] public section

/-! The first conclusion of Costa's uniform proposition, stated with the
article's sum-form source and target expressions. -/

noncomputable section
namespace SteklovLean.Costa

open scoped NNReal
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 4000000

/-- The continuous Robin readout used by the actual operator is the reading
that defines Costa's geometric Robin residual. -/
lemma costaWeightedRobinContinuousOperator_is_article_reading
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleBoundary ε) :
    costaWeightedSourceBoundaryRobinContinuousOperator hHM ε hε hεnormal α u q =
      costaWeightedSourceBoundaryRobinReading hHM ε hε
        (hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)) α u q :=
  costaWeightedSourceBoundaryRobinContinuousOperator_apply hHM ε hε hεnormal α u q


end SteklovLean.Costa
