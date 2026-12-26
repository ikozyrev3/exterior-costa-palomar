module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import SteklovLean.WeakDeriv

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.ChartBridge
end SteklovLean.ChartBridge
namespace SteklovLean.ClosableManifold
end SteklovLean.ClosableManifold

@[expose] public section

/-!
# An unweighted chart-local `H²` predicate

This module combines the already fixed weak second-directional-derivative predicate with the
three Euclidean `L²` slots of a single chart reading.  It is a local, unweighted building block:
no comparison between chart transitions, no Riemannian-volume transport, and no weighted global
`W^(2,2)` space are claimed here.
-/

open MeasureTheory Set Bundle Filter
open scoped Manifold ENNReal Topology ContDiff

noncomputable section

namespace SteklovLean.ChartLocalH2

open SteklovLean SteklovLean.ChartBridge SteklovLean.ClosableManifold
open SteklovLean.WeakDeriv

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]


omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A compactly localized raw-Haar `L²` witness globalizes after multiplication by a continuous
cutoff whose topological support stays inside the displayed compact set.  The conclusion is
global only because the product vanishes outside that set; it does not turn the original `f`
into a global `L²` function or extend any weak derivative identity. -/
theorem memLp_mul_continuous_of_memLp_restrict_of_tsupport_subset
    {mu : Measure E} [mu.IsAddHaarMeasure] {f psi : E → ℝ} {K : Set E}
    (hf : MemLp f 2 (mu.restrict K)) (hK : IsCompact K) (hpsi : Continuous psi)
    (hpsisub : tsupport psi ⊆ K) : MemLp (fun x ↦ psi x * f x) 2 mu := by
  have hlocal : MemLp (fun x ↦ psi x * f x) 2 (mu.restrict K) :=
    WeakDeriv.memLp_mul_continuous_restrict_compact hf hK hpsi
  have hindicator : MemLp (K.indicator fun x ↦ psi x * f x) 2 mu :=
    (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr hlocal
  convert hindicator using 1
  ext x
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    have hpsi0 : psi x = 0 := by
      by_contra hne
      exact hx (hpsisub (subset_tsupport psi (Function.mem_support.mpr hne)))
    simp [hpsi0]


end SteklovLean.ChartLocalH2

section AxiomCheck


end AxiomCheck
