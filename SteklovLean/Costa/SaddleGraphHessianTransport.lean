module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.MeasureTheory.Function.L2Space
public import SteklovLean.Costa.LocalImmersion

@[expose] public section

/-!
# Transport of harmonicity to the actual saddle height Hessian

The scalar composition height ∘ horizontalCoordinate is proved equal to the
actual vertical parametrization as a germ. The chain rule and harmonicity
then give the sum of height Hessians in the two transported directions.
-/
noncomputable section
namespace SteklovLean.Costa
open Filter InnerProductSpace
open scoped Topology


lemma saddleGraphHeight_comp_horizontal_eventuallyEq :
    (saddleGraphHeight ∘ saddleHorizontalCoordinate) =ᶠ[𝓝 omega]
      (fun z ↦ saddleParametrization z 2) := by
  filter_upwards [saddleHorizontalChart.open_source.mem_nhds
    omega_mem_saddleHorizontalChart_source] with z hz
  have h := congrFun (saddleParametrization_eq_graph hz) 2
  simpa [Function.comp_apply] using h.symm


end SteklovLean.Costa
