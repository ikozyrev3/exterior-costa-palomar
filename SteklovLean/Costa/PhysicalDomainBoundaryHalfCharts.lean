module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import SteklovLean.Costa.PhysicalHoleHolderTarget

@[expose] public section

/-! Boundary charts for the actual compact physical-hole carrier. The chart is
obtained by restricting the genuine torus normal form to the exterior side;
the model is the two-dimensional Euclidean half-space. -/

noncomputable section
namespace SteklovLean.Costa

open Set Manifold
open scoped Topology ContDiff Manifold Classical


/-- A point strictly above the physical level is an interior point of the
closed carrier, since the invariant level function is continuous. -/
lemma costaPhysicalHoleDomain_interior_of_strictScale
    (ε : ℝ) (q : CostaParameterTorus)
    (hq : ε < costaInvariantTorusSaddleScale q) :
    q ∈ interior (costaPhysicalHoleDomain ε) := by
  have hopen : IsOpen {p : CostaParameterTorus |
      ε < costaInvariantTorusSaddleScale p} :=
    isOpen_lt continuous_const costaInvariantTorusSaddleScale_continuous
  have hsubset : {p : CostaParameterTorus |
      ε < costaInvariantTorusSaddleScale p} ⊆ costaPhysicalHoleDomain ε := by
    intro p hp
    change ε < costaInvariantTorusSaddleScale p at hp
    exact hp.le
  have hqU : {p : CostaParameterTorus |
      ε < costaInvariantTorusSaddleScale p} ∈ 𝓝 q := hopen.mem_nhds hq
  exact (mem_interior_iff_mem_nhds).2 (Filter.mem_of_superset hqU hsubset)


end SteklovLean.Costa

section AxiomCheck


end AxiomCheck
