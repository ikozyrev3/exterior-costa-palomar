module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.RegularEndGraphs

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Topology

/-- The graph profile in the unscaled coordinates of the Challenge surface. -/
def costaUnscaledEndProfile (ε : ℝ) (f : CostaEndPlane → ℝ) (x : CostaEndPlane) : ℝ :=
  ε⁻¹ * f (ε • x)

/-- Rescaling a graph also rescales its horizontal parameter. -/
theorem costaEndGraphPoint_unscale (ε : ℝ) (hε : 0 < ε)
    (f : CostaEndPlane → ℝ) (x : CostaEndPlane) :
    ε⁻¹ • costaEndGraphPoint f (ε • x) =
      costaEndGraphPoint (costaUnscaledEndProfile ε f) x := by
  ext i
  fin_cases i <;> simp [costaEndGraphPoint, costaUnscaledEndProfile, hε.ne']

/-- A graph chart for a positively scaled surface gives a chart for the
original surface, with the correct rescaled horizontal radius and profile. -/
theorem costaEndChart_unscale {M : Type*} [TopologicalSpace M]
    (X : M → CostaAmbient) (ε T : ℝ) (hε : 0 < ε)
    (f : CostaEndPlane → ℝ) (E : Set M)
    (chart : {x : CostaEndPlane | T < ‖x‖} ≃ₜ E)
    (hchart : ∀ x, ε • X (chart x).val = costaEndGraphPoint f x.val) :
    ∃ chart' : {x : CostaEndPlane | T / ε < ‖x‖} ≃ₜ E,
      ∀ x, X (chart' x).val = costaEndGraphPoint (costaUnscaledEndProfile ε f) x.val := by
  let U : Set CostaEndPlane := {x | T < ‖x‖}
  let V : Set CostaEndPlane := {x | T / ε < ‖x‖}
  let S : CostaEndPlane ≃ₜ CostaEndPlane := Homeomorph.smulOfNeZero ε hε.ne'
  have hpre : S ⁻¹' U = V := by
    ext x
    change (T < ‖ε • x‖) ↔ T / ε < ‖x‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε, div_lt_iff₀ hε]
    rw [mul_comm]
  have hsub : U ⊆ range S := subset_univ _ |>.trans (by simp)
  let L : V ≃ₜ U := (Homeomorph.setCongr hpre.symm).trans
    (S.isEmbedding.homeomorphOfSubsetRange hsub)
  have hL (x : V) : (L x).val = ε • x.val := by
    rfl
  refine ⟨L.trans chart,?_⟩
  intro x
  have h := hchart (L x)
  rw [hL] at h
  have he := congrArg (fun y : CostaAmbient => ε⁻¹ • y) h
  rw [smul_smul, inv_mul_cancel₀ hε.ne', one_smul, costaEndGraphPoint_unscale ε hε] at he
  exact he

open CostaChallenge Complex Filter Metric
open scoped ContDiff NNReal RealInnerProductSpace
set_option maxHeartbeats 2500000


end SteklovLean.Costa
