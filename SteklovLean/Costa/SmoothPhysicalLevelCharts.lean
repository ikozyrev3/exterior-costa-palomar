module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Costa.GlobalSmoothness

@[expose] public section

/-! Intrinsic smooth compatibility of physical level charts on the actual
quotient torus. The smoothness of a covering inverse is proved from the
verified local lattice-translation description of its readout. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set Manifold
open scoped Topology ContDiff Manifold

lemma contMDiffAt_costa_cover_inverse
    (p : OpenPartialHomeomorph ℂ CostaParameterTorus)
    (hp : (p : ℂ → CostaParameterTorus) = costaTorusProjection)
    (q : CostaParameterTorus) (hq : q ∈ p.target) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ p.symm q := by
  have hout : costaTorusProjection (Quotient.out q) = q := Quotient.out_eq q
  have hc : ContinuousAt (fun w => p.symm (costaTorusProjection w)) (Quotient.out q) := by
    have hq' : costaTorusProjection (Quotient.out q) ∈ p.target := hout.symm ▸ hq
    exact (p.symm.continuousAt hq').comp
      isCoveringMap_costaTorusProjection.continuous.continuousAt
  have htarget : ∀ᶠ w in 𝓝 (Quotient.out q), costaTorusProjection w ∈ p.target := by
    apply isCoveringMap_costaTorusProjection.continuous.continuousAt.preimage_mem_nhds
    rw [hout]
    exact p.open_target.mem_nhds hq
  have hproj : (costaTorusProjection ∘ fun w => p.symm (costaTorusProjection w)) =ᶠ[𝓝 (Quotient.out q)]
      (costaTorusProjection ∘ fun w : ℂ => w) := by
    filter_upwards [htarget] with w hw
    change costaTorusProjection (p.symm (costaTorusProjection w)) = costaTorusProjection w
    simpa only [hp] using p.right_inv hw
  obtain ⟨l, _, hl⟩ := costa_lifts_eventually_translation hc continuousAt_id hproj
  have hs : ContDiffAt ℝ ∞ (fun w => p.symm (costaTorusProjection w)) (Quotient.out q) :=
    (show ContDiffAt ℝ ∞ (fun w : ℂ => w + (l : ℂ)) (Quotient.out q) by fun_prop).congr_of_eventuallyEq hl
  apply contMDiffAt_iff.mpr
  refine ⟨p.symm.continuousAt hq, ?_⟩
  apply ContDiffAt.contDiffWithinAt
  change ContDiffAt ℝ ∞ (fun w => p.symm ((costaTorusChart q).symm w)) (costaTorusChart q q)
  rw [costaTorusChart_symm, costaTorusChart_apply]
  exact hs


end SteklovLean.Costa
