module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.ActualGTUniformProblemFamily
public import SteklovLean.Costa.ChallengeWeightedSource
public import SteklovLean.Costa.FlowArticleSection

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Manifold
open scoped NNReal Manifold ContDiff RealInnerProductSpace
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 20000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false

/-- Identify the closed-carrier article section with the actual weighted surface. -/
theorem costaActualGTChart_closedSection_eq_weightedSurface
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ε : ℝ) (hε : 0 < ε) (hscale : ε < costaArticleScaleRadius H)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H ε hε α)
    (t₀ : ℝ) (K : CostaGTFlatObliqueControls) (W : CostaActualGTChartAssembly H ε hε α u t₀ K)
    (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare)
    (hreg : costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart p ∈ costaRegularParameters) :
    let z := costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart p
    ∃ q : CostaArticleExteriorDomain ε, q.val.val = costaSquareProjection z ∧
      ε⁻¹ • costaArticleSectionKernel D (z,
        openLiftReading (costaPhysicalHoleClosedLift ε) (costaPhysicalHoleClosedReading ε)
          (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H ε) u.val.1) z) =
      costaChallengeWeightedSurface H ε hε α u D q := by
  intro z
  have hz : z ∈ costaPhysicalHoleClosedLift ε :=
    costaGTPhysicalArticleMap_mem_closedLift ε W.rho W.delta W.rho_pos W.delta_pos W.rho_eq
      W.delta_small W.gamma t₀ W.chart W.level_closed p hp
  let r : costaRegularTorusOpen := ⟨costaTorusProjection z,(mem_costaRegularTorusDomain z).mpr hreg⟩
  have hdom : r.val ∈ costaPhysicalHoleDomain ε := hz
  let q : CostaArticleExteriorDomain ε := ⟨r,(costaPhysicalHoleDomain_regular_iff H ε hscale r).mp hdom⟩
  have hv := costaChallengeWeightedValue_exterior H ε hε hscale α u q
  change costaChallengeWeightedValue H ε hε α u (costaSquareProjection z) =
    costaPhysicalHoleWeightedSourceValue H ε hε α u (costaPhysicalHoleClosedReading ε ⟨z,hz⟩) at hv
  have hread := openLiftReading_mem (costaPhysicalHoleClosedLift ε) (costaPhysicalHoleClosedReading ε)
    (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H ε) u.val.1) ⟨z,hz⟩
  change openLiftReading (costaPhysicalHoleClosedLift ε) (costaPhysicalHoleClosedReading ε)
    (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H ε) u.val.1) z =
      costaPhysicalHoleWeightedSourceValue H ε hε α u (costaPhysicalHoleClosedReading ε ⟨z,hz⟩) at hread
  refine ⟨q,rfl,?_⟩
  change ε⁻¹ • D.flow
    (openLiftReading (costaPhysicalHoleClosedLift ε) (costaPhysicalHoleClosedReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H ε) u.val.1) z /
      D.theta (costaSquareProjection z)) (D.position (costaSquareProjection z)) =
    ε⁻¹ • D.flow (costaChallengeWeightedValue H ε hε α u (costaSquareProjection z) /
      D.theta (costaSquareProjection z)) (D.position (costaSquareProjection z))
  rw [hread,hv]


end SteklovLean.Costa
