module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.MeridianActualChartJets
public import SteklovLean.Costa.PlanarChartRegularity

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set
open scoped NNReal
set_option maxHeartbeats 4000000

/-- The gradient reconstructed from actual chart jets is exactly the physical
source gradient on the closed carrier, including the flat boundary. -/
theorem costaActualGTChart_physicalGradient_eq_source
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (K : CostaGTFlatObliqueControls)
    (s : ℝ) (hs : 0 < s) (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K)
    (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare) :
    let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
    let hz := costaGTPhysicalArticleMap_mem_closedLift s W.rho W.delta W.rho_pos W.delta_pos
      W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed a ha
    let p := costaPhysicalHoleClosedReading s ⟨ψ a,hz⟩
    let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
      W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound a ha
    costaGTPhysicalGradientFromJet s E (W.problem.solutionGradient a) = u.val.2.1 p := by
  intro ψ hz p E
  let A := openLiftReading (costaPhysicalHoleClosedLift s)
    (costaPhysicalHoleClosedReading s) u.val.2.1
  have hA : A (ψ a) = u.val.2.1 p :=
    openLiftReading_mem (costaPhysicalHoleClosedLift s) (costaPhysicalHoleClosedReading s)
      u.val.2.1 ⟨ψ a,hz⟩
  have hgrad := costaActualGTWeightedSourceLocalSolution_fderivWithin_eq_pullback H s hs α u
    W.gamma t₀ W.rho W.delta W.chart W.rho_pos W.delta_pos W.rho_eq W.delta_small
    W.level_closed W.level_interior a ha
  ext z
  rw [← hA,costaGTPhysicalGradientFromJet_apply,W.problem_gradient_eq]
  change s * fderivWithin ℝ
    (costaActualGTWeightedSourceLocalSolution H s hs α u W.gamma t₀ W.rho W.chart)
      costaGTOuterHalfSquare a (E.symm z) = A (ψ a) z
  rw [hgrad,ContinuousLinearMap.comp_apply]
  have he : fderiv ℝ ψ a (E.symm z) = z := E.apply_symm_apply z
  rw [he]
  change s * (s⁻¹ * A (ψ a) z) = A (ψ a) z
  simp [ne_of_gt hs]

/-- The reconstructed physical gradient has the source-norm bound uniformly
on every assembled closed GT chart. -/
theorem costaActualGTChart_physicalGradient_norm_le
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (K : CostaGTFlatObliqueControls)
    (s : ℝ) (hs : 0 < s) (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K)
    (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare) :
    let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
      W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound a ha
    ‖costaGTPhysicalGradientFromJet s E (W.problem.solutionGradient a)‖ ≤ ‖u‖ := by
  intro E
  rw [costaActualGTChart_physicalGradient_eq_source H α K s hs u t₀ W a ha]
  exact costaPhysicalHoleWeightedSource_gradient_norm_le H s hs α u _

end SteklovLean.Costa
