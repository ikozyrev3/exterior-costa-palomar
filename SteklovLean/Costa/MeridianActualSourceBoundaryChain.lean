module

public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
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
public import SteklovLean.Costa.ChallengeRobinTrace

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- At a physical boundary point represented in an assembled GT chart, the
actual source derivative equals s times the one-sided chart gradient applied
to the inverse-chart image of the physical tangent vector. -/
theorem costaActualGTChartAssembly_source_boundary_chain
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (K : CostaGTFlatObliqueControls) :
    ∃ δ > 0, ∀ s (hs : 0 < s), s < δ → ∀ hr : s < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H s hs hr
      letI := costaExteriorChartedSpace_isManifold H s hs hr
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H s hs α u t₀ K)
        (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare)
        (p : costaRegularExteriorSet s), p.val ∈ frontier (costaPhysicalHoleDomain s) →
        p.val = costaTorusProjection (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart a) →
        ∀ v : Plane,
          let V : ℂ := mfderiv SurfaceModel 𝓘(ℝ, ℂ)
            (Subtype.val : costaRegularExteriorSet s → CostaParameterTorus) p v
          let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
            W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound a ha
          mvfderiv SurfaceModel (fun q : costaRegularExteriorSet s =>
            costaChallengeWeightedValue H s hs α u q.val) p v =
              s * W.problem.solutionGradient a (E.symm V) := by
  obtain ⟨δ,hδ,hjet⟩ := costaChallenge_exterior_boundary_jet H
  refine ⟨δ,hδ,?_⟩
  intro s hs he hr
  letI := costaExteriorChartedSpace H s hs hr
  letI := costaExteriorChartedSpace_isManifold H s hs hr
  intro u t₀ W a ha p hp hpoint v V E
  have hclosed := costaGTPhysicalArticleMap_mem_closedLift s W.rho W.delta W.rho_pos W.delta_pos
    W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed a ha
  have hcarrier : costaPhysicalHoleClosedReading s
      ⟨costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart a,hclosed⟩ = costaExteriorCarrier s p := by
    apply Subtype.ext
    exact hpoint.symm
  have hgrad := costaActualGTWeightedSourceLocalSolution_fderivWithin_eq_pullback H s hs α u
    W.gamma t₀ W.rho W.delta W.chart W.rho_pos W.delta_pos W.rho_eq W.delta_small
    W.level_closed W.level_interior a ha
  have hE : fderiv ℝ (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart) a (E.symm V) = V :=
    E.apply_symm_apply V
  calc
    mvfderiv SurfaceModel (fun q : costaRegularExteriorSet s =>
        costaChallengeWeightedValue H s hs α u q.val) p v =
      u.val.2.1 (costaExteriorCarrier s p) V := hjet s hs he hr p hp α u v
    _ = s * W.problem.solutionGradient a (E.symm V) := by
      rw [W.problem_gradient_eq]
      change u.val.2.1 (costaExteriorCarrier s p) V = s *
        fderivWithin ℝ (costaActualGTWeightedSourceLocalSolution H s hs α u W.gamma t₀ W.rho W.chart)
          costaGTOuterHalfSquare a (E.symm V)
      rw [hgrad,ContinuousLinearMap.comp_apply,hE]
      rw [openLiftReading_mem _ _ _ ⟨_,hclosed⟩,hcarrier]
      simp [ne_of_gt hs]

end SteklovLean.Costa
