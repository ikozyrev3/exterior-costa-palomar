module

public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.ActualGTUniformProblemFamily
public import SteklovLean.Costa.IndexExteriorBoundaryGeometry

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold
open scoped Topology ContDiff Manifold NNReal RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- Every point of the fixed GT boundary interval maps to an actual boundary
point of the physical exterior, for every assembled Costa chart. -/
theorem costaActualGTChartAssembly_boundary_points
    (H : HoffmanMeeks1985CostaEmbeddedness) (β : ℝ≥0) (Kflat : CostaGTFlatObliqueControls) :
    ∃ δ > 0, ∀ s (hs : 0 < s), s < δ → ∀ hr : s < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H s hs hr
      letI := costaExteriorChartedSpace_isManifold H s hs hr
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs β) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H s hs β u t₀ Kflat)
        (x : ℝ), x ∈ costaGTBoundaryInterval →
          (x,0) ∈ costaGTOuterHalfSquare ∧
          ∃ p : costaRegularExteriorSet s, SurfaceModel.IsBoundaryPoint p ∧
            p.val = costaTorusProjection (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart (x,0)) := by
  obtain ⟨a,ha,hgeom⟩ := costaPhysicalHoleBoundary_article_curve_arclength_chain_rule H
  obtain ⟨b,hb,hroot⟩ := saddleRescaledSphereLevel_existsUnique_radial_root
  refine ⟨min a (min b (costaPhysicalHoleFrontierRadius H)),
    lt_min ha (lt_min hb (costaPhysicalHoleFrontierRadius_pos H)),?_⟩
  intro s hs he hr
  letI := costaExteriorChartedSpace H s hs hr
  letI := costaExteriorChartedSpace_isManifold H s hs hr
  intro u t₀ W x hx
  have hsmallA : s < a := he.trans_le (min_le_left _ _)
  have hsmallB : s < b := he.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hf : s < costaPhysicalHoleFrontierRadius H := he.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨_,radius,_,hspec,_,hfront,_,_⟩ := hgeom s hs hsmallA W.direction W.direction_norm
  have hradius : W.boundaryRadius = radius := by
    funext t
    obtain ⟨_,_,hu⟩ := hroot s hs hsmallB (saddleUnitCircleDirection W.direction t)
      (saddleUnitCircleDirection_norm W.direction_norm t)
    exact (hu (W.boundaryRadius t) (W.boundaryRadius_spec t)).trans (hu (radius t) (hspec t)).symm
  have hgamma : W.gamma = saddleRescaledBoundaryArticleCoordinate s radius W.direction := by
    rw [W.gamma_eq,hradius]
  have hball : W.rho * x ∈ closedBall 0 (1 / 32 : ℝ) := by
    have hxabs : |x| ≤ 1 / 32 := abs_le.mpr (by simpa [costaGTBoundaryInterval] using hx)
    have hρx : |W.rho*x| ≤ 1 / 32 := by
      rw [abs_mul,abs_of_pos W.rho_pos]
      calc
        W.rho * |x| ≤ (1/8) * (1/32) := mul_le_mul W.rho_le hxabs (by norm_num) (by norm_num)
        _ ≤ 1/32 := by norm_num
    simpa [Metric.mem_closedBall,dist_eq_norm,Real.norm_eq_abs] using hρx
  have htarget := W.chart.target_uniform_radius hball
  have hspeed : 0 < ‖deriv W.gamma t₀‖ := by linarith [W.speed_lower]
  have hmap : costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart (x,0) =
      omega + (s / Real.pi) • W.gamma (W.chart.parameterChart.symm (W.rho*x)) := by
    rw [costaGTPhysicalArticleMap]
    simp only [mul_zero,zero_add]
    exact costaArticleGraphAffineMap_graph_point_eq W.gamma t₀ hspeed W.chart (s/Real.pi) omega _ htarget
  have hphysical : costaTorusProjection (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart (x,0)) ∈
      frontier (costaPhysicalHoleDomain s) := by
    rw [hmap]
    have heq := congrFun hgamma (W.chart.parameterChart.symm (W.rho*x))
    simpa only [smul_eq_mul,Complex.real_smul,heq] using hfront (W.chart.parameterChart.symm (W.rho*x))
  let p : costaRegularExteriorSet s := ⟨_,
    costaPhysicalHoleDomain_frontier_subset_regular H s (hf.trans_le (costaPhysicalHoleFrontierRadius_le H)) hphysical,
    (costaPhysicalHoleDomain_isClosed s).frontier_subset hphysical⟩
  have hp : SurfaceModel.IsBoundaryPoint p := by
    rw [costaRegularExterior_boundary_iff H s hs hr hf p]
    have hz : p.val ∈ frontier (costaPhysicalHoleDomain s) := hphysical
    have hzone := (Set.ext_iff.mp (costaPhysicalHoleDomain_frontier_eq_sphere H s hs hf) p.val).mp hz
    unfold costaRegularExteriorPosition
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
    exact (congrArg (fun z : ℝ => s⁻¹*z) hzone.2).trans (inv_mul_cancel₀ hs.ne')
  refine ⟨?_,p,hp,rfl⟩
  change x ∈ Icc (-(1/32:ℝ)) (1/32) ∧ (0:ℝ) ∈ Icc (-(1/32:ℝ)) 0
  exact ⟨by simpa [costaGTBoundaryInterval] using hx,by norm_num⟩

end SteklovLean.Costa
