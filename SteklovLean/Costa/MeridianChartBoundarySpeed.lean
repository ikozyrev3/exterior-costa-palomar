module

public import SteklovLean.Costa.ActualGTUniformProblemFamily
public import SteklovLean.Costa.MeridianChartConormalCoordinates

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 8000000

/-- The boundary curve of every assembled GT chart inherits the global
article-curve speed estimates, uniformly in the chart and its source. -/
theorem costaActualGTChartAssembly_global_boundary_speed
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (K : CostaGTFlatObliqueControls) :
    ∃ e > 0, ∀ s (hs : 0 < s), s < e → ∀ hn : s < costaBoundaryNormalRadius H,
      let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
      letI := costaPhysicalBoundaryChartedSpace H s hs hat
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H s hs α u t₀ K) (t : ℝ),
        (1/2 : ℝ) ≤ ‖deriv W.gamma t‖ ∧ ‖deriv W.gamma t‖ ≤ 2 := by
  obtain ⟨a,ha,hlow⟩ := saddleRescaledSphereLevel_global_article_boundary_speed_lower_bound
  obtain ⟨b,hb,hup⟩ := saddleRescaledSphereLevel_global_article_boundary_speed_upper_bound
  obtain ⟨c,hc,hroot⟩ := saddleRescaledSphereLevel_existsUnique_radial_root
  refine ⟨min a (min b c),lt_min ha (lt_min hb hc),?_⟩
  intro s hs he hn hat
  letI := costaPhysicalBoundaryChartedSpace H s hs hat
  intro u t₀ W t
  have hsa : s < a := he.trans_le (min_le_left _ _)
  have hsb : s < b := he.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsc : s < c := he.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨r,_,_,_,_,hr⟩ := hlow s hs hsa W.direction W.direction_norm
  obtain ⟨v,_,_,hv,hvup⟩ := hup s hs hsb W.direction W.direction_norm
  have hradius : W.boundaryRadius = r := by
    funext z
    obtain ⟨_,_,hu⟩ := hroot s hs hsc (saddleUnitCircleDirection W.direction z)
      (saddleUnitCircleDirection_norm W.direction_norm z)
    exact (hu _ (W.boundaryRadius_spec z)).trans (hu _ ⟨(hr z).1,(hr z).2.1,(hr z).2.2.1⟩).symm
  have hvradius : W.boundaryRadius = v := by
    funext z
    obtain ⟨_,_,hu⟩ := hroot s hs hsc (saddleUnitCircleDirection W.direction z)
      (saddleUnitCircleDirection_norm W.direction_norm z)
    exact (hu _ (W.boundaryRadius_spec z)).trans (hu _ (hv z)).symm
  constructor
  · have hh := (hr t).2.2.2
    simpa [W.gamma_eq,hradius] using hh
  · have hh := hvup t
    simpa [W.gamma_eq,hvradius] using hh

/-- The flat physical outward normal agrees with the oriented unit normal of
an assembled article boundary curve at every point of its GT boundary. -/
theorem costaActualGTChartAssembly_boundary_flatNormal
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (K : CostaGTFlatObliqueControls) :
    ∃ e > 0, ∀ s (hs : 0 < s), s < e → ∀ hn : s < costaBoundaryNormalRadius H,
      let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
      letI := costaPhysicalBoundaryChartedSpace H s hs hat
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H s hs α u t₀ K)
        (x : ℝ), x ∈ costaGTBoundaryInterval → ∀ q : CostaPhysicalHoleBoundary s,
        q.val = costaTorusProjection (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart (x,0)) →
        costaBoundaryFlatOutwardNormal s q =
          (‖deriv W.gamma (W.chart.parameterChart.symm (W.rho*x))‖⁻¹ : ℝ) •
            (Complex.I * deriv W.gamma (W.chart.parameterChart.symm (W.rho*x))) := by
  obtain ⟨a,ha,hgeom⟩ := costaPhysicalHoleBoundary_article_curve_arclength_chain_rule H
  obtain ⟨b,hb,hroot⟩ := saddleRescaledSphereLevel_existsUnique_radial_root
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro s hs he hn hat
  letI := costaPhysicalBoundaryChartedSpace H s hs hat
  intro u t₀ W x hx q hq
  have hsa : s < a := he.trans_le (min_le_left _ _)
  have hsb : s < b := he.trans_le (min_le_right _ _)
  obtain ⟨_,radius,_,hspec,_,hfront,hnormal,_⟩ := hgeom s hs hsa W.direction W.direction_norm
  have hradius : W.boundaryRadius = radius := by
    funext t
    obtain ⟨_,_,hu⟩ := hroot s hs hsb (saddleUnitCircleDirection W.direction t)
      (saddleUnitCircleDirection_norm W.direction_norm t)
    exact (hu _ (W.boundaryRadius_spec t)).trans (hu _ (hspec t)).symm
  have hgamma : W.gamma = saddleRescaledBoundaryArticleCoordinate s radius W.direction := by
    rw [W.gamma_eq,hradius]
  have hball : W.rho*x ∈ closedBall 0 (1/32 : ℝ) := by
    have hxabs : |x| ≤ 1/32 := abs_le.mpr hx
    have hh : |W.rho*x| ≤ 1/32 := by
      rw [abs_mul,abs_of_pos W.rho_pos]
      calc
        W.rho*|x| ≤ (1/8)*(1/32) := mul_le_mul W.rho_le hxabs (by norm_num) (by norm_num)
        _ ≤ 1/32 := by norm_num
    simpa [Metric.mem_closedBall,dist_eq_norm,Real.norm_eq_abs] using hh
  have htarget := W.chart.target_uniform_radius hball
  have hmap : costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart (x,0) =
      omega + (s/Real.pi) • W.gamma (W.chart.parameterChart.symm (W.rho*x)) := by
    rw [costaGTPhysicalArticleMap]
    simp only [mul_zero,zero_add]
    exact costaArticleGraphAffineMap_graph_point_eq W.gamma t₀ (by linarith [W.speed_lower])
      W.chart (s/Real.pi) omega _ htarget
  let t := W.chart.parameterChart.symm (W.rho*x)
  let q' := costaPhysicalHoleFrontierCurve s
    (fun z => omega + ((s/Real.pi : ℝ) : ℂ) *
      saddleRescaledBoundaryArticleCoordinate s radius W.direction z) hfront t
  have hqq : q = q' := by
    apply Subtype.ext
    rw [hq,hmap]
    have hh := congrFun hgamma t
    change costaTorusProjection (omega + (s/Real.pi) • W.gamma t) = _
    rw [hh]
    rfl
  rw [hqq]
  have hh := (hnormal t).symm
  change costaBoundaryFlatOutwardNormal s q' =
    (‖deriv (saddleRescaledBoundaryArticleCoordinate s radius W.direction) t‖⁻¹ : ℝ) •
      (Complex.I * deriv (saddleRescaledBoundaryArticleCoordinate s radius W.direction) t) at hh
  simpa only [hgamma] using hh

/-- The normalized inverse of the actual physical conormal has a uniformly
positive normal component at every point of an assembled GT boundary. -/
theorem costaActualGTChart_normalizedConormal_normal_lower
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (K : CostaGTFlatObliqueControls) :
    ∃ e > 0, ∀ s (hs : 0 < s), s < e → ∀ hn : s < costaBoundaryNormalRadius H,
      let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
      letI := costaPhysicalBoundaryChartedSpace H s hs hat
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H s hs α u t₀ K)
        (x : ℝ) (hx : x ∈ costaGTBoundaryInterval) (q : CostaPhysicalHoleBoundary s),
      let p : CostaGTPlane := (x,0)
      let hp : p ∈ costaGTOuterHalfSquare := ⟨hx,by norm_num⟩
      let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
        W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound p hp
      q.val = costaTorusProjection (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart p) →
        (1/8 : ℝ) ≤ ((s*W.rho) • E.symm
          (show ℂ from costaBoundaryMUnitConormal H s hat q)).2 := by
  obtain ⟨a,ha,hscale⟩ := costaBoundaryConormalScale_uniform_half_lower H
  obtain ⟨b,hb,hspeed⟩ := costaActualGTChartAssembly_global_boundary_speed H α K
  obtain ⟨c,hc,hnormal⟩ := costaActualGTChartAssembly_boundary_flatNormal H α K
  refine ⟨min a (min b c),lt_min ha (lt_min hb hc),?_⟩
  intro s hs he hn hat
  letI := costaPhysicalBoundaryChartedSpace H s hs hat
  intro u t₀ W x hx q p hp E hq
  have hsa : s < a := he.trans_le (min_le_left _ _)
  have hsb : s < b := he.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsc : s < c := he.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hs' := hspeed s hs hsb hn u t₀ W (W.chart.parameterChart.symm (W.rho*x))
  have hnormal' := hnormal s hs hsc hn u t₀ W x hx q hq
  have hscale' := hscale s hs hsa hn q
  have hh := costaGTPhysicalArticleMap_normalizedInverse_unitNormal_lower s W.rho hs W.rho_pos W.rho_le
    W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound x
    (costaBoundaryConormalScale H s hat q) hx hscale' (by linarith [hs'.1]) hs'.2
  change (1/8 : ℝ) ≤ ((s*W.rho) • E.symm
    (costaBoundaryConormalScale H s hat q •
      ((‖deriv W.gamma (W.chart.parameterChart.symm (W.rho*x))‖⁻¹ : ℝ) •
        (Complex.I * deriv W.gamma (W.chart.parameterChart.symm (W.rho*x)))))).2 at hh
  change (1/8 : ℝ) ≤ ((s*W.rho) • E.symm
    (costaBoundaryConormalScale H s hat q • costaBoundaryFlatOutwardNormal s q)).2
  rw [hnormal']
  exact hh

end SteklovLean.Costa
