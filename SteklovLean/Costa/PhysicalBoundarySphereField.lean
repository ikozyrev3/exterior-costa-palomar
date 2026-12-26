module

public import SteklovLean.Costa.PhysicalBoundaryGraphLocalization
public import SteklovLean.Costa.SaddleSphereGradientField

@[expose] public section

/-! Transfer the actual saddle-graph spherical field and its positive normal
speed to every sufficiently small physical Costa hole boundary. -/
noncomputable section
namespace SteklovLean.Costa

open Set
open scoped Topology RealInnerProductSpace

/-- Every point on a sufficiently small physical Costa hole boundary has a
local Weierstrass lift on which the article's spherical field is tangent to
the physical sphere and has positive speed against the actual Costa normal.
The position identity identifies the graph field with the field evaluated at
the original Costa immersion point. Localization uses only the premise that the Costa
surface is embedded. -/
theorem costaPhysicalHoleBoundary_has_positive_sphere_field_speed
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ > 0, ∃ R > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ q : CostaParameterTorus, q ∈ frontier (costaPhysicalHoleDomain ε) →
        ∃ z : ℂ,
          z ∈ Metric.ball omega R ∧
          costaTorusProjection z = q ∧
          z ∈ costaRegularParameters ∧
          z ∈ saddleHorizontalChart.source ∧
          costaGlobalParametrization z = saddleParametrization z ∧
          costaTorusGaussNormal q =
            graphUnitNormal (fderiv ℝ saddleGraphHeight (saddleHorizontalCoordinate z)) ∧
          ‖saddleHorizontalCoordinate z‖ ^ 2 +
            saddleGraphHeight (saddleHorizontalCoordinate z) ^ 2 = ε ^ 2 ∧
          ‖costaEuclideanCover z‖ = ε ∧
          costaEuclideanCover z =
            saddleGraphEuclideanPosition (saddleHorizontalCoordinate z) ∧
          inner ℝ (saddleGraphSphereGradientField (saddleHorizontalCoordinate z))
            (saddleGraphEuclideanPosition (saddleHorizontalCoordinate z)) = 0 ∧
          (1 / 4 : ℝ) < inner ℝ (costaTorusGaussNormal q)
            (saddleGraphSphereGradientField (saddleHorizontalCoordinate z)) := by
  obtain ⟨εloc, hεloc, R, hR, hlocalize⟩ :=
    costaPhysicalHoleBoundary_graph_localization hHM
  obtain ⟨εtheta, hεtheta, hpositive⟩ :=
    saddleGraphSphereTheta_positive_on_small_boundary
  let ε₀ : ℝ := min εloc εtheta
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hεloc hεtheta
  refine ⟨ε₀, hε₀, R, hR, ?_⟩
  intro ε hε hεsmall q hq
  have hεloc' : ε < εloc := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεtheta' : ε < εtheta := lt_of_lt_of_le hεsmall (min_le_right _ _)
  obtain ⟨z, hzball, hzprojection, hzregular, hzchart, hzglobal, hnormal,
      hgraphSphere, hcoverSphere⟩ := hlocalize ε hε hεloc' q hq
  let w : ℂ := saddleHorizontalCoordinate z
  have hwtarget : w ∈ saddleHorizontalChart.target := by
    change saddleHorizontalChart z ∈ saddleHorizontalChart.target
    exact saddleHorizontalChart.map_source hzchart
  have hspeed := hpositive ε hε hεtheta' w hwtarget hgraphSphere
  have htangent := saddleGraphSphereGradientField_tangent_of_graphSphere
    w ε hε hgraphSphere
  have hposition : costaEuclideanCover z = saddleGraphEuclideanPosition w := by
    change costaAmbientCoordinates (costaGlobalParametrization z) = _
    rw [hzglobal, saddleParametrization_eq_graph hzchart]
    simp [saddleGraphEuclideanPosition, w, costaAmbientCoordinates,
      graphAmbientEquiv, graphLinearEquiv]
  have hactualSpeed : (1 / 4 : ℝ) <
      inner ℝ (costaTorusGaussNormal q)
        (saddleGraphSphereGradientField w) := by
    change (1 / 4 : ℝ) < inner ℝ
      (graphUnitNormal (fderiv ℝ saddleGraphHeight w))
      (saddleGraphSphereGradientField w) at hspeed
    rw [← hnormal] at hspeed
    exact hspeed
  exact ⟨z, hzball, hzprojection, hzregular, hzchart, hzglobal, hnormal,
    hgraphSphere, hcoverSphere, hposition, htangent, hactualSpeed⟩

/-- The stronger article lower bound `Theta > 1/2` holds at every sufficiently
small point of the actual Costa hole boundary, under the same embeddedness premise. -/
theorem costaPhysicalHoleBoundary_has_half_sphere_field_speed
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ > 0, ∃ R > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ q : CostaParameterTorus, q ∈ frontier (costaPhysicalHoleDomain ε) →
        ∃ z : ℂ,
          z ∈ Metric.ball omega R ∧
          costaTorusProjection z = q ∧
          z ∈ costaRegularParameters ∧
          z ∈ saddleHorizontalChart.source ∧
          costaGlobalParametrization z = saddleParametrization z ∧
          costaTorusGaussNormal q =
            graphUnitNormal (fderiv ℝ saddleGraphHeight (saddleHorizontalCoordinate z)) ∧
          ‖saddleHorizontalCoordinate z‖ ^ 2 +
            saddleGraphHeight (saddleHorizontalCoordinate z) ^ 2 = ε ^ 2 ∧
          ‖costaEuclideanCover z‖ = ε ∧
          costaEuclideanCover z =
            saddleGraphEuclideanPosition (saddleHorizontalCoordinate z) ∧
          (1 / 2 : ℝ) < inner ℝ (costaTorusGaussNormal q)
            (saddleGraphSphereGradientField (saddleHorizontalCoordinate z)) := by
  obtain ⟨εold, hεold, R, hR, hold⟩ :=
    costaPhysicalHoleBoundary_has_positive_sphere_field_speed hHM
  obtain ⟨εhalf, hεhalf, hlocal⟩ := saddleGraphSphereTheta_half_on_small_position
  let ε₀ : ℝ := min εold εhalf
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; exact lt_min hεold hεhalf
  refine ⟨ε₀, hε₀, R, hR, ?_⟩
  intro ε hε hεsmall q hq
  have hεold' : ε < εold := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεhalf' : ε < εhalf := lt_of_lt_of_le hεsmall (min_le_right _ _)
  obtain ⟨z, hzball, hzprojection, hzregular, hzchart, hzglobal, hnormal,
      hgraphSphere, hcoverSphere, hposition, _htangent, _hquarter⟩ :=
    hold ε hε hεold' q hq
  let w : ℂ := saddleHorizontalCoordinate z
  have hwtarget : w ∈ saddleHorizontalChart.target := by
    change saddleHorizontalChart z ∈ saddleHorizontalChart.target
    exact saddleHorizontalChart.map_source hzchart
  have hpositionNorm : ‖saddleGraphEuclideanPosition w‖ = ε := by
    rw [← hposition]
    exact hcoverSphere
  have htheta : (1 / 2 : ℝ) < saddleGraphSphereTheta w := by
    apply hlocal w hwtarget
    rw [hpositionNorm]
    exact hεhalf'
  have hactualTheta : (1 / 2 : ℝ) <
      inner ℝ (costaTorusGaussNormal q) (saddleGraphSphereGradientField w) := by
    rw [hnormal]
    simpa [saddleGraphSphereTheta] using htheta
  exact ⟨z, hzball, hzprojection, hzregular, hzchart, hzglobal, hnormal,
    hgraphSphere, hcoverSphere, hposition, hactualTheta⟩


/-- The article's normalized velocity has tangential component bounded by
`C * epsilon * |u|` at every sufficiently small point of the actual Costa
hole boundary. The same lift also witnesses exact normal speed and sphere
tangency. -/
theorem costaPhysicalHoleBoundary_tangential_velocity_bound
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ C > 0, ∃ ε₀ > 0, ∃ R > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ q : CostaParameterTorus, q ∈ frontier (costaPhysicalHoleDomain ε) →
        ∀ u : ℝ, ∃ z : ℂ,
          z ∈ Metric.ball omega R ∧
          costaTorusProjection z = q ∧
          z ∈ costaRegularParameters ∧
          z ∈ saddleHorizontalChart.source ∧
          costaGlobalParametrization z = saddleParametrization z ∧
          costaTorusGaussNormal q =
            graphUnitNormal (fderiv ℝ saddleGraphHeight (saddleHorizontalCoordinate z)) ∧
          ‖saddleHorizontalCoordinate z‖ ^ 2 +
            saddleGraphHeight (saddleHorizontalCoordinate z) ^ 2 = ε ^ 2 ∧
          costaEuclideanCover z =
            saddleGraphEuclideanPosition (saddleHorizontalCoordinate z) ∧
          inner ℝ (costaTorusGaussNormal q)
            (saddleGraphBoundaryVelocity (saddleHorizontalCoordinate z) u) = u ∧
          inner ℝ (saddleGraphBoundaryVelocity (saddleHorizontalCoordinate z) u)
            (costaEuclideanCover z) = 0 ∧
          ‖saddleGraphBoundaryVelocity (saddleHorizontalCoordinate z) u -
              u • costaTorusGaussNormal q‖ ≤ C * ε * |u| := by
  obtain ⟨εloc, hεloc, R, hR, hpositiveBoundary⟩ :=
    costaPhysicalHoleBoundary_has_positive_sphere_field_speed hHM
  obtain ⟨C, hC, εtan, hεtan, htangential⟩ :=
    saddleGraphBoundaryVelocity_tangential_part_bound
  let ε₀ : ℝ := min εloc εtan
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; exact lt_min hεloc hεtan
  refine ⟨C, hC, ε₀, hε₀, R, hR, ?_⟩
  intro ε hε hεsmall q hq u
  have hεloc' : ε < εloc := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεtan' : ε < εtan := lt_of_lt_of_le hεsmall (min_le_right _ _)
  obtain ⟨z, hzball, hzprojection, hzregular, hzchart, hzglobal, hnormal,
      hgraphSphere, _hcoverSphere, hposition, _htangent, hspeed⟩ :=
    hpositiveBoundary ε hε hεloc' q hq
  let w : ℂ := saddleHorizontalCoordinate z
  have hwtarget : w ∈ saddleHorizontalChart.target := by
    change saddleHorizontalChart z ∈ saddleHorizontalChart.target
    exact saddleHorizontalChart.map_source hzchart
  have htheta : (1 / 4 : ℝ) < saddleGraphSphereTheta w := by
    change (1 / 4 : ℝ) < inner ℝ
      (graphUnitNormal (fderiv ℝ saddleGraphHeight w))
      (saddleGraphSphereGradientField w)
    rw [← hnormal]
    simpa [w] using hspeed
  have hnormalVelocity := saddleGraphBoundaryVelocity_normal_component w u
    (ne_of_gt (lt_trans (by norm_num) htheta))
  rw [← hnormal] at hnormalVelocity
  have htangential := htangential ε hε hεtan' w hwtarget hgraphSphere u
  have hactualTangential :
      ‖saddleGraphBoundaryVelocity w u - u • costaTorusGaussNormal q‖ ≤
        C * ε * |u| := by
    simpa only [hnormal] using htangential
  have hlevel : ‖saddleGraphEuclideanPosition w‖ = ε := by
    apply (sq_eq_sq₀ (norm_nonneg _) hε.le).mp
    rw [saddleGraphEuclideanPosition_norm_sq]
    simpa [w] using hgraphSphere
  have htangentGraph := saddleGraphBoundaryVelocity_tangent_to_actual_sphere
    w u ε hε hlevel
  have htangentPhysical :
      inner ℝ (saddleGraphBoundaryVelocity w u) (costaEuclideanCover z) = 0 := by
    rw [hposition]
    exact htangentGraph
  exact ⟨z, hzball, hzprojection, hzregular, hzchart, hzglobal, hnormal,
    hgraphSphere, hposition, hnormalVelocity, htangentPhysical, hactualTangential⟩

end SteklovLean.Costa


