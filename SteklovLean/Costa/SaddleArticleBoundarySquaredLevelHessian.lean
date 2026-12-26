module

public import SteklovLean.Costa.SaddleArticleSquaredLevelHessian

@[expose] public section

/-! Uniform squared-level Hessian bounds on the actual Costa article charts. -/

noncomputable section
namespace SteklovLean.Costa

open Metric Set
open scoped ContDiff

set_option maxHeartbeats 2000000

/-- On the common actual radial-root boundary, the article coordinate stays
within norm two of the saddle, and its speed lies between one half and two.
The size estimate is obtained by combining the actual quadratic boundary-value
estimate with the normalized tangent-speed bounds; all three radial-root
families are identified by their unique intersection with the graph-sphere. -/
theorem saddleRescaledSphereLevel_global_article_boundary_chart_size_control :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ y : ℂ, ‖y‖ = 1 →
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
          (∀ t : ℝ,
            radius t ∈ Ioo (1 / 2) (3 / 2) ∧
              ε • (radius t • saddleUnitCircleDirection y t) ∈
                saddleHorizontalChart.target ∧
              ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
                saddleGraphHeight
                  (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2) ∧
          (∀ t : ℝ,
            (1 / 2 : ℝ) ≤
                ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ∧
              ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ≤ 2 ∧
              ‖saddleRescaledBoundaryArticleCoordinate ε radius y t‖ ≤ 2) ∧
          ∀ t₀ : ℝ,
            Nonempty (CostaBoundaryProjectionFlatteningChart
              (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀) := by
  obtain ⟨εchart, hεchart, hcharts⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_uniform_flattening_charts
  obtain ⟨εspeed, hεspeed, hspeedFamily⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_speed_upper_bound
  obtain ⟨Kvalue, hKvalue, εvalue, hεvalue, hvalue⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_value_estimate
  obtain ⟨εroot, hεroot, hroot⟩ :=
    saddleRescaledSphereLevel_existsUnique_radial_root
  let εbound : ℝ := 1 / (Kvalue + 1)
  let ε₀ : ℝ := min εchart (min εspeed (min εvalue (min εroot εbound)))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀, εbound]
    positivity
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  rcases lt_min_iff.mp hεsmall with ⟨hεchart, hεsmall⟩
  rcases lt_min_iff.mp hεsmall with ⟨hεspeed, hεsmall⟩
  rcases lt_min_iff.mp hεsmall with ⟨hεvalue, hεsmall⟩
  rcases lt_min_iff.mp hεsmall with ⟨hεroot, hεbound⟩
  obtain ⟨radiusChart, hradiusChart, _hperiodChart, hcurveChart,
      _hcurvePeriodChart, hspecChart, hchart⟩ :=
    hcharts ε hε hεchart y hy
  obtain ⟨radiusSpeed, _hradiusSpeed, _hcurveSpeed, hspecSpeed,
      hspeedUpper⟩ := hspeedFamily ε hε hεspeed y hy
  obtain ⟨radiusValue, _hradiusValue, _hperiodValue, hspecValue⟩ :=
    hvalue ε hε hεvalue y hy
  have hrootUniqueAt (t : ℝ) (r : ℝ)
      (hr : r ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (r • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
        ‖ε • (r • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight
            (ε • (r • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2) :
      r = radiusChart t := by
    obtain ⟨r₀, _hr₀, hunique⟩ := hroot ε hε hεroot
      (saddleUnitCircleDirection y t) (saddleUnitCircleDirection_norm hy t)
    have hchartRoot := hspecChart t
    have hchartRoot' : radiusChart t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radiusChart t • saddleUnitCircleDirection y t) ∈
          saddleHorizontalChart.target ∧
        ‖ε • (radiusChart t • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight
            (ε • (radiusChart t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 :=
      ⟨hchartRoot.1, hchartRoot.2.1, hchartRoot.2.2.1⟩
    calc
      r = r₀ := hunique r hr
      _ = radiusChart t := (hunique (radiusChart t) hchartRoot').symm
  have hspeedRoot (t : ℝ) :
      radiusSpeed t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radiusSpeed t • saddleUnitCircleDirection y t) ∈
          saddleHorizontalChart.target ∧
        ‖ε • (radiusSpeed t • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight
            (ε • (radiusSpeed t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 := by
    obtain ⟨hinterval, htarget, hsphere⟩ := hspecSpeed t
    exact ⟨hinterval, htarget, hsphere⟩
  have hvalueRoot (t : ℝ) :
      radiusValue t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radiusValue t • saddleUnitCircleDirection y t) ∈
          saddleHorizontalChart.target ∧
        ‖ε • (radiusValue t • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight
            (ε • (radiusValue t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 := by
    obtain ⟨hinterval, htarget, hsphere, _hvalueClose⟩ := hspecValue t
    exact ⟨hinterval, htarget, hsphere⟩
  have hradiusSpeedEq : radiusSpeed = radiusChart := by
    funext t
    exact hrootUniqueAt t (radiusSpeed t) (hspeedRoot t)
  have hradiusValueEq : radiusValue = radiusChart := by
    funext t
    exact hrootUniqueAt t (radiusValue t) (hvalueRoot t)
  have hcurveSpeedEq :
      saddleRescaledBoundaryArticleCoordinate ε radiusSpeed y =
        saddleRescaledBoundaryArticleCoordinate ε radiusChart y := by
    funext t
    simp [saddleRescaledBoundaryArticleCoordinate, hradiusSpeedEq]
  have hcurveValueEq :
      saddleRescaledBoundaryArticleCoordinate ε radiusValue y =
        saddleRescaledBoundaryArticleCoordinate ε radiusChart y := by
    funext t
    simp [saddleRescaledBoundaryArticleCoordinate, hradiusValueEq]
  have hKεsq : Kvalue * ε ^ 2 < 1 := by
    have hden : 0 < Kvalue + 1 := by linarith
    have hεltone : ε < 1 := by
      calc
        ε < 1 / (Kvalue + 1) := by simpa [εbound] using hεbound
        _ < 1 := (div_lt_one hden).2 (by linarith)
    have hεsq : ε ^ 2 ≤ ε := by nlinarith
    have hεbound' : ε < (Kvalue + 1)⁻¹ := by
      simpa [one_div, εbound] using hεbound
    have hKε : Kvalue * ε < Kvalue / (Kvalue + 1) :=
      (mul_lt_mul_of_pos_left hεbound' hKvalue).trans_eq (by ring)
    have hKratio : Kvalue / (Kvalue + 1) < 1 :=
      (div_lt_one hden).2 (by linarith)
    calc
      Kvalue * ε ^ 2 ≤ Kvalue * ε :=
        mul_le_mul_of_nonneg_left hεsq hKvalue.le
      _ < Kvalue / (Kvalue + 1) := hKε
      _ < 1 := hKratio
  have hclose (t : ℝ) :
      ‖saddleRescaledBoundaryArticleCoordinate ε radiusChart y t -
        saddleUnitCircleDirection y t‖ ≤ Kvalue * ε ^ 2 := by
    have h := (hspecValue t).2.2.2
    rw [hcurveValueEq] at h
    exact h
  have hspeedUpperChart (t : ℝ) :
      ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radiusChart y) t‖ ≤ 2 := by
    rw [← hcurveSpeedEq]
    exact hspeedUpper t
  have harticleNorm (t : ℝ) :
      ‖saddleRescaledBoundaryArticleCoordinate ε radiusChart y t‖ ≤ 2 := by
    have hcircle : ‖saddleUnitCircleDirection y t‖ = 1 :=
      saddleUnitCircleDirection_norm hy t
    have htriangle :
        ‖saddleRescaledBoundaryArticleCoordinate ε radiusChart y t‖ ≤
          ‖saddleRescaledBoundaryArticleCoordinate ε radiusChart y t -
            saddleUnitCircleDirection y t‖ +
              ‖saddleUnitCircleDirection y t‖ := by
      calc
        _ = ‖(saddleRescaledBoundaryArticleCoordinate ε radiusChart y t -
            saddleUnitCircleDirection y t) + saddleUnitCircleDirection y t‖ := by
              congr 1
              abel
        _ ≤ _ := norm_add_le _ _
    rw [hcircle] at htriangle
    linarith [hclose t, hKεsq]
  refine ⟨radiusChart, hradiusChart, hcurveChart, ?_, ?_, hchart⟩
  · intro t
    exact ⟨(hspecChart t).1, (hspecChart t).2.1, (hspecChart t).2.2.1⟩
  · intro t
    exact ⟨(hspecChart t).2.2.2.1, hspeedUpperChart t, harticleNorm t⟩

/-- The actual Costa article boundary admits one common fixed chart disk on
which the squared physical level has a uniform `O(epsilon^2)` Hessian bound.
This composes the true radial-root size and speed estimates with the exact
affine-chart estimate; no pointwise chart-size hypothesis remains. -/
theorem costaActualArticleChart_squaredLevel_hessian_on_unit_ball :
    ∃ C > 0, ∃ ε₀ > 0,
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ, ‖y‖ = 1 →
        ∃ radius : ℝ → ℝ,
          ContDiff ℝ ∞ radius ∧
          ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
          (∀ t : ℝ,
            radius t ∈ Ioo (1 / 2) (3 / 2) ∧
              ε • (radius t • saddleUnitCircleDirection y t) ∈
                saddleHorizontalChart.target ∧
              ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
                saddleGraphHeight
                  (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2) ∧
          (∀ t : ℝ,
              (1 / 2 : ℝ) ≤
                ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ∧
              ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ≤ 2 ∧
              ‖saddleRescaledBoundaryArticleCoordinate ε radius y t‖ ≤ 2) ∧
          (∀ t₀ : ℝ,
            Nonempty (CostaBoundaryProjectionFlatteningChart
              (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀)) ∧
          ∀ t₀ : ℝ, ∀ p : ℝ × ℝ, ‖p‖ ≤ 1 →
            ‖iteratedFDeriv ℝ 2
              (fun q : ℝ × ℝ ↦ costaInvariantSaddleScaleLiftSquared
                (costaArticleGraphAffineMap
                  (saddleRescaledBoundaryArticleCoordinate ε radius y)
                  t₀ (ε / Real.pi) omega q)) p‖ ≤
              C * (4 / Real.pi) ^ 2 * ε ^ 2 := by
  obtain ⟨C, hC, δ, hδ, hHessian⟩ :=
    costaArticleGraphSquaredLevel_hessian_bound_of_speed_and_bounds
  obtain ⟨εfamily, hεfamily, hfamily⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_chart_size_control
  let ε₀ : ℝ := min εfamily (δ * Real.pi / 6)
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    positivity
  refine ⟨C, hC, ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  rcases lt_min_iff.mp hεsmall with ⟨hεfamily', hεδ⟩
  obtain ⟨radius, hradius, hcurve, _hboundary, hcontrol, hcharts⟩ :=
    hfamily ε hε hεfamily' y hy
  have hdisplacement : ε * (2 + 4 * 1) / Real.pi < δ := by
    apply (div_lt_iff₀ Real.pi_pos).2
    have hmul := mul_lt_mul_of_pos_right hεδ
      (show 0 < (6 : ℝ) by norm_num)
    nlinarith
  refine ⟨radius, hradius, hcurve, _hboundary, hcontrol, hcharts, ?_⟩
  intro t₀ p hp
  have hspeed := (hcontrol t₀).1
  have hspeedPositive :
      0 < ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀‖ := by
    linarith
  have hspeedUpper := (hcontrol t₀).2.1
  have hbase := (hcontrol t₀).2.2
  exact hHessian (saddleRescaledBoundaryArticleCoordinate ε radius y)
    t₀ ε 2 1 hε hspeedPositive hspeedUpper hbase p hp hdisplacement

end SteklovLean.Costa
