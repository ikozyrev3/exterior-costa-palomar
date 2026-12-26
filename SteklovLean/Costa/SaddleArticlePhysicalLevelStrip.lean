module

public import SteklovLean.Costa.SaddleArticleBoundarySquaredLevelHessian
public import SteklovLean.Costa.SaddleBoundaryArticleOutwardAdapter
public import SteklovLean.Costa.UniformGraphDerivativeMargin

@[expose] public section

/-! A true physical-level lower bound on a fixed strip around the actual
Costa article boundary graph. -/

noncomputable section
namespace SteklovLean.Costa

open Metric Set
open Filter
open scoped ContDiff Manifold

/-- The true physical level is Lipschitz in any actual affine article chart
whose image stays in the saddle neighborhood. -/
lemma costaArticleGraph_true_level_difference_le
    (γ : ℝ → ℂ) (t₀ ε R : ℝ) (p q : ℝ × ℝ)
    (hε : 0 < ε) (hspeed : 0 < ‖deriv γ t₀‖)
    (hspeedUpper : ‖deriv γ t₀‖ ≤ 2)
    (himageP : costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega p ∈
      Metric.ball omega R)
    (himageQ : costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega q ∈
      Metric.ball omega R)
    (hlift : ∀ z ∈ Metric.ball omega R,
      (costaInvariantTorusSaddleScale ∘ costaTorusProjection) z =
        ‖costaEuclideanCover z‖)
    (hscaleLipschitz : ∀ z ∈ Metric.ball omega R, ∀ w ∈ Metric.ball omega R,
      |‖costaEuclideanCover z‖ - ‖costaEuclideanCover w‖| ≤
        2 * Real.pi * ‖z - w‖) :
    |(costaInvariantTorusSaddleScale ∘ costaTorusProjection)
        (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega p) -
      (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
        (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega q)| ≤
      8 * ε * ‖p - q‖ := by
  let L : (ℝ × ℝ) →L[ℝ] ℂ :=
    (ε / Real.pi) • costaArticleGraphFrameLinearMap (‖deriv γ t₀‖)
      ((‖deriv γ t₀‖)⁻¹ • deriv γ t₀)
      (Complex.I * ((‖deriv γ t₀‖)⁻¹ • deriv γ t₀))
  have hL : ‖L‖ ≤ (4 / Real.pi) * ε := by
    simpa [L] using costaArticleGraphAffineMap_linear_norm_le_of_speed
      γ t₀ ε hε hspeed hspeedUpper
  have hdiff :
      costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega p -
        costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega q =
          L (p - q) := by
    dsimp [costaArticleGraphAffineMap, L]
    simp only [ContinuousLinearMap.smul_apply, map_sub]
    abel
  have hlevelDiff := hscaleLipschitz _ himageP _ himageQ
  rw [← hlift _ himageP, ← hlift _ himageQ] at hlevelDiff
  calc
    _ ≤ 2 * Real.pi *
        ‖costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega p -
          costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega q‖ := hlevelDiff
    _ ≤ 2 * Real.pi * ‖L (p - q)‖ := by rw [hdiff]
    _ ≤ 2 * Real.pi * (((4 / Real.pi) * ε) * ‖p - q‖) :=
      mul_le_mul_of_nonneg_left
        ((L.le_opNorm (p - q)).trans
          (mul_le_mul_of_nonneg_right hL (norm_nonneg _)))
        (by positivity)
    _ = 8 * ε * ‖p - q‖ := by field_simp [Real.pi_ne_zero]; ring

/-- Displacement of a genuine affine article-chart point from the Costa
saddle, with the physical speed and base point explicit. -/
lemma costaArticleGraphAffineMap_displacement_le
    (γ : ℝ → ℂ) (t₀ ε M R : ℝ) (p : ℝ × ℝ)
    (hε : 0 < ε) (hspeed : 0 < ‖deriv γ t₀‖)
    (hspeedUpper : ‖deriv γ t₀‖ ≤ 2)
    (hbase : ‖γ t₀‖ ≤ M) (hp : ‖p‖ ≤ R) :
    ‖costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega p - omega‖ ≤
      ε * (M + 4 * R) / Real.pi := by
  let L : (ℝ × ℝ) →L[ℝ] ℂ :=
    (ε / Real.pi) • costaArticleGraphFrameLinearMap (‖deriv γ t₀‖)
      ((‖deriv γ t₀‖)⁻¹ • deriv γ t₀)
      (Complex.I * ((‖deriv γ t₀‖)⁻¹ • deriv γ t₀))
  have hκ : 0 < ε / Real.pi := div_pos hε Real.pi_pos
  have hL : ‖L‖ ≤ (4 / Real.pi) * ε := by
    simpa [L] using costaArticleGraphAffineMap_linear_norm_le_of_speed
      γ t₀ ε hε hspeed hspeedUpper
  have hbaseNorm : ‖(ε / Real.pi) • γ t₀‖ ≤ (ε / Real.pi) * M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
    exact mul_le_mul_of_nonneg_left hbase hκ.le
  have hlinearNorm : ‖L p‖ ≤ ((4 / Real.pi) * ε) * R := by
    calc
      ‖L p‖ ≤ ‖L‖ * ‖p‖ := L.le_opNorm p
      _ ≤ ((4 / Real.pi) * ε) * R :=
        mul_le_mul hL hp (norm_nonneg _) (by positivity)
  have hformula :
      costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega p - omega =
        (ε / Real.pi) • γ t₀ + L p := by
    dsimp [costaArticleGraphAffineMap, L]
    simp only [ContinuousLinearMap.smul_apply]
    abel
  rw [hformula]
  calc
    ‖(ε / Real.pi) • γ t₀ + L p‖ ≤ ‖(ε / Real.pi) • γ t₀‖ + ‖L p‖ := norm_add_le _ _
    _ ≤ (ε / Real.pi) * M + ((4 / Real.pi) * ε) * R := add_le_add hbaseNorm hlinearNorm
    _ = ε * (M + 4 * R) / Real.pi := by ring

/-- On a fixed strip around each genuine Costa boundary graph, the actual
physical scale remains comparable to epsilon. The chart radius, speed,
curvature, graph and level are all those of the article's radial-root
boundary; the local comparison uses the actual Euclidean Costa immersion. -/
theorem costaActualArticleGraph_physical_level_band
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ, ‖y‖ = 1 →
      ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
        (∀ t : ℝ, radius (t + 2 * Real.pi) = radius t) ∧
        ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
        (∀ t : ℝ,
          radius t ∈ Ioo (1 / 2) (3 / 2) ∧
            ε • (radius t • saddleUnitCircleDirection y t) ∈
              saddleHorizontalChart.target ∧
            ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
              saddleGraphHeight
                (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 ∧
            (1 / 2 : ℝ) ≤
              ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ∧
            ‖deriv (deriv
              (saddleRescaledBoundaryArticleCoordinate ε radius y)) t‖ ≤ 2) ∧
        (∀ t : ℝ,
          ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ≤ 2 ∧
          ‖saddleRescaledBoundaryArticleCoordinate ε radius y t‖ ≤ 2) ∧
        ∀ t₀ : ℝ,
          ∃ c : CostaBoundaryProjectionFlatteningChart
              (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀,
            (∀ x ∈ closedBall 0 (1 / 32 : ℝ),
              ∀ r : ℝ, |r - c.graphFunction x| ≤ 1 / 64 →
                (7 / 8) * ε ≤
                    (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
                      (costaArticleGraphAffineMap
                        (saddleRescaledBoundaryArticleCoordinate ε radius y)
                        t₀ (ε / Real.pi) omega (x, r)) ∧
                  (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
                      (costaArticleGraphAffineMap
                        (saddleRescaledBoundaryArticleCoordinate ε radius y)
                        t₀ (ε / Real.pi) omega (x, r)) ≤
                    (9 / 8) * ε) ∧
            (∀ p : ℝ × ℝ, ‖p‖ ≤ 1 →
              ‖iteratedFDeriv ℝ 2
                (fun q : ℝ × ℝ ↦ costaInvariantSaddleScaleLiftSquared
                    (costaArticleGraphAffineMap
                      (saddleRescaledBoundaryArticleCoordinate ε radius y)
                      t₀ (ε / Real.pi) omega q)) p‖ ≤
                C * (4 / Real.pi) ^ 2 * ε ^ 2) ∧
            (∀ x ∈ closedBall 0 (1 / 32 : ℝ),
              (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
                  (costaArticleGraphAffineMap
                    (saddleRescaledBoundaryArticleCoordinate ε radius y)
                    t₀ (ε / Real.pi) omega (x, c.graphFunction x)) = ε ∧
              fderiv ℝ (fun q : ℝ × ℝ ↦
                (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
                  (costaArticleGraphAffineMap
                    (saddleRescaledBoundaryArticleCoordinate ε radius y)
                    t₀ (ε / Real.pi) omega q))
                (x, c.graphFunction x) (0, 1) ≤ -(ε / 8)) := by
  obtain ⟨C, hC, εH, hεH, hHessianFamily⟩ :=
    costaActualArticleChart_squaredLevel_hessian_on_unit_ball
  obtain ⟨εU, hεU, huniform⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_uniform_flattening_charts
  obtain ⟨εout, hεout, hout⟩ :=
    costaPhysicalHoleBoundary_article_level_derivative_negative hHM
  obtain ⟨εroot, hεroot, hroot⟩ :=
    saddleRescaledSphereLevel_existsUnique_radial_root
  obtain ⟨Rpos, hRpos, hposBounds, hposLip⟩ :=
    costaEuclideanPositionScale_exists_local_control
  obtain ⟨Rlift, hRlift, hLift⟩ :=
    Metric.eventually_nhds_iff_ball.mp
      costaInvariantTorusSaddleScale_lift_eq_position_germ
  let R : ℝ := min Rpos Rlift
  have hR : 0 < R := by dsimp [R]; exact lt_min hRpos hRlift
  let ε₀ : ℝ := min εH (min εU (min εout (min εroot (R * Real.pi / 6))))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀, R]
    positivity
  refine ⟨C, hC, ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  rcases lt_min_iff.mp hεsmall with ⟨hεH', hεsmall⟩
  rcases lt_min_iff.mp hεsmall with ⟨hεU', hεsmall⟩
  rcases lt_min_iff.mp hεsmall with ⟨hεout', hεsmall⟩
  rcases lt_min_iff.mp hεsmall with ⟨hεroot', hεlocal⟩
  obtain ⟨radiusH, _hradiusH, _hcurveH, hboundaryH, hcontrolH,
      _hchartsH, hHessian⟩ := hHessianFamily ε hε hεH' y hy
  obtain ⟨radiusU, hradiusU, hperiodU, hcurveU, hcurvePeriodU,
      hspecU, hchartsU⟩ := huniform ε hε hεU' y hy
  obtain ⟨radiusOut, _hradiusOut, _hperiodOut, hspecOut, hcurveOut,
      _hspeedOut, hnormalOut⟩ := hout ε hε hεout' y hy
  have hrootUniqueAt (t r s : ℝ)
      (hr : r ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (r • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
        ‖ε • (r • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight
            (ε • (r • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2)
      (hs : s ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (s • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
        ‖ε • (s • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight
            (ε • (s • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2) : r = s := by
    obtain ⟨r₀, _hr₀, hunique⟩ := hroot ε hε hεroot'
      (saddleUnitCircleDirection y t) (saddleUnitCircleDirection_norm hy t)
    exact (hunique r hr).trans (hunique s hs).symm
  have hradH (t : ℝ) :
      radiusH t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radiusH t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
        ‖ε • (radiusH t • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight
            (ε • (radiusH t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 :=
    ⟨(hboundaryH t).1, (hboundaryH t).2.1, (hboundaryH t).2.2⟩
  have hradU (t : ℝ) :
      radiusU t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radiusU t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
        ‖ε • (radiusU t • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight
            (ε • (radiusU t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 :=
    ⟨(hspecU t).1, (hspecU t).2.1, (hspecU t).2.2.1⟩
  have hradOut (t : ℝ) :
      radiusOut t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radiusOut t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
        ‖ε • (radiusOut t • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight
            (ε • (radiusOut t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 :=
    hspecOut t
  have hradHU (t : ℝ) : radiusH t = radiusU t := by
    exact hrootUniqueAt t (radiusH t) (radiusU t) (hradH t) (hradU t)
  have hradUO (t : ℝ) : radiusU t = radiusOut t := by
    exact hrootUniqueAt t (radiusU t) (radiusOut t) (hradU t) (hradOut t)
  have hcurveHA :
      saddleRescaledBoundaryArticleCoordinate ε radiusH y =
        saddleRescaledBoundaryArticleCoordinate ε radiusU y := by
    funext t
    simp [saddleRescaledBoundaryArticleCoordinate, hradHU t]
  have hcurveUO :
      saddleRescaledBoundaryArticleCoordinate ε radiusU y =
        saddleRescaledBoundaryArticleCoordinate ε radiusOut y := by
    funext t
    simp [saddleRescaledBoundaryArticleCoordinate, hradUO t]
  have hcontrol (t : ℝ) :
      (1 / 2 : ℝ) ≤
          ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radiusU y) t‖ ∧
        ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radiusU y) t‖ ≤ 2 ∧
        ‖saddleRescaledBoundaryArticleCoordinate ε radiusU y t‖ ≤ 2 := by
    simpa only [hcurveHA] using hcontrolH t
  have hsecond (t : ℝ) :
      ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radiusU y)) t‖ ≤ 2 := by
    simpa only [hcurveUO] using (hspecU t).2.2.2.2
  have hgraphLevel (t₀ : ℝ) (c : CostaBoundaryProjectionFlatteningChart
      (saddleRescaledBoundaryArticleCoordinate ε radiusU y) t₀)
      (x : ℝ) (hx : x ∈ closedBall 0 (1 / 32 : ℝ)) :
      (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
        (costaArticleGraphAffineMap
          (saddleRescaledBoundaryArticleCoordinate ε radiusU y)
          t₀ (ε / Real.pi) omega (x, c.graphFunction x)) = ε := by
    have hxTarget : x ∈ c.parameterChart.target := c.target_uniform_radius hx
    let s : ℝ := c.parameterChart.symm x
    obtain ⟨q, hq, _hnormal, _hnegative⟩ := hnormalOut s
    let zOut : ℂ := omega + ((ε / Real.pi : ℝ) : ℂ) *
      saddleRescaledBoundaryArticleCoordinate ε radiusOut y s
    let z : ℂ := omega + (ε / Real.pi) •
      saddleRescaledBoundaryArticleCoordinate ε radiusU y s
    have hz : z = zOut := by
      dsimp [z, zOut]
      rw [congrFun hcurveUO s]
    have hqz : costaTorusProjection z = q.val := by
      rw [hz]
      exact hq.symm
    have hlevel :
        (costaInvariantTorusSaddleScale ∘ costaTorusProjection) z = ε := by
      change costaInvariantTorusSaddleScale (costaTorusProjection z) = ε
      rw [hqz]
      exact costaPhysicalBoundary_scale_eq ε q
    have hpoint := costaArticleGraphAffineMap_graph_point_eq
      (saddleRescaledBoundaryArticleCoordinate ε radiusU y) t₀
      (by exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hcontrol t₀).1)
      c (ε / Real.pi) omega x hxTarget
    have hpoint' :
      costaArticleGraphAffineMap
          (saddleRescaledBoundaryArticleCoordinate ε radiusU y)
          t₀ (ε / Real.pi) omega (x, c.graphFunction x) = z := by
      simpa [z, s, smul_eq_mul] using hpoint
    rw [hpoint']
    exact hlevel
  have hgraphVerticalDerivative
      (t₀ : ℝ) (c : CostaBoundaryProjectionFlatteningChart
        (saddleRescaledBoundaryArticleCoordinate ε radiusU y) t₀)
      (x : ℝ) (hx : x ∈ closedBall 0 (1 / 32 : ℝ)) :
      fderiv ℝ (fun q : ℝ × ℝ ↦
          (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
            (costaArticleGraphAffineMap
              (saddleRescaledBoundaryArticleCoordinate ε radiusU y)
              t₀ (ε / Real.pi) omega q))
        (x, c.graphFunction x) (0, 1) ≤ -(ε / 8) := by
    let γ : ℝ → ℂ := saddleRescaledBoundaryArticleCoordinate ε radiusU y
    let γout : ℝ → ℂ := saddleRescaledBoundaryArticleCoordinate ε radiusOut y
    let κ : ℝ := ε / Real.pi
    let F : ℂ → ℝ := costaInvariantTorusSaddleScale ∘ costaTorusProjection
    have hκ : 0 < κ := by dsimp [κ]; exact div_pos hε Real.pi_pos
    have hcurveEq : γ = γout := by simpa [γ, γout] using hcurveUO
    have hκEq : (κ : ℂ) = ((ε / Real.pi : ℝ) : ℂ) := by simp [κ]
    have hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2 := by
      intro t
      simpa [γ] using (hspecU t).2.2.2.2
    have hregular : ∀ t : ℝ, 0 < ‖deriv γ t‖ := by
      intro t
      exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
        ((hcontrol t).1)
    have hboundary : ∀ r ∈ c.parameterChart.target,
        F (omega + κ • γ (c.parameterChart.symm r)) = ε := by
      intro r hr
      let s : ℝ := c.parameterChart.symm r
      obtain ⟨q, hq, hnormal, hnegative⟩ := hnormalOut s
      let zOut : ℂ := omega + ((ε / Real.pi : ℝ) : ℂ) * γout s
      let z : ℂ := omega + κ • γ s
      have hz : z = zOut := by
        dsimp [z, zOut]
        rw [hκEq, congrFun hcurveEq s]
      have hqz : costaTorusProjection z = q.val := by
        rw [hz]
        exact hq.symm
      have hlevel : F z = ε := by
        change costaInvariantTorusSaddleScale (costaTorusProjection z) = ε
        rw [hqz]
        exact costaPhysicalBoundary_scale_eq ε q
      simpa [z, s, γ, F] using hlevel
    have hxTarget : x ∈ c.parameterChart.target :=
      c.target_uniform_radius hx
    let s : ℝ := c.parameterChart.symm x
    let zChart : ℂ := omega + κ • γ s
    obtain ⟨q, hq, hnormal, hnegative⟩ := hnormalOut s
    let zOut : ℂ := omega + ((ε / Real.pi : ℝ) : ℂ) * γout s
    have hz : zChart = zOut := by
      dsimp [zChart, zOut]
      rw [hκEq, congrFun hcurveEq s]
    have hqz : costaTorusProjection zChart = q.val := by
      rw [hz]
      exact hq.symm
    have hlevel : F zChart = ε := by
      change costaInvariantTorusSaddleScale (costaTorusProjection zChart) = ε
      rw [hqz]
      exact costaPhysicalBoundary_scale_eq ε q
    have hnormalEq : saddleRescaledBoundaryArticleUnitNormal ε radiusOut y s =
        ((‖deriv γ s‖⁻¹ : ℝ) • (Complex.I * deriv γ s)) := by
      change (‖deriv γout s‖⁻¹ : ℝ) • (Complex.I * deriv γout s) = _
      rw [congrFun (congrArg deriv hcurveEq) s]
    have hnegativeChart : fderiv ℝ F zChart
        ((‖deriv γ s‖⁻¹ : ℝ) • (Complex.I * deriv γ s)) < -Real.pi / 2 := by
      rw [hz, ← hnormalEq]
      exact hnegative
    have hlevelSmooth : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞
        costaInvariantTorusSaddleScale (costaTorusProjection zChart) := by
      rw [hz, ← hq]
      exact costaPhysicalBoundary_level_contMDiffAt ε hε q
    have hFAt : DifferentiableAt ℝ F zChart := by
      change DifferentiableAt ℝ
        (costaInvariantTorusSaddleScale ∘ costaTorusProjection) zChart
      exact (hlevelSmooth.comp zChart
        (contMDiff_costaTorusProjection zChart)).contDiffAt.differentiableAt
          (by simp)
    have hnegativeBound : fderiv ℝ F zChart
        ((‖deriv γ s‖⁻¹ : ℝ) • (Complex.I * deriv γ s)) ≤
          -(Real.pi / 2) := by
      exact le_of_lt (by simpa only [neg_div] using hnegativeChart)
    have hvertical := costaArticleGraph_vertical_derivative_bound
      γ hcurveU hsecond hregular t₀ (hcontrol t₀).1 c x hx κ hκ omega F ε
      hFAt hboundary (Real.pi / 2) (by positivity) hnegativeBound
    calc
      _ ≤ -(κ * (Real.pi / 2) / 4) := by
        simpa [γ, κ, F] using hvertical
      _ = -(ε / 8) := by
        dsimp [κ]
        field_simp [Real.pi_ne_zero]
        ring
  have hscaleLift (z : ℂ) (hz : z ∈ Metric.ball omega R) :
      (costaInvariantTorusSaddleScale ∘ costaTorusProjection) z =
        ‖costaEuclideanCover z‖ := by
    exact hLift z (Metric.mem_ball.mp hz |>.trans_le (min_le_right Rpos Rlift))
  have hscaleLip (z : ℂ) (hz : z ∈ Metric.ball omega R)
      (w : ℂ) (hw : w ∈ Metric.ball omega R) :
      |‖costaEuclideanCover z‖ - ‖costaEuclideanCover w‖| ≤
        2 * Real.pi * ‖z - w‖ := by
    exact hposLip z (Metric.mem_ball.mp hz |>.trans_le (min_le_left Rpos Rlift))
      w (Metric.mem_ball.mp hw |>.trans_le (min_le_left Rpos Rlift))
  have hlocal : ε * (2 + 4 * 1) / Real.pi < R := by
    dsimp [R] at hεlocal ⊢
    apply (div_lt_iff₀ Real.pi_pos).2
    nlinarith
  refine ⟨radiusU, hradiusU, hperiodU, hcurveU, hspecU, ?_, ?_⟩
  · intro t
    exact ⟨(hcontrol t).2.1, (hcontrol t).2.2⟩
  ·
    intro t₀
    obtain ⟨c⟩ := hchartsU t₀
    refine ⟨c, ?_, ?_, ?_⟩
    · intro x hx r hstrip
      have hgraphZero := c.graph_value_center
        (saddleRescaledBoundaryArticleCoordinate ε radiusU y) t₀
      have hgraphDiff : ∀ a : ℝ, a ∈ closedBall 0 (1 / 32 : ℝ) →
          DifferentiableAt ℝ c.graphFunction a := by
        intro a ha
        have haTarget := c.target_uniform_radius ha
        have hAt : ContDiffAt ℝ ∞ c.graphFunction a :=
          c.graph_smooth.contDiffAt (c.parameterChart.open_target.mem_nhds haTarget)
        exact hAt.differentiableAt (by simp)
      have hgraphSlope : ∀ a : ℝ, a ∈ closedBall 0 (1 / 32 : ℝ) →
          ‖deriv c.graphFunction a‖ ≤ 1 := by
        intro a ha
        exact c.graph_deriv_norm_le_one
          (saddleRescaledBoundaryArticleCoordinate ε radiusU y) hcurveU hsecond
          t₀ (hcontrol t₀).1 a ha
      have hgraphValue : ‖c.graphFunction x‖ ≤ 1 / 32 := by
        have hmv : ‖c.graphFunction x - c.graphFunction 0‖ ≤
            1 * ‖x - 0‖ :=
          Convex.norm_image_sub_le_of_norm_deriv_le (C := 1)
            (s := closedBall 0 (1 / 32 : ℝ)) (x := 0) (y := x)
            hgraphDiff hgraphSlope (convex_closedBall 0 _) (by simp) hx
        calc
          ‖c.graphFunction x‖ = ‖c.graphFunction x - c.graphFunction 0‖ := by
            rw [hgraphZero, sub_zero]
          _ ≤ 1 * ‖x - 0‖ := hmv
          _ = ‖x‖ := by simp
          _ ≤ 1 / 32 := by simpa [dist_eq_norm] using hx
      have hxsmall : ‖x‖ ≤ 1 / 32 := by simpa [dist_eq_norm] using hx
      have hp0 : ‖(x, c.graphFunction x)‖ ≤ 1 := by
        rw [norm_prod_le_iff]
        exact ⟨hxsmall.trans (by norm_num), hgraphValue.trans (by norm_num)⟩
      have hp : ‖(x, r)‖ ≤ 1 := by
        rw [norm_prod_le_iff]
        constructor
        · exact hxsmall.trans (by norm_num)
        · calc
            ‖r‖ = ‖(r - c.graphFunction x) + c.graphFunction x‖ := by
              congr 1 <;> ring
            _ ≤ ‖r - c.graphFunction x‖ + ‖c.graphFunction x‖ := norm_add_le _ _
            _ ≤ 1 / 64 + 1 / 32 := by
              exact add_le_add (by simpa [Real.norm_eq_abs] using hstrip) hgraphValue
            _ ≤ 1 := by norm_num
      have hbase :
          ‖saddleRescaledBoundaryArticleCoordinate ε radiusU y t₀‖ ≤ 2 :=
        (hcontrol t₀).2.2
      have himage (p : ℝ × ℝ) (hbound : ‖p‖ ≤ 1) :
          costaArticleGraphAffineMap
            (saddleRescaledBoundaryArticleCoordinate ε radiusU y)
            t₀ (ε / Real.pi) omega p ∈ Metric.ball omega R := by
        apply costaArticleGraphAffineMap_mem_ball_of_bounds
          (saddleRescaledBoundaryArticleCoordinate ε radiusU y) t₀ ε 2 1 R p
          hε (by linarith [(hcontrol t₀).1]) (hcontrol t₀).2.1 hbase hbound
        simpa only [mul_comm] using hlocal
      have hdiffLevel := costaArticleGraph_true_level_difference_le
        (saddleRescaledBoundaryArticleCoordinate ε radiusU y) t₀ ε R
        (x, r) (x, c.graphFunction x) hε
        (by linarith [(hcontrol t₀).1]) (hcontrol t₀).2.1
        (himage _ hp) (himage _ hp0) hscaleLift hscaleLip
      have hboundary := hgraphLevel t₀ c x hx
      have hdiffLevel' := hdiffLevel
      rw [hboundary] at hdiffLevel'
      have hcoord : ‖(x, r) - (x, c.graphFunction x)‖ ≤ 1 / 64 := by
        rw [norm_prod_le_iff]
        constructor
        · simp
        · simpa [Real.norm_eq_abs] using hstrip
      have hdiffBound :
            |(costaInvariantTorusSaddleScale ∘ costaTorusProjection)
                (costaArticleGraphAffineMap
                  (saddleRescaledBoundaryArticleCoordinate ε radiusU y)
                  t₀ (ε / Real.pi) omega (x, r)) - ε| ≤ ε / 8 := by
          calc
            _ ≤ 8 * ε * ‖(x, r) - (x, c.graphFunction x)‖ := hdiffLevel'
            _ ≤ 8 * ε * (1 / 64) :=
              mul_le_mul_of_nonneg_left hcoord (by positivity)
            _ = ε / 8 := by ring
      constructor <;> linarith [abs_le.mp hdiffBound]
    · intro p hp
      simpa only [hcurveHA] using hHessian t₀ p hp
    · intro x hx
      exact ⟨hgraphLevel t₀ c x hx,
        hgraphVerticalDerivative t₀ c x hx⟩

/-- The actual unsquared physical Costa level has an `O(epsilon)` Hessian
throughout a fixed strip around its genuine article boundary graph. The
proof normalizes the actual squared level, bounds its gradient from the true
position-scale Lipschitz estimate, and then applies the scalar square-root
Hessian transfer. -/
theorem costaActualArticleGraph_physical_level_hessian_on_strip
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ L > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ, ‖y‖ = 1 →
      ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
        ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
        (∀ t₀ : ℝ,
          ∃ c : CostaBoundaryProjectionFlatteningChart
              (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀,
            ((∀ x ∈ closedBall 0 (1 / 32 : ℝ), ∀ r : ℝ,
              |r - c.graphFunction x| ≤ 1 / 128 →
              ‖iteratedFDeriv ℝ 2
                (fun q : ℝ × ℝ ↦
                  (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
                    (costaArticleGraphAffineMap
                      (saddleRescaledBoundaryArticleCoordinate ε radius y)
                      t₀ (ε / Real.pi) omega q)) (x, r)‖ ≤ L * ε)) ∧
            ((∀ x ∈ closedBall 0 (1 / 32 : ℝ), ∀ r : ℝ,
              |r - c.graphFunction x| ≤ 1 / 64 →
              (7 / 8) * ε ≤
                  (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
                    (costaArticleGraphAffineMap
                      (saddleRescaledBoundaryArticleCoordinate ε radius y)
                      t₀ (ε / Real.pi) omega (x, r)) ∧
              (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
                  (costaArticleGraphAffineMap
                    (saddleRescaledBoundaryArticleCoordinate ε radius y)
                    t₀ (ε / Real.pi) omega (x, r)) ≤ (9 / 8) * ε) ∧
            (∀ x ∈ closedBall 0 (1 / 32 : ℝ),
              (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
                  (costaArticleGraphAffineMap
                    (saddleRescaledBoundaryArticleCoordinate ε radius y)
                    t₀ (ε / Real.pi) omega (x, c.graphFunction x)) = ε ∧
              fderiv ℝ (fun q : ℝ × ℝ ↦
                (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
                  (costaArticleGraphAffineMap
                    (saddleRescaledBoundaryArticleCoordinate ε radius y)
                    t₀ (ε / Real.pi) omega q))
                (x, c.graphFunction x) (0, 1) ≤ -(ε / 8)) ∧
            (∀ x ∈ closedBall 0 (1 / 32 : ℝ),
              ‖deriv c.graphFunction x‖ ≤ 1))) ∧
        (∀ t : ℝ,
          (1 / 2 : ℝ) ≤
            ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ∧
          ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ≤ 2 ∧
          (radius t ∈ Ioo (1 / 2) (3 / 2) ∧
            ε • (radius t • saddleUnitCircleDirection y t) ∈
              saddleHorizontalChart.target ∧
            ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
              saddleGraphHeight
                (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2)) := by
  obtain ⟨C, hC, εBand, hεBand, hBand⟩ :=
    costaActualArticleGraph_physical_level_band hHM
  obtain ⟨Rpos, hRpos, hposBounds, hposLip⟩ :=
    costaEuclideanPositionScale_exists_local_control
  obtain ⟨Rlift, hRlift, hLift⟩ :=
    Metric.eventually_nhds_iff_ball.mp
      costaInvariantTorusSaddleScale_lift_eq_position_germ
  obtain ⟨δS, hδS, hSsmooth⟩ :=
    costaInvariantSaddleScaleLiftSquared_contDiffOn_saddle_ball
  let R : ℝ := min Rpos (min Rlift δS)
  have hR : 0 < R := by dsimp [R]; positivity
  have hRpos' : R ≤ Rpos := min_le_left Rpos (min Rlift δS)
  have hRinner : R ≤ min Rlift δS := min_le_right Rpos (min Rlift δS)
  have hRlift' : R ≤ Rlift := le_trans hRinner (min_le_left Rlift δS)
  have hRδS : R ≤ δS := le_trans hRinner (min_le_right Rlift δS)
  let L : ℝ := C * (4 / Real.pi) ^ 2 + 144 ^ 2
  have hL : 0 < L := by dsimp [L]; positivity
  let ε₀ : ℝ := min εBand (R * Real.pi / 6)
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  refine ⟨L, hL, ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  rcases lt_min_iff.mp hεsmall with ⟨hεBand', hεlocal⟩
  obtain ⟨radius, hradius, hperiod, hcurve, hspec, hcontrol, hcharts⟩ :=
    hBand ε hε hεBand' y hy
  have hlocal : ε * (2 + 4 * 1) / Real.pi < R := by
    dsimp [R] at hεlocal ⊢
    apply (div_lt_iff₀ Real.pi_pos).2
    nlinarith
  have hscaleLift (z : ℂ) (hz : z ∈ Metric.ball omega R) :
      (costaInvariantTorusSaddleScale ∘ costaTorusProjection) z =
        ‖costaEuclideanCover z‖ := by
    exact hLift z (Metric.ball_subset_ball hRlift' hz)
  have hscaleLip (z : ℂ) (hz : z ∈ Metric.ball omega R)
      (w : ℂ) (hw : w ∈ Metric.ball omega R) :
      |‖costaEuclideanCover z‖ - ‖costaEuclideanCover w‖| ≤
        2 * Real.pi * ‖z - w‖ := by
    have hzpos := Metric.ball_subset_ball hRpos' hz
    have hwpos := Metric.ball_subset_ball hRpos' hw
    exact hposLip z hzpos w hwpos
  refine ⟨radius, hradius, hcurve, ?_⟩
  refine ⟨?_, ?_⟩
  swap
  intro t
  exact ⟨(hspec t).2.2.2.1, (hcontrol t).1,
    ⟨(hspec t).1, (hspec t).2.1, (hspec t).2.2.1⟩⟩
  intro t₀
  obtain ⟨c, hdata⟩ := hcharts t₀
  rcases hdata with ⟨hband, hsquareHessian, hgraphData⟩
  have hsecond (t : ℝ) :
      ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) t‖ ≤ 2 :=
    (hspec t).2.2.2.2
  have hgraphSlope : ∀ a : ℝ, a ∈ closedBall 0 (1 / 32 : ℝ) →
      ‖deriv c.graphFunction a‖ ≤ 1 := by
    intro a ha
    exact c.graph_deriv_norm_le_one
      (saddleRescaledBoundaryArticleCoordinate ε radius y) hcurve hsecond
      t₀ (hspec t₀).2.2.2.1 a ha
  refine ⟨c, ?_⟩
  refine ⟨?_, ?_⟩
  · intro x hx r hstrip
    have hwide : |r - c.graphFunction x| ≤ 1 / 64 :=
      hstrip.trans (by norm_num)
    have hgraphZero := c.graph_value_center
      (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀
    have hgraphDiff : ∀ a : ℝ, a ∈ closedBall 0 (1 / 32 : ℝ) →
        DifferentiableAt ℝ c.graphFunction a := by
      intro a ha
      have haTarget := c.target_uniform_radius ha
      have hAt : ContDiffAt ℝ ∞ c.graphFunction a :=
        c.graph_smooth.contDiffAt (c.parameterChart.open_target.mem_nhds haTarget)
      exact hAt.differentiableAt (by simp)
    have hgraphValue : ‖c.graphFunction x‖ ≤ 1 / 32 := by
      have hmv : ‖c.graphFunction x - c.graphFunction 0‖ ≤
          1 * ‖x - 0‖ :=
        Convex.norm_image_sub_le_of_norm_deriv_le (C := 1)
          (s := closedBall 0 (1 / 32 : ℝ)) (x := 0) (y := x)
          hgraphDiff hgraphSlope (convex_closedBall 0 _) (by simp) hx
      calc
        ‖c.graphFunction x‖ = ‖c.graphFunction x - c.graphFunction 0‖ := by
          rw [hgraphZero, sub_zero]
        _ ≤ 1 * ‖x - 0‖ := hmv
        _ = ‖x‖ := by simp
        _ ≤ 1 / 32 := by simpa [dist_eq_norm] using hx
    have hxsmall : ‖x‖ ≤ 1 / 32 := by simpa [dist_eq_norm] using hx
    have hpBound : ‖(x, r)‖ ≤ 1 / 16 := by
      rw [norm_prod_le_iff]
      constructor
      · exact hxsmall.trans (by norm_num)
      · calc
          ‖r‖ = ‖(r - c.graphFunction x) + c.graphFunction x‖ := by
            congr 1 <;> ring
          _ ≤ ‖r - c.graphFunction x‖ + ‖c.graphFunction x‖ := norm_add_le _ _
          _ ≤ 1 / 128 + 1 / 32 := by
            exact add_le_add (by simpa [Real.norm_eq_abs] using hstrip) hgraphValue
          _ ≤ 1 / 16 := by norm_num
    have hboundaryBand :
        (7 / 8 : ℝ) * ε ≤
          (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
            (costaArticleGraphAffineMap
              (saddleRescaledBoundaryArticleCoordinate ε radius y)
              t₀ (ε / Real.pi) omega (x, r)) ∧
        (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
            (costaArticleGraphAffineMap
              (saddleRescaledBoundaryArticleCoordinate ε radius y)
              t₀ (ε / Real.pi) omega (x, r)) ≤ (9 / 8 : ℝ) * ε :=
      hband x hx r hwide
    let A : (ℝ × ℝ) → ℂ := costaArticleGraphAffineMap
      (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀ (ε / Real.pi) omega
    let P : (ℝ × ℝ) → ℝ := fun q ↦
      (costaInvariantTorusSaddleScale ∘ costaTorusProjection) (A q)
    let S : (ℝ × ℝ) → ℝ := fun q ↦ costaInvariantSaddleScaleLiftSquared (A q)
    let a : ℝ := (ε ^ 2)⁻¹
    let T : (ℝ × ℝ) → ℝ := fun q ↦ a • S q
    have hA_smooth : ContDiff ℝ ∞ A := by
      let v : ℝ := ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀‖
      let u : ℂ := v⁻¹ • deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀
      let n : ℂ := Complex.I * u
      let K : (ℝ × ℝ) →L[ℝ] ℂ :=
        (ε / Real.pi) • costaArticleGraphFrameLinearMap v u n
      change ContDiff ℝ ∞
        ((fun _ : ℝ × ℝ => omega + (ε / Real.pi) •
            saddleRescaledBoundaryArticleCoordinate ε radius y t₀) + fun q => K q)
      exact contDiff_const.add K.contDiff
    have hAimage (q : ℝ × ℝ) (hq : ‖q‖ ≤ 1) : A q ∈ Metric.ball omega R := by
      dsimp [A]
      apply costaArticleGraphAffineMap_mem_ball_of_bounds
        (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀ ε 2 1 R q
        hε (by linarith [(hspec t₀).2.2.2.1])
        (hcontrol t₀).1 (hcontrol t₀).2 hq
      simpa only [mul_comm] using hlocal
    have hAdist (q : ℝ × ℝ) (hq : ‖q‖ ≤ 1) :
        ‖A q - omega‖ ≤ ε * (2 + 4 * 1) / Real.pi := by
      dsimp [A]
      exact costaArticleGraphAffineMap_displacement_le
        (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀ ε 2 1 q
        hε (by linarith [(hspec t₀).2.2.2.1])
        (hcontrol t₀).1 (hcontrol t₀).2 hq
    have hPnonneg (q : ℝ × ℝ) : 0 ≤ P q := by
      dsimp [P, A]
      exact (costaInvariantTorusSaddleScale_bounds
        (costaTorusProjection
          (costaArticleGraphAffineMap
            (saddleRescaledBoundaryArticleCoordinate ε radius y)
            t₀ (ε / Real.pi) omega q))).1
    have hPupper (q : ℝ × ℝ) (hq : ‖q‖ ≤ 1) : P q ≤ 9 * ε := by
      have hz := hAimage q hq
      have hlift := hscaleLift _ hz
      have hposition := (hposBounds _ (Metric.ball_subset_ball hRpos' hz)).2.2
      have hdist := hAdist q hq
      dsimp [P, A]
      calc
        (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
            (costaArticleGraphAffineMap
              (saddleRescaledBoundaryArticleCoordinate ε radius y)
              t₀ (ε / Real.pi) omega q) =
          ‖costaEuclideanCover
            (costaArticleGraphAffineMap
              (saddleRescaledBoundaryArticleCoordinate ε radius y)
              t₀ (ε / Real.pi) omega q)‖ := hlift
        _ ≤ (3 * Real.pi / 2) *
            ‖costaArticleGraphAffineMap
              (saddleRescaledBoundaryArticleCoordinate ε radius y)
              t₀ (ε / Real.pi) omega q - omega‖ := hposition
        _ ≤ (3 * Real.pi / 2) * (ε * (2 + 4 * 1) / Real.pi) :=
          mul_le_mul_of_nonneg_left hdist (by positivity)
        _ = 9 * ε := by field_simp [Real.pi_ne_zero]; ring
    have hPdiff (q : ℝ × ℝ) (hq : ‖q‖ ≤ 1) :
        |P q - P (x, r)| ≤ 8 * ε * ‖q - (x, r)‖ := by
      have h := costaArticleGraph_true_level_difference_le
        (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀ ε R
        q (x, r) hε (by linarith [(hspec t₀).2.2.2.1])
        (hcontrol t₀).1 (hAimage q hq) (hAimage (x, r) (hpBound.trans (by norm_num)))
        hscaleLift hscaleLip
      simpa [P, A] using h
    have hS_eq (q : ℝ × ℝ) : S q = (P q) ^ 2 := by
      rfl
    have hTformula (q : ℝ × ℝ) : T q = (P q / ε) ^ 2 := by
      dsimp [T, a, S, P, A, costaInvariantSaddleScaleLiftSquared]
      field_simp [hε.ne']
    have hTpositive : 0 < T (x, r) := by
      have hratio : (7 / 8 : ℝ) ≤ P (x, r) / ε := by
        apply (le_div_iff₀ hε).2
        simpa [P, A] using hboundaryBand.1
      rw [hTformula]
      nlinarith [sq_nonneg (P (x, r) / ε - 7 / 8)]
    have hTlower : (1 / 2 : ℝ) ≤ T (x, r) := by
      have hratio : (7 / 8 : ℝ) ≤ P (x, r) / ε := by
        apply (le_div_iff₀ hε).2
        simpa [P, A] using hboundaryBand.1
      rw [hTformula]
      nlinarith [sq_nonneg (P (x, r) / ε - 7 / 8)]
    have hTcont : ContDiffAt ℝ 2 T (x, r) := by
      have hSpoint : A (x, r) ∈ Metric.ball omega δS := by
        exact Metric.ball_subset_ball hRδS
          (hAimage (x, r) (hpBound.trans (by norm_num)))
      have hSAt : ContDiffAt ℝ 2 costaInvariantSaddleScaleLiftSquared (A (x, r)) :=
        ((Metric.isOpen_ball.contDiffOn_iff.mp hSsmooth) hSpoint).of_le
          (by norm_num)
      have hAAt : ContDiffAt ℝ 2 A (x, r) :=
        hA_smooth.contDiffAt.of_le (by norm_num)
      have hSChart : ContDiffAt ℝ 2 S (x, r) := by
        exact hSAt.comp (x, r) hAAt
      dsimp [T]
      exact hSChart.const_smul a
    have hThessian :
        ‖iteratedFDeriv ℝ 2 T (x, r)‖ ≤ C * (4 / Real.pi) ^ 2 := by
      have hAAt : ContDiffAt ℝ 2 A (x, r) :=
        hA_smooth.contDiffAt.of_le (by norm_num)
      have hSpoint : A (x, r) ∈ Metric.ball omega δS :=
        Metric.ball_subset_ball hRδS (hAimage (x, r) (hpBound.trans (by norm_num)))
      have hSAt : ContDiffAt ℝ 2 costaInvariantSaddleScaleLiftSquared (A (x, r)) :=
        ((Metric.isOpen_ball.contDiffOn_iff.mp hSsmooth) hSpoint).of_le
          (by norm_num)
      have hSChart : ContDiffAt ℝ 2 S (x, r) := hSAt.comp (x, r) hAAt
      have hscale := iteratedFDeriv_const_smul_apply' (i := 2) (a := a) hSChart
      have hSbound := hsquareHessian (x, r) (hpBound.trans (by norm_num))
      have ha : 0 ≤ a := by dsimp [a]; positivity
      change ‖iteratedFDeriv ℝ 2 (fun q ↦ a • S q) (x, r)‖ ≤ _
      rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
      calc
        a * ‖iteratedFDeriv ℝ 2 S (x, r)‖ ≤
            a * (C * (4 / Real.pi) ^ 2 * ε ^ 2) :=
          mul_le_mul_of_nonneg_left hSbound ha
        _ = C * (4 / Real.pi) ^ 2 := by
          dsimp [a]
          field_simp [hε.ne']
    have hTgrad : ‖fderiv ℝ T (x, r)‖ ≤ 144 := by
      apply norm_fderiv_le_of_lip' (𝕜 := ℝ) (C := 144) (by norm_num)
      have hpSmall : ‖(x, r)‖ ≤ 1 / 16 := hpBound
      filter_upwards [Metric.ball_mem_nhds (x, r) (by norm_num : (0 : ℝ) < 1 / 4)]
        with q hq
      have hqclose : ‖q - (x, r)‖ < 1 / 4 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hq
      have hqBound : ‖q‖ ≤ 1 := by
        calc
          ‖q‖ = ‖(q - (x, r)) + (x, r)‖ := by congr 1 <;> abel
          _ ≤ ‖q - (x, r)‖ + ‖(x, r)‖ := norm_add_le _ _
          _ ≤ 1 / 4 + 1 / 16 :=
            le_of_lt (add_lt_add_of_lt_of_le hqclose hpSmall)
          _ ≤ 1 := by norm_num
      have hPp := hPupper (x, r) (hpBound.trans (by norm_num))
      have hPq := hPupper q hqBound
      have hPp0 := hPnonneg (x, r)
      have hPq0 := hPnonneg q
      have hPdelta := hPdiff q hqBound
      have hSdelta :
          |S q - S (x, r)| ≤ 144 * ε ^ 2 * ‖q - (x, r)‖ := by
        rw [hS_eq, hS_eq]
        have hfactor :
            |(P q) ^ 2 - (P (x, r)) ^ 2| =
              |P q - P (x, r)| * (P q + P (x, r)) := by
          calc
            _ = |(P q - P (x, r)) * (P q + P (x, r))| := by congr 1 <;> ring
            _ = |P q - P (x, r)| * |P q + P (x, r)| := abs_mul _ _
            _ = _ := by rw [abs_of_nonneg (add_nonneg hPq0 hPp0)]
        rw [hfactor]
        calc
          |P q - P (x, r)| * (P q + P (x, r)) ≤
              (8 * ε * ‖q - (x, r)‖) * (P q + P (x, r)) :=
            mul_le_mul_of_nonneg_right hPdelta (add_nonneg hPq0 hPp0)
          _ ≤ (8 * ε * ‖q - (x, r)‖) * (18 * ε) := by
            apply mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [hPq, hPp]
          _ = 144 * ε ^ 2 * ‖q - (x, r)‖ := by ring
      have hTdelta :
          ‖T q - T (x, r)‖ ≤ 144 * ‖q - (x, r)‖ := by
        rw [Real.norm_eq_abs]
        have hdiff : T q - T (x, r) = a * (S q - S (x, r)) := by
          simp [T, smul_eq_mul]
          ring
        rw [hdiff, abs_mul, abs_of_nonneg (by dsimp [a]; positivity)]
        calc
          a * |S q - S (x, r)| ≤ a * (144 * ε ^ 2 * ‖q - (x, r)‖) :=
            mul_le_mul_of_nonneg_left hSdelta (by dsimp [a]; positivity)
          _ = 144 * ‖q - (x, r)‖ := by dsimp [a]; field_simp [hε.ne']
      simpa [Real.norm_eq_abs, dist_eq_norm, norm_sub_rev] using hTdelta
    have hsqrtHessian :
        ‖iteratedFDeriv ℝ 2 (fun q ↦ Real.sqrt (T q)) (x, r)‖ ≤
          C * (4 / Real.pi) ^ 2 + 144 ^ 2 := by
      have h := norm_iteratedFDeriv_two_sqrt_comp_le hTcont hTpositive
        144 (C * (4 / Real.pi) ^ 2) 1 1
        (by norm_num) (by positivity) (by norm_num) (by norm_num)
        hTgrad hThessian
        (sqrt_first_derivative_norm_le_of_half_le hTlower)
        (sqrt_hessian_norm_le_of_half_le hTlower)
      simpa using h
    let G : (ℝ × ℝ) → ℝ := fun q ↦ ε • Real.sqrt (T q)
    have hGcont : ContDiffAt ℝ 2 G (x, r) := by
      have hroot : ContDiffAt ℝ 2
          (fun q ↦ Real.sqrt (T q)) (x, r) :=
        (Real.contDiffAt_sqrt hTpositive.ne').comp (x, r) hTcont
      dsimp [G]
      exact hroot.const_smul ε
    have hGbound :
        ‖iteratedFDeriv ℝ 2 G (x, r)‖ ≤
          (C * (4 / Real.pi) ^ 2 + 144 ^ 2) * ε := by
      have hroot : ContDiffAt ℝ 2 (fun q ↦ Real.sqrt (T q)) (x, r) :=
        (Real.contDiffAt_sqrt hTpositive.ne').comp (x, r) hTcont
      have hscale := iteratedFDeriv_const_smul_apply' (i := 2) (a := ε) hroot
      change ‖iteratedFDeriv ℝ 2 (fun q ↦ ε • Real.sqrt (T q)) (x, r)‖ ≤ _
      rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      calc
        ε * ‖iteratedFDeriv ℝ 2 (fun q ↦ Real.sqrt (T q)) (x, r)‖ ≤
            ε * (C * (4 / Real.pi) ^ 2 + 144 ^ 2) :=
          mul_le_mul_of_nonneg_left hsqrtHessian hε.le
        _ = (C * (4 / Real.pi) ^ 2 + 144 ^ 2) * ε := by ring
    have hPcontinuous : Continuous P := by
      dsimp [P]
      exact (costaInvariantTorusSaddleScale_continuous.comp
        contMDiff_costaTorusProjection.continuous).comp hA_smooth.continuous
    have hPpositive : 0 < P (x, r) := by
      have h := hboundaryBand.1
      dsimp [P, A] at h ⊢
      linarith
    have hPevent : ∀ᶠ q in nhds (x, r), 0 < P q :=
      hPcontinuous.continuousAt.eventually (Ioi_mem_nhds hPpositive)
    have hTroot (q : ℝ × ℝ) (hq : 0 < P q) :
        P q = ε * Real.sqrt (T q) := by
      rw [hTformula q, Real.sqrt_sq_eq_abs, abs_of_pos (div_pos hq hε)]
      field_simp [hε.ne']
    have hP_eq_G : P =ᶠ[nhds (x, r)] G := by
      filter_upwards [hPevent] with q hq
      simpa [G, smul_eq_mul] using hTroot q hq
    have hDerivEq := hP_eq_G.iteratedFDeriv (𝕜 := ℝ) 2
    have hDerivEqAt : iteratedFDeriv ℝ 2 P (x, r) =
        iteratedFDeriv ℝ 2 G (x, r) := hDerivEq.self_of_nhds
    have hnormEq : ‖iteratedFDeriv ℝ 2 P (x, r)‖ =
        ‖iteratedFDeriv ℝ 2 G (x, r)‖ := congrArg norm hDerivEqAt
    simpa [L, P, A] using hnormEq ▸ hGbound
  · refine ⟨?_, ?_⟩
    · intro x hx r hstrip
      have hwide : |r - c.graphFunction x| ≤ 1 / 64 :=
        hstrip.trans (by norm_num)
      exact hband x hx r hwide
    · exact ⟨hgraphData, hgraphSlope⟩

/-- The actual Costa physical level has a fixed-width superlevel collar on
each radial-root article graph. The width is independent of the hole radius
and the unit direction. Its proof uses the local Hessian bound only inside the
proved positive-level strip. -/
theorem costaActualArticleGraph_fixed_superlevel_collar
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ L > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ, ‖y‖ = 1 →
      ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
        ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
        (∀ t : ℝ,
          (1 / 2 : ℝ) ≤
            ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ∧
          ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ≤ 2 ∧
          (radius t ∈ Ioo (1 / 2) (3 / 2) ∧
            ε • (radius t • saddleUnitCircleDirection y t) ∈
              saddleHorizontalChart.target ∧
            ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
              saddleGraphHeight
                (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2)) ∧
        ∀ t₀ : ℝ,
          ∃ c : CostaBoundaryProjectionFlatteningChart
              (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀,
            (∀ x ∈ closedBall 0 (1 / 32 : ℝ),
              ‖deriv c.graphFunction x‖ ≤ 1) ∧
            ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32 : ℝ), ∀ r : ℝ,
              |r - c.graphFunction x| ≤ min (1 / 128 : ℝ) (1 / (16 * L)) →
              (ε ≤
                (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
              (costaArticleGraphAffineMap
                    (saddleRescaledBoundaryArticleCoordinate ε radius y)
                    t₀ (ε / Real.pi) omega (x, r)) ↔
                r ≤ c.graphFunction x) ∧
              (ε <
                (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
                  (costaArticleGraphAffineMap
                    (saddleRescaledBoundaryArticleCoordinate ε radius y)
                    t₀ (ε / Real.pi) omega (x, r)) ↔
                r < c.graphFunction x) := by
  obtain ⟨L, hL, ε₀, hε₀, hfamily⟩ :=
    costaActualArticleGraph_physical_level_hessian_on_strip hHM
  refine ⟨L, hL, ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  obtain ⟨radius, hradius, hcurve, hcharts, hspeed⟩ :=
    hfamily ε hε hεsmall y hy
  refine ⟨radius, hradius, hcurve, ?_, ?_⟩
  · intro t
    exact hspeed t
  intro t₀
  obtain ⟨c, hdata⟩ := hcharts t₀
  rcases hdata with ⟨hHessianStrip, hrest⟩
  rcases hrest with ⟨hband, hrest⟩
  rcases hrest with ⟨hgraphData, hgraphSlope⟩
  refine ⟨c, hgraphSlope, ?_⟩
  let A : (ℝ × ℝ) → ℂ := costaArticleGraphAffineMap
    (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀
      (ε / Real.pi) omega
  let F : (ℝ × ℝ) → ℝ := fun p ↦
    (costaInvariantTorusSaddleScale ∘ costaTorusProjection) (A p)
  have hA : ContDiff ℝ ∞ A := by
    let γ := saddleRescaledBoundaryArticleCoordinate ε radius y
    let v : ℝ := ‖deriv γ t₀‖
    let u : ℂ := v⁻¹ • deriv γ t₀
    let n : ℂ := Complex.I * u
    let K : (ℝ × ℝ) →L[ℝ] ℂ :=
      (ε / Real.pi) • costaArticleGraphFrameLinearMap v u n
    change ContDiff ℝ ∞
      ((fun _ : ℝ × ℝ => omega + (ε / Real.pi) • γ t₀) + fun q => K q)
    exact contDiff_const.add K.contDiff
  have hxclosed (x : ℝ)
      (hx : x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32 : ℝ)) :
      x ∈ closedBall 0 (1 / 32 : ℝ) := by
    have hx' : -(1 / 32 : ℝ) ≤ x ∧ x ≤ 1 / 32 := by simpa using hx
    have hxabs : |x| ≤ 1 / 32 := by
      rw [abs_le]
      exact hx'
    simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using hxabs
  have hFlocal (x : ℝ)
      (hx : x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32 : ℝ))
      (r : ℝ) (hr : |r - c.graphFunction x| ≤ 1 / 128) :
      ContDiffAt ℝ 2 F (x, r) := by
    have hxB := hxclosed x hx
    have hrWide : |r - c.graphFunction x| ≤ 1 / 64 :=
      hr.trans (by norm_num)
    have hpositive : 0 < F (x, r) := by
      have h := (hband x hxB r hrWide).1
      have h' : (7 / 8 : ℝ) * ε ≤ F (x, r) := by simpa [F, A] using h
      exact lt_of_lt_of_le (by positivity) h'
    let z : ℂ := A (x, r)
    have hqNe : costaTorusProjection z ≠ costaTorusProjection omega := by
      intro he
      have hzero : costaInvariantTorusSaddleScale (costaTorusProjection z) = 0 := by
        rw [he]
        exact costaInvariantTorusSaddleScale_saddle
      have hFzero : F (x, r) = 0 := by
        change costaInvariantTorusSaddleScale (costaTorusProjection z) = 0
        exact hzero
      linarith
    have hscale : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞
        costaInvariantTorusSaddleScale (costaTorusProjection z) :=
      costaInvariantTorusSaddleScale_contMDiffAt _ hqNe
    have hprojection : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
        costaTorusProjection z := contMDiff_costaTorusProjection z
    have hscaleProjection : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞
        (costaInvariantTorusSaddleScale ∘ costaTorusProjection) z :=
      hscale.comp z hprojection
    have hAAt : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ A (x, r) :=
      hA.contMDiff.contMDiffAt
    have hlevel : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ F (x, r) := by
      change ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
        ((costaInvariantTorusSaddleScale ∘ costaTorusProjection) ∘ A) (x, r)
      exact hscaleProjection.comp (x, r) hAAt
    exact hlevel.contDiffAt.of_le (by norm_num)
  have hHessianLocal (x : ℝ)
      (hx : x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32 : ℝ))
      (r : ℝ) (hr : |r - c.graphFunction x| ≤ 1 / 128) :
      ‖fderiv ℝ (fderiv ℝ F) (x, r)‖ ≤ L * ε := by
    have hxB := hxclosed x hx
    have hnorm : ‖fderiv ℝ (fderiv ℝ F) (x, r)‖ =
        ‖iteratedFDeriv ℝ 2 F (x, r)‖ := by
      rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1)
        (f := F) (x := (x, r))]
      simp only [norm_iteratedFDeriv_one]
    rw [hnorm]
    simpa [F, A] using hHessianStrip x hxB r hr
  have hboundary (x : ℝ)
      (hx : x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32 : ℝ)) :
      F (x, c.graphFunction x) = ε := by
    have hxB := hxclosed x hx
    simpa [F, A] using (hgraphData x hxB).1
  have hnegative (x : ℝ)
      (hx : x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32 : ℝ)) :
      fderiv ℝ F (x, c.graphFunction x) (0, 1) ≤ -(ε / 8) := by
    have hxB := hxclosed x hx
    simpa [F, A] using (hgraphData x hxB).2
  have hmodulus := vertical_derivative_lipschitz_of_hessian_bound_on_graph_tube
    (-(1 / 32 : ℝ)) (1 / 32 : ℝ) c.graphFunction F
    (1 / 128 : ℝ) (L * ε) hFlocal hHessianLocal
  have hside := superlevel_side_of_uniform_vertical_derivative_modulus
    (-(1 / 32 : ℝ)) (1 / 32 : ℝ) ε c.graphFunction F
    (1 / 128 : ℝ) (by norm_num) hFlocal hboundary
    (ε / 8) (L * ε) (by positivity) (mul_pos hL hε) hnegative
    (fun x hx r hr => hmodulus x hx r (c.graphFunction x) hr (by norm_num))
  have hsideStrict := strict_superlevel_side_of_uniform_vertical_derivative_modulus
    (-(1 / 32 : ℝ)) (1 / 32 : ℝ) ε c.graphFunction F
    (1 / 128 : ℝ) (by norm_num) hFlocal hboundary
    (ε / 8) (L * ε) (by positivity) (mul_pos hL hε) hnegative
    (fun x hx r hr => hmodulus x hx r (c.graphFunction x) hr (by norm_num))
  have hwidth : (ε / 8) / (2 * (L * ε)) = 1 / (16 * L) := by
    field_simp [ne_of_gt hε, ne_of_gt hL]
    ring
  intro x hx r hr
  have hr' : |r - c.graphFunction x| ≤
      min (1 / 128 : ℝ) ((ε / 8) / (2 * (L * ε))) := by
    simpa only [hwidth] using hr
  exact ⟨(by simpa [F, A] using hside x hx r hr'),
    (by simpa [F, A] using hsideStrict x hx r hr')⟩

end SteklovLean.Costa
