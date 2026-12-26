module

public import SteklovLean.Costa.SaddleRobinBoundaryNormal

@[expose] public section

/-! Package the coordinate normal and the exact Costa-chart lift on one and
the same actual graph-sphere boundary parameter. -/
noncomputable section
namespace SteklovLean.Costa

open Set
open scoped NNReal ContDiff

set_option maxHeartbeats 3000000

/-- One actual article-coordinate boundary parameter carries both its
parameter-oriented unit normal and the exact original Costa-chart point. The
two independently constructed radial graphs are identified by uniqueness of
the actual graph-sphere root in `(1/2, 3/2)`. -/
theorem saddleRescaledSphereLevel_global_article_boundary_normal_with_original_lift
    (α : NNReal) (hα : α ≤ 1) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ, ‖y‖ = 1 →
      ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
        (∀ t : ℝ, radius (t + 2 * Real.pi) = radius t) ∧
        (∀ t : ℝ,
          radius t ∈ Ioo (1 / 2) (3 / 2) ∧
            ε • (radius t • saddleUnitCircleDirection y t) ∈
              saddleHorizontalChart.target ∧
            ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
              saddleGraphHeight
                (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2) ∧
        ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
        (∀ t : ℝ,
          saddleRescaledBoundaryArticleCoordinate ε radius y (t + 2 * Real.pi) =
            saddleRescaledBoundaryArticleCoordinate ε radius y t) ∧
        (∀ t : ℝ,
          (1 / 2 : ℝ) ≤
            ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖) ∧
        (∀ t : ℝ,
          ‖saddleRescaledBoundaryArticleUnitNormal ε radius y t‖ = 1) ∧
        (∀ t : ℝ,
          inner ℝ (saddleRescaledBoundaryArticleCoordinate ε radius y t)
            (saddleRescaledBoundaryArticleUnitNormal ε radius y t) < 0) ∧
        (∀ t : ℝ,
          omega + ((ε / Real.pi : ℝ) : ℂ) *
              saddleRescaledBoundaryArticleCoordinate ε radius y t =
            saddleHorizontalChart.symm
              (ε • (radius t • saddleUnitCircleDirection y t)) ∧
          ‖WithLp.toLp 2 (saddleParametrization
              (omega + ((ε / Real.pi : ℝ) : ℂ) *
                saddleRescaledBoundaryArticleCoordinate ε radius y t))‖ ^ 2 = ε ^ 2) := by
  obtain ⟨εnormal, hεnormal, hnormal⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_unit_normal_radial_component_negative
      α hα
  obtain ⟨εlift, hεlift, hlift⟩ :=
    saddleRescaledSphereLevel_exists_global_smooth_article_boundary_parameter
  obtain ⟨εroot, hεroot, hroot⟩ :=
    saddleRescaledSphereLevel_existsUnique_radial_root
  let ε₀ : ℝ := min εnormal (min εlift εroot)
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hεnormal (lt_min hεlift hεroot)
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  have hεnormal' : ε < εnormal := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεlift' : ε < εlift := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεroot' : ε < εroot := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨radiusN, hradiusN, hperiodN, hspecN, hcurveN, hcurvePeriodN,
      hspeedN, htangentHolderN, hunitN, hnormalHolderN, hradialN⟩ :=
    hnormal ε hε hεnormal' y hy
  obtain ⟨radiusL, hradiusL, hperiodL, hspecL, hcurveL, hcurvePeriodL,
      hliftL⟩ := hlift ε hε hεlift' y hy
  have hradiusEq (t : ℝ) : radiusN t = radiusL t := by
    obtain ⟨r₀, hr₀, hunique⟩ :=
      hroot ε hε hεroot' (saddleUnitCircleDirection y t)
        (saddleUnitCircleDirection_norm hy t)
    have hN : radiusN t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radiusN t • saddleUnitCircleDirection y t) ∈
          saddleHorizontalChart.target ∧
        ‖ε • (radiusN t • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight
            (ε • (radiusN t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 :=
      hspecN t
    have hL : radiusL t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radiusL t • saddleUnitCircleDirection y t) ∈
          saddleHorizontalChart.target ∧
        ‖ε • (radiusL t • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight
            (ε • (radiusL t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 :=
      hspecL t
    calc
      radiusN t = r₀ := hunique (radiusN t) hN
      _ = radiusL t := (hunique (radiusL t) hL).symm
  refine ⟨radiusN, hradiusN, hperiodN, hspecN, hcurveN, hcurvePeriodN,
    hspeedN, hunitN, hradialN, ?_⟩
  intro t
  have harticleEq :
      saddleRescaledBoundaryArticleCoordinate ε radiusN y t =
        saddleRescaledBoundaryArticleCoordinate ε radiusL y t := by
    simp [saddleRescaledBoundaryArticleCoordinate, hradiusEq t]
  refine ⟨?_, ?_⟩
  · rw [harticleEq]
    calc
      omega + ((ε / Real.pi : ℝ) : ℂ) *
          saddleRescaledBoundaryArticleCoordinate ε radiusL y t =
        saddleHorizontalChart.symm
          (ε • (radiusL t • saddleUnitCircleDirection y t)) := (hliftL t).1
      _ = saddleHorizontalChart.symm
          (ε • (radiusN t • saddleUnitCircleDirection y t)) := by
        rw [hradiusEq t]
  · rw [harticleEq]
    exact (hliftL t).2

end SteklovLean.Costa


