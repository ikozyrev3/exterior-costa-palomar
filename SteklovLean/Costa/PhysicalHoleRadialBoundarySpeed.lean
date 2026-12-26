module

public import SteklovLean.Costa.ActualGTRobinPhysicalCurve
public import SteklovLean.Costa.PhysicalHoleRadialFrontierGraph

@[expose] public section

/-! The global polar radius for the actual physical hole has an explicit
induced-flat boundary speed, obtained by composing its radial lift with the
actual boundary-subtype speed adapter. -/
noncomputable section
namespace SteklovLean.Costa

open Set
open scoped ContDiff Manifold Topology Bundle
set_option linter.style.haveILetI false

/-- In the exact saddle-centered polar chart, the actual physical-boundary
curve determined by the smooth frontier radius has speed squared
`radius^2 + radius'^2` in the induced flat boundary metric. -/
theorem costaPhysicalHoleBoundary_globalPolarRadius_speed_sq
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, ∃ hε₀atlas : ε₀ ≤ costaBoundaryAtlasRadius hHM,
        0 < ε₀ ∧
        ∀ ε : ℝ, ∀ hε : 0 < ε, ∀ hεsmall : ε < ε₀,
          let hεatlas : ε < costaBoundaryAtlasRadius hHM :=
            lt_of_lt_of_le hεsmall hε₀atlas
          letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
            costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
          letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
            costaPhysicalBoundary_isManifold hHM ε hε hεatlas
          letI := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
          ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
            (∀ θ : ℝ, radius (θ + 2 * Real.pi) = radius θ) ∧
            ∃ hfront : ∀ t : ℝ,
              costaTorusProjection
                (omega + radius t • costaPolarUnitDirection t) ∈
                  frontier (costaPhysicalHoleDomain ε),
              ∀ θ : ℝ,
                radius θ ∈ Ioo 0 costaEuclideanPositionSqRadialRadius ∧
                costaInvariantTorusSaddleScale
                  (costaTorusProjection
                    (omega + radius θ • costaPolarUnitDirection θ)) = ε ∧
                ‖costaEuclideanCover
                  (omega + radius θ • costaPolarUnitDirection θ)‖ = ε ∧
                costaTorusProjection
                  (omega + radius θ • costaPolarUnitDirection θ) ∈
                    frontier (costaPhysicalHoleDomain ε) ∧
                ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
                  (costaPhysicalHoleFrontierCurve ε
                    (fun t => omega + radius t • costaPolarUnitDirection t)
                    hfront) θ 1‖ ^ 2 =
                  radius θ ^ 2 + (deriv radius θ) ^ 2 := by
  obtain ⟨R, εglobal, _hRpos, hεglobal, hRrad, _hRquarter,
      _hεglobalfront, hglobal⟩ :=
    costaPhysicalHoleBoundary_exists_global_smooth_polar_radius hHM
  let ε₀ := min εglobal (costaBoundaryAtlasRadius hHM)
  have hε₀atlas : ε₀ ≤ costaBoundaryAtlasRadius hHM := min_le_right _ _
  have hε₀ : 0 < ε₀ :=
    lt_min hεglobal (costaBoundaryAtlasRadius_pos hHM)
  refine ⟨ε₀, hε₀atlas, hε₀, ?_⟩
  intro ε hε hεsmall
  have hεglobalSmall : ε < εglobal :=
    lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεatlas : ε < costaBoundaryAtlasRadius hHM :=
    lt_of_lt_of_le hεsmall hε₀atlas
  letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  letI := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  obtain ⟨radius, hradius, hperiod, hpolarSpec⟩ :=
    hglobal ε hε hεglobalSmall
  have hfront : ∀ t : ℝ,
      costaTorusProjection
        (omega + radius t • costaPolarUnitDirection t) ∈
          frontier (costaPhysicalHoleDomain ε) :=
    fun t => (hpolarSpec t).1.2.2.2
  have hdirection : ContDiff ℝ ∞ costaPolarUnitDirection :=
    contDiff_iff_contDiffAt.mpr costaPolarUnitDirection_contDiffAt
  let z : ℝ → ℂ := fun t => omega + radius t • costaPolarUnitDirection t
  have hz : ContDiff ℝ ∞ z := by
    dsimp [z]
    exact contDiff_const.add (hradius.smul hdirection)
  refine ⟨radius, hradius, hperiod, hfront, ?_⟩
  intro θ
  have hrange : radius θ ∈ Ioo 0 costaEuclideanPositionSqRadialRadius := by
    exact ⟨(hpolarSpec θ).1.1.1,
      lt_of_lt_of_le (hpolarSpec θ).1.1.2 hRrad⟩
  refine ⟨hrange, (hpolarSpec θ).1.2.1,
    (hpolarSpec θ).1.2.2.1, (hpolarSpec θ).1.2.2.2, ?_⟩
  have hspeed := costaPhysicalHoleFrontierCurve_speed_eq_lift_deriv_norm
    hHM ε hε hεatlas z hz hfront θ
  calc
    ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (costaPhysicalHoleFrontierCurve ε
          (fun t => omega + radius t • costaPolarUnitDirection t) hfront)
        θ 1‖ ^ 2 = ‖deriv z θ‖ ^ 2 := by
          rw [hspeed]
    _ = radius θ ^ 2 + (deriv radius θ) ^ 2 := by
          simpa [z] using costaPolarRadialLift_deriv_norm_sq radius hradius θ

end SteklovLean.Costa
