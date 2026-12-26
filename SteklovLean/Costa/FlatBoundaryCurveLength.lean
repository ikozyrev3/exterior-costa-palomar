module

public import SteklovLean.Costa.SmoothFlatBoundaryMetric

@[expose] public section

/-! Exact speed and Riemannian length readings in actual flat complex lifts. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set Manifold Bundle MeasureTheory
open scoped Topology ContDiff Manifold Bundle ENNReal

lemma norm_costaBoundaryFlatDifferential
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
    let := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
    ∀ (q : CostaPhysicalHoleBoundary ε) (v : TangentSpace 𝓘(ℝ, ℝ) q),
      ‖costaBoundaryFlatDifferential hHM ε hε hερ q v‖ = ‖v‖ := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
  change ∀ (q : CostaPhysicalHoleBoundary ε) (v : TangentSpace 𝓘(ℝ, ℝ) q), _
  intro q v
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
  change Real.sqrt (inner ℝ (costaBoundaryFlatDifferential hHM ε hε hερ q v)
    (costaBoundaryFlatDifferential hHM ε hε hερ q v)) =
      Real.sqrt (costaBoundaryFlatInner hHM ε hε hερ q v v)
  rw [costaBoundaryFlatInner_apply]

lemma norm_costaBoundaryFlat_lift_differential
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) (q : CostaPhysicalHoleBoundary ε)
    (L : CostaPhysicalHoleBoundary ε → ℂ) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
    let := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ L q →
      (∀ᶠ p in 𝓝 q, costaTorusProjection (L p) = p.val) →
      ∀ v : TangentSpace 𝓘(ℝ, ℝ) q, ‖mvfderiv 𝓘(ℝ, ℝ) L q v‖ = ‖v‖ := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
  change ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ L q → _ → ∀ v : TangentSpace 𝓘(ℝ, ℝ) q, _
  intro hL hproj v
  rw [← costaBoundaryFlatDifferential_eq_lift hHM ε hε hερ q L hL hproj]
  exact norm_costaBoundaryFlatDifferential hHM ε hε hερ q v

lemma costaBoundaryFlat_lift_curve_speed
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM)
    (γ : ℝ → CostaPhysicalHoleBoundary ε) (L : CostaPhysicalHoleBoundary ε → ℂ) (t : ℝ) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
    let := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ t →
      ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ L (γ t) →
      (∀ᶠ p in 𝓝 (γ t), costaTorusProjection (L p) = p.val) →
      ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (L ∘ γ) t 1‖ =
        ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ t 1‖ := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
  change MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ t → _ → _ → _
  intro hγ hL hproj
  rw [mfderiv_comp t (hL.mdifferentiableAt (by simp)) hγ]
  have hn := norm_costaBoundaryFlat_lift_differential hHM ε hε hερ (γ t) L hL hproj
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ t 1)
  rw [norm_tangentSpace_vectorSpace]
  exact hn


end SteklovLean.Costa
