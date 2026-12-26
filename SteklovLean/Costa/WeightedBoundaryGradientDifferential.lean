module

public import SteklovLean.Costa.WeightedBoundaryDifferential

@[expose] public section

/-! The intrinsic boundary differential of the full source covector is its
actual Hessian composed with the genuine inclusion tangent. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
namespace SteklovLean.Costa
open Manifold
open scoped Topology ContDiff Manifold NNReal

lemma costa_exists_weighted_boundary_gradient_differential_radius
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ hρle : ρ ≤ costaBoundaryNormalRadius hHM,
      ∀ (ε : ℝ) (hε : 0 < ε) (hερ : ε < ρ) (α : ℝ≥0)
        (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
        let hεnormal := hερ.trans_le hρle
        let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
        let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
        ∀ q : CostaPhysicalHoleBoundary ε,
          mvfderiv 𝓘(ℝ, ℝ) (costaWeightedSourceBoundaryGradient hHM ε hε α u) q =
            (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
              (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 (costaPhysicalBoundaryToHole ε q)).comp
              (costaBoundaryFlatDifferential hHM ε hε hεatlas q) ∧
          mvfderiv 𝓘(ℝ, ℝ) (costaWeightedSourceBoundaryGradient hHM ε hε α u) q
            (costaBoundaryCanonicalTangent hHM ε hε hεnormal q) =
            scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
              (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 (costaPhysicalBoundaryToHole ε q)
              (complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε q)) := by
  obtain ⟨ρ₀, hρ₀, _, hcoords⟩ := costa_exists_weighted_source_closed_boundary_coordinates hHM
  let ρ := min (costaBoundaryNormalRadius hHM) ρ₀
  have hρ : 0 < ρ := lt_min (costaBoundaryNormalRadius_pos hHM) hρ₀
  have hρle : ρ ≤ costaBoundaryNormalRadius hHM := min_le_left _ _
  refine ⟨ρ, hρ, hρle, ?_⟩
  intro ε hε hερ α u
  let hεnormal := hερ.trans_le hρle
  let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  change ∀ q : CostaPhysicalHoleBoundary ε, _ ∧ _
  intro q
  obtain ⟨d, r, V, ψ, hr, hqs, hcenter, hd, hside, hV, hSV, hψ, hproj, hT, hU, _⟩ :=
    hcoords ε hε (hερ.trans_le (min_le_right _ _)) q.val q.property
  let H := scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
  have hD : mvfderiv 𝓘(ℝ, ℝ) (costaWeightedSourceBoundaryGradient hHM ε hε α u) q =
      (H (costaPhysicalBoundaryToHole ε q)).comp (costaBoundaryFlatDifferential hHM ε hε hεatlas q) := by
    apply costaBoundary_value_differential_of_closed_lift_coordinates hHM ε hε hεatlas
      u.val.2.1 H _ q d r V ψ hr hqs hcenter hd hside hV hSV hψ hproj hT hU
    exact u.property.2
  refine ⟨hD, ?_⟩
  rw [hD]
  change H (costaPhysicalBoundaryToHole ε q)
    (costaBoundaryFlatDifferential hHM ε hε hεatlas q
      (costaBoundaryCanonicalTangent hHM ε hε hεnormal q)) = _
  rw [costaBoundaryCanonicalTangent_flat_image hHM ε hε hεnormal]

end SteklovLean.Costa
