module

public import SteklovLean.Costa.BoundaryCovectorPairingDerivative
public import SteklovLean.Costa.WeightedBoundaryGradientDifferential
public import SteklovLean.Costa.WeightedRobinRegularity

@[expose] public section

/-! Genuine canonical arclength derivative of the full source's flat outward
normal trace: Hessian on tangent/normal plus gradient on normal variation. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
namespace SteklovLean.Costa
open Manifold
open scoped Topology ContDiff Manifold NNReal

lemma costa_exists_weighted_flat_normal_arclength_formula_radius
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ hρle : ρ ≤ costaBoundaryNormalRadius hHM,
      ∀ (ε : ℝ) (hε : 0 < ε) (hερ : ε < ρ) (α : ℝ≥0)
        (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
        let hεnormal := hερ.trans_le hρle
        let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
        let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
        ∀ q : CostaPhysicalHoleBoundary ε,
          costaBoundaryArclengthDerivative hHM ε hε hεnormal
            (costaWeightedSourceBoundaryFlatNormalReading hHM ε hε α u) q =
            scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
              (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 (costaPhysicalBoundaryToHole ε q)
              (complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε q))
              (costaBoundaryFlatOutwardNormal ε q) +
            costaWeightedSourceBoundaryGradient hHM ε hε α u q
              (mvfderiv 𝓘(ℝ, ℝ) (costaBoundaryFlatOutwardNormal ε) q
                (costaBoundaryCanonicalTangent hHM ε hε hεnormal q)) := by
  obtain ⟨ρg, hρg, hgle, hgrad⟩ := costa_exists_weighted_boundary_gradient_C1_radius hHM
  obtain ⟨ρd, hρd, hdle, hdiff⟩ := costa_exists_weighted_boundary_gradient_differential_radius hHM
  let ρ := min ρg ρd
  have hρ : 0 < ρ := lt_min hρg hρd
  have hρle : ρ ≤ costaBoundaryNormalRadius hHM := (min_le_right _ _).trans hdle
  refine ⟨ρ, hρ, hρle, ?_⟩
  intro ε hε hερ α u
  let hεnormal := hερ.trans_le hρle
  let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  change ∀ q : CostaPhysicalHoleBoundary ε, _
  intro q
  have hεg : ε < ρg := hερ.trans_le (min_le_left _ _)
  have hεd : ε < ρd := hερ.trans_le (min_le_right _ _)
  have hG : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (costaWeightedSourceBoundaryGradient hHM ε hε α u) := hgrad ε hε hεg α u
  have hN : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (costaBoundaryFlatOutwardNormal ε) :=
    contMDiff_costaBoundaryFlatOutwardNormal hHM ε hε hεnormal
  have he := mvfderiv_boundary_covector_pairing
    ((hG q).mdifferentiableAt (by norm_num)) ((hN q).mdifferentiableAt (by simp))
    (costaBoundaryCanonicalTangent hHM ε hε hεnormal q)
  have hH := (hdiff ε hε hεd α u q).2
  rw [hH] at he
  exact he

end SteklovLean.Costa
