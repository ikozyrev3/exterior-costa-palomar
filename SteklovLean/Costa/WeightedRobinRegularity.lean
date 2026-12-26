module

public import SteklovLean.Costa.SmoothConormalScale
public import SteklovLean.Costa.WeightedBoundaryGradientRegularity

@[expose] public section

/-! C1 regularity of the full weighted source's physical normal and Robin
readings, using the actual outward normal and induced-metric scale. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
namespace SteklovLean.Costa
open scoped Topology ContDiff Manifold NNReal

def costaWeightedSourceBoundaryFlatNormalReading
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (q : CostaPhysicalHoleBoundary ε) : ℝ :=
  costaWeightedSourceBoundaryGradient hHM ε hε α u q (costaBoundaryFlatOutwardNormal ε q)

def costaWeightedSourceBoundaryMNormalReading
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (q : CostaPhysicalHoleBoundary ε) : ℝ :=
  costaBoundaryConormalScale hHM ε hεatlas q * costaWeightedSourceBoundaryFlatNormalReading hHM ε hε α u q

def costaWeightedSourceBoundaryRobinReading
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (q : CostaPhysicalHoleBoundary ε) : ℝ :=
  costaWeightedSourceBoundaryMNormalReading hHM ε hε hεatlas α u q +
    ε⁻¹ * costaWeightedSourceBoundaryValue hHM ε hε α u q

lemma costaWeightedSourceBoundaryRobinReading_article_formula
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (q : CostaPhysicalHoleBoundary ε) :
    costaWeightedSourceBoundaryRobinReading hHM ε hε hεatlas α u q =
      Real.exp (-costaConformalLogFactor (costaPhysicalBoundaryToRegular hHM ε hεatlas q)) *
        costaWeightedSourceBoundaryFlatNormalReading hHM ε hε α u q +
        ε⁻¹ * costaWeightedSourceBoundaryValue hHM ε hε α u q := by
  unfold costaWeightedSourceBoundaryRobinReading costaWeightedSourceBoundaryMNormalReading
  rw [costaBoundaryConormalScale_eq_exp_neg]

lemma costa_exists_weighted_boundary_Robin_C1_radius
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ hρle : ρ ≤ costaBoundaryNormalRadius hHM,
      ∀ (ε : ℝ) (hε : 0 < ε) (hερ : ε < ρ) (α : ℝ≥0)
        (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
        let hεatlas := (hερ.trans_le hρle).trans_le (costaBoundaryNormalRadius_le hHM)
        let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (costaWeightedSourceBoundaryFlatNormalReading hHM ε hε α u) ∧
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (costaWeightedSourceBoundaryMNormalReading hHM ε hε hεatlas α u) ∧
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (costaWeightedSourceBoundaryRobinReading hHM ε hε hεatlas α u) := by
  obtain ⟨ρg, hρg, hgle, hgrad⟩ := costa_exists_weighted_boundary_gradient_C1_radius hHM
  obtain ⟨ρv, hρv, hvle, hval⟩ := costa_exists_weighted_boundary_value_C2_radius hHM
  let ρ := min (costaBoundaryNormalRadius hHM) (min ρg ρv)
  have hρ : 0 < ρ := lt_min (costaBoundaryNormalRadius_pos hHM) (lt_min hρg hρv)
  have hρle : ρ ≤ costaBoundaryNormalRadius hHM := min_le_left _ _
  refine ⟨ρ, hρ, hρle, ?_⟩
  intro ε hε hερ α u
  let hεnormal := hερ.trans_le hρle
  let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (costaWeightedSourceBoundaryFlatNormalReading hHM ε hε α u) ∧
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (costaWeightedSourceBoundaryMNormalReading hHM ε hε hεatlas α u) ∧
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (costaWeightedSourceBoundaryRobinReading hHM ε hε hεatlas α u)
  have hεg : ε < ρg := hερ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεv : ε < ρv := hερ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hG : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (costaWeightedSourceBoundaryGradient hHM ε hε α u) := hgrad ε hε hεg α u
  have hN : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (costaBoundaryFlatOutwardNormal ε) :=
    (contMDiff_costaBoundaryFlatOutwardNormal hHM ε hε hεnormal).of_le (by simp)
  have hflat : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1
      (costaWeightedSourceBoundaryFlatNormalReading hHM ε hε α u) := hG.clm_apply hN
  have hm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1
      (costaWeightedSourceBoundaryMNormalReading hHM ε hε hεatlas α u) :=
    ((contMDiff_costaBoundaryConormalScale hHM ε hε hεatlas).of_le (by simp)).mul hflat
  have hv : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1
      (costaWeightedSourceBoundaryValue hHM ε hε α u) :=
    (hval ε hε hεv α u).of_le (by norm_num)
  exact ⟨hflat, hm, hm.add (contMDiff_const.mul hv)⟩

end SteklovLean.Costa
