module

public import SteklovLean.Costa.BoundaryMetricHolderTransport
public import SteklovLean.Costa.CompactPotentialHolder

@[expose] public section

/-! C1 fields on the actual compact boundary are Holder for the inherited
quotient metric, with constants allowed to depend on the fixed geometry. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace SteklovLean.Costa
open Filter Set Manifold
open scoped Topology ContDiff Manifold NNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma costaBoundary_C1_memHolder_one
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
    ∀ f : C(CostaPhysicalHoleBoundary ε, F),
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F) 1 f → MemHolder 1 f := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  change ∀ f : C(CostaPhysicalHoleBoundary ε, F), _ → _
  intro f hf
  apply costaBoundary_memHolder_of_coordinate_Holder hHM ε hε hεatlas 1 f
  intro q
  let c := chartAt ℝ q
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    IsManifold.chart_mem_maximalAtlas q
  have hqc : q ∈ c.source := mem_chart_source ℝ q
  have hi := contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hqc)
  have hfc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) 1 f (c.symm (c q)) := by
    rw [c.left_inv hqc]
    exact hf q
  have hread : ContDiffAt ℝ 1 (f ∘ c.symm) (c q) :=
    (hfc.comp (c q) (hi.of_le (by simp))).contDiffAt
  obtain ⟨K, S, hS, hL⟩ := hread.exists_lipschitzOnWith
  exact ⟨c, hc, hqc, K, S, hS, hL.holderOnWith⟩

lemma costaBoundary_C1_lipschitz
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
    ∀ f : C(CostaPhysicalHoleBoundary ε, F),
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F) 1 f → LipschitzWith (nnHolderNorm 1 f) f := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  change ∀ f : C(CostaPhysicalHoleBoundary ε, F), _ → _
  intro f hf
  exact holderWith_one.mp ((costaBoundary_C1_memHolder_one hHM ε hε hεatlas f hf).holderWith)

lemma costaBoundary_C1_memHolder
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
    ∀ (f : C(CostaPhysicalHoleBoundary ε, F)) (α : ℝ≥0), α ≤ 1 →
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F) 1 f → MemHolder α f := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  change ∀ (f : C(CostaPhysicalHoleBoundary ε, F)) (α : ℝ≥0), _ → _ → _
  intro f α hα hf
  let C : ℝ≥0 := nnHolderNorm 1 f + ‖f‖₊
  have hL : LipschitzWith C f := (costaBoundary_C1_lipschitz hHM ε hε hεatlas f hf).weaken
    (le_add_of_nonneg_right (by positivity))
  have hb (q : CostaPhysicalHoleBoundary ε) : ‖f q‖ ≤ (C : ℝ) :=
    (f.norm_coe_le_norm q).trans (by
      change ‖f‖ ≤ (nnHolderNorm 1 f : ℝ) + ‖f‖
      exact le_add_of_nonneg_left (by positivity))
  exact (compactLipschitz_holderWith f C hL hb α hα).memHolder

end SteklovLean.Costa
