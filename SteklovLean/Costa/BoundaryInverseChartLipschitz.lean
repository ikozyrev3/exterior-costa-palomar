module

public import SteklovLean.Costa.FlatTorusLocalMetric

@[expose] public section

/-! Inverse chart control for the actual inherited flat boundary metric. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set Manifold Topology
open scoped Topology NNReal Manifold ContDiff

lemma costaBoundary_inverse_chart_locally_lipschitz
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
      costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    ∀ c : OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ,
      c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) →
      LocallyLipschitzOn c.target c.symm := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  change ∀ c : OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ,
    c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) →
      LocallyLipschitzOn c.target c.symm
  intro c hc t ht
  obtain ⟨U, hU, hqU, L, hL, _, _, hdist⟩ :=
    costaPhysicalBoundary_exists_smooth_isometric_lift hHM ε hε hερ (c.symm t)
  have hi := contMDiffAt_symm_of_mem_maximalAtlas hc ht
  have hLc := (hL.contMDiffAt (hU.mem_nhds hqU)).comp t hi
  have hF : ContDiffAt ℝ 1 (L ∘ c.symm) t :=
    (hLc.of_le (by simp)).contDiffAt
  obtain ⟨K, T, hT, hK⟩ := hF.exists_lipschitzOnWith
  have hpre : c.symm ⁻¹' U ∈ 𝓝 t :=
    (c.symm.continuousAt ht).preimage_mem_nhds (hU.mem_nhds hqU)
  refine ⟨K, T ∩ c.symm ⁻¹' U,
    mem_nhdsWithin_of_mem_nhds (inter_mem hT hpre),
    LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [hdist (c.symm x) hx.2 (c.symm y) hy.2]
  exact hK.dist_le_mul x hx.1 y hy.1

lemma costaBoundary_inverse_chart_lipschitz_on_closed_core
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
      costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    ∀ c : OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ,
      c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) →
      ∀ a b : ℝ, Icc a b ⊆ c.target →
        ∃ K : ℝ≥0, LipschitzOnWith K c.symm (Icc a b) := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  change ∀ c, _ → ∀ a b, _ → _
  intro c hc a b hsub
  exact LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
    ((costaBoundary_inverse_chart_locally_lipschitz hHM ε hε hερ c hc).mono hsub)

end SteklovLean.Costa
