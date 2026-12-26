module

public import SteklovLean.Costa.FlatTorusLocalLipschitz

@[expose] public section

/-! Actual smooth boundary charts extend locally to scalar functions on the
ambient flat torus. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set Manifold Topology
open scoped Topology Manifold ContDiff NNReal

lemma costaBoundary_chart_exists_smooth_ambient_extension
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
      costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    ∀ (q : CostaPhysicalHoleBoundary ε)
      (c : OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ),
      c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) → q ∈ c.source →
      ∃ G : CostaParameterTorus → ℝ,
        ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ G q.val ∧
        ∀ᶠ p in 𝓝 q, G p.val = c p := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundary_isManifold hHM ε hε hερ
  change ∀ (q : CostaPhysicalHoleBoundary ε)
      (c : OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ),
      c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) → q ∈ c.source →
      ∃ G : CostaParameterTorus → ℝ,
        ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ G q.val ∧
        ∀ᶠ p in 𝓝 q, G p.val = c p
  intro q c hc hqc
  let e := costaPhysicalBoundaryChart hHM ε hε hερ q
  let d := costaBoundaryAmbientFrame hHM ε hε hερ q
  let g : CostaParameterTorus → ℝ := fun p => (d p).2
  have hsource : q ∈ e.source := (costaBoundaryFrame_properties hHM ε hε hερ q).1
  have hd : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ d q.val :=
    (costaBoundaryFrame_properties hHM ε hε hερ q).2.2.1.contMDiffAt
      (d.open_source.mem_nhds hsource)
  have hsnd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ Prod.snd :=
    contDiff_snd.contMDiff
  have hg : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ g q.val :=
    hsnd.contMDiffAt.comp q.val hd
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    IsManifold.chart_mem_maximalAtlas q
  have hi := contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hsource)
  have hcq := contMDiffAt_of_mem_maximalAtlas hc hqc
  have htransition : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (c ∘ e.symm) (e q) := by
    apply ContMDiffAt.comp (e q) _ hi
    simpa only [e.left_inv hsource] using hcq
  refine ⟨(c ∘ e.symm) ∘ g, htransition.comp q.val hg, ?_⟩
  filter_upwards [e.open_source.mem_nhds hsource] with p hp
  change c (e.symm (e p)) = c p
  rw [e.left_inv hp]

/-- Boundary coordinate distance is locally controlled by the inherited
ambient quotient distance, on a genuine neighborhood in the actual boundary. -/
lemma costaBoundary_chart_locally_lipschitz
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
      costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    ∀ (q : CostaPhysicalHoleBoundary ε)
      (c : OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ),
      c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) → q ∈ c.source →
      ∃ U : Set (CostaPhysicalHoleBoundary ε), IsOpen U ∧ q ∈ U ∧ U ⊆ c.source ∧
        ∃ K : ℝ≥0, LipschitzOnWith K c U := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  change ∀ (q : CostaPhysicalHoleBoundary ε)
      (c : OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ),
      c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) → q ∈ c.source →
      ∃ U : Set (CostaPhysicalHoleBoundary ε), IsOpen U ∧ q ∈ U ∧ U ⊆ c.source ∧
        ∃ K : ℝ≥0, LipschitzOnWith K c U
  intro q c hc hqc
  obtain ⟨G, hG, hEq⟩ :=
    costaBoundary_chart_exists_smooth_ambient_extension hHM ε hε hερ q c hc hqc
  obtain ⟨V, hV, hqV, K, hK⟩ :=
    costaTorus_contMDiffAt_locally_lipschitz G q.val (hG.of_le (by simp))
  have hN : {p : CostaPhysicalHoleBoundary ε | G p.val = c p} ∩
      (Subtype.val ⁻¹' V) ∩ c.source ∈ 𝓝 q :=
    inter_mem (inter_mem hEq
      ((hV.preimage continuous_subtype_val).mem_nhds hqV))
      (c.open_source.mem_nhds hqc)
  obtain ⟨U, hUsub, hUopen, hUq⟩ := _root_.mem_nhds_iff.mp hN
  refine ⟨U, hUopen, hUq, fun p hp => (hUsub hp).2, K,
    LipschitzOnWith.of_dist_le_mul ?_⟩
  intro p hp r hr
  have hep := (hUsub hp).1.1
  have her := (hUsub hr).1.1
  change G p.val = c p at hep
  change G r.val = c r at her
  rw [← hep, ← her]
  exact hK.dist_le_mul p.val (hUsub hp).1.2 r.val (hUsub hr).1.2

end SteklovLean.Costa
