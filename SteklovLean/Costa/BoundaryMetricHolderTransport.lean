module

public import SteklovLean.Costa.BoundaryChartAmbientExtension
public import SteklovLean.Costa.CompactHolderGluing

@[expose] public section

/-! Transport coordinate Holder estimates to the actual boundary metric. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set Manifold Topology
open scoped Topology Manifold ContDiff NNReal

variable {F : Type*} [NormedAddCommGroup F]

/-- The boundary neighborhood and chart constant depend only on the geometric
chart and coordinate set, simultaneously for all functions and exponents. -/
lemma costaBoundary_chart_Holder_transport_uniform
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
      costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    ∀ (q : CostaPhysicalHoleBoundary ε)
      (c : OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ),
      c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) → q ∈ c.source →
      ∀ S : Set ℝ, S ∈ 𝓝 (c q) →
      ∃ U : Set (CostaPhysicalHoleBoundary ε), IsOpen U ∧ q ∈ U ∧ U ⊆ c.source ∧
        ∃ K : ℝ≥0, ∀ (f : CostaPhysicalHoleBoundary ε → F) (α C : ℝ≥0),
          HolderOnWith C α (f ∘ c.symm) S → HolderOnWith (C * K ^ (α : ℝ)) α f U := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  change ∀ (q : CostaPhysicalHoleBoundary ε)
      (c : OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ),
      c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) → q ∈ c.source →
      ∀ S : Set ℝ, S ∈ 𝓝 (c q) →
      ∃ U : Set (CostaPhysicalHoleBoundary ε), IsOpen U ∧ q ∈ U ∧ U ⊆ c.source ∧
        ∃ K : ℝ≥0, ∀ (f : CostaPhysicalHoleBoundary ε → F) (α C : ℝ≥0),
          HolderOnWith C α (f ∘ c.symm) S → HolderOnWith (C * K ^ (α : ℝ)) α f U
  intro q c hc hqc S hS
  obtain ⟨V, hVopen, hqV, hVsource, K, hK⟩ :=
    costaBoundary_chart_locally_lipschitz hHM ε hε hερ q c hc hqc
  have hN : V ∩ c ⁻¹' S ∈ 𝓝 q :=
    inter_mem (hVopen.mem_nhds hqV)
      ((c.continuousAt hqc).preimage_mem_nhds hS)
  obtain ⟨U, hUsub, hUopen, hUq⟩ := _root_.mem_nhds_iff.mp hN
  have hUV : U ⊆ V := fun p hp => (hUsub hp).1
  refine ⟨U, hUopen, hUq, hUV.trans hVsource, K, ?_⟩
  intro f α C hf
  have hcomp := hf.comp (hK.mono hUV).holderOnWith
    (show MapsTo c U S from fun p hp => (hUsub hp).2)
  simp only [mul_one] at hcomp
  intro p hp r hr
  have hpleft := c.left_inv (hVsource (hUV hp))
  have hrleft := c.left_inv (hVsource (hUV hr))
  simpa only [Function.comp_apply, hpleft, hrleft] using hcomp p hp r hr

/-- A coordinate Holder estimate on a neighborhood gives a Holder estimate
on an actual open boundary neighborhood, for the inherited quotient metric. -/
lemma costaBoundary_chart_Holder_transport
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
      costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    ∀ (q : CostaPhysicalHoleBoundary ε)
      (c : OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ),
      c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) → q ∈ c.source →
      ∀ (f : CostaPhysicalHoleBoundary ε → F) (α C : ℝ≥0) (S : Set ℝ),
      S ∈ 𝓝 (c q) → HolderOnWith C α (f ∘ c.symm) S →
      ∃ U : Set (CostaPhysicalHoleBoundary ε), IsOpen U ∧ q ∈ U ∧ U ⊆ c.source ∧
        ∃ K : ℝ≥0, HolderOnWith (C * K ^ (α : ℝ)) α f U := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  change ∀ q c hc hqc f α C S hS hf, _
  intro q c hc hqc f α C S hS hf
  obtain ⟨U, hU, hqU, hsource, K, hK⟩ :=
    costaBoundary_chart_Holder_transport_uniform (F := F) hHM ε hε hερ q c hc hqc S hS
  exact ⟨U, hU, hqU, hsource, K, hK f α C hf⟩

/-- Coordinate Holder control near every point yields global Holder membership
for the actual boundary quotient metric. Constants may depend on epsilon. -/
lemma costaBoundary_memHolder_of_coordinate_Holder
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
      costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    ∀ (α : ℝ≥0) (f : C(CostaPhysicalHoleBoundary ε, F)),
      (∀ q : CostaPhysicalHoleBoundary ε,
        ∃ c : OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ,
          c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) ∧
          q ∈ c.source ∧ ∃ (C : ℝ≥0) (S : Set ℝ), S ∈ 𝓝 (c q) ∧
            HolderOnWith C α (f ∘ c.symm) S) → MemHolder α f := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  change ∀ (α : ℝ≥0) (f : C(CostaPhysicalHoleBoundary ε, F)),
      (∀ q : CostaPhysicalHoleBoundary ε,
        ∃ c : OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ,
          c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) ∧
          q ∈ c.source ∧ ∃ (C : ℝ≥0) (S : Set ℝ), S ∈ 𝓝 (c q) ∧
            HolderOnWith C α (f ∘ c.symm) S) → MemHolder α f
  intro α f hf
  apply compact_memHolder_of_locally_holder α f
  intro q
  obtain ⟨c, hc, hqc, C, S, hS, hcoordinate⟩ := hf q
  obtain ⟨U, hU, hqU, _, K, hK⟩ :=
    costaBoundary_chart_Holder_transport hHM ε hε hερ q c hc hqc f α C S hS hcoordinate
  exact ⟨U, hU, hqU, C * K ^ (α : ℝ), hK⟩

end SteklovLean.Costa
