module

public import SteklovLean.Costa.BoundaryMetricHolderTransport
public import SteklovLean.Costa.CanonicalArclengthCore

@[expose] public section

/-! Global Holder regularity of the genuine canonical derivative of the
complete boundary graph, for the actual inherited quotient metric. -/
noncomputable section
universe u
namespace SteklovLean.Costa
open Filter Set Manifold Bundle
open scoped Topology NNReal ContDiff Manifold Bundle

set_option maxHeartbeats 1600000 in
lemma costaBoundaryArclength_memHolder_global
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    let := costaBoundaryFlatRiemannianBundle hHM ε hε (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    ∀ {ι : Type u} [Fintype ι] (r : ι → ℝ) (hr : ∀ i, 0 < r i) (α : ℝ≥0)
      (c : ι → OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ)
      (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε))
      (hsub : ∀ i, Icc (-r i) (r i) ⊆ (c i).target)
      (hcover : ∀ p, ∃ i, p ∈ boundaryChartOpenCore (c i) (r i))
      (hunit : ∀ i, ∀ t ∈ (c i).target, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (c i).symm t 1‖ = 1)
      (u : chartHolderBoundaryGraph r hr α c),
      MemHolder α (costaBoundaryArclengthDerivative hHM ε hε hερ
        (chartHolderBoundaryToContinuous r hr α c u)) := by
  let hεatlas := hερ.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  change ∀ {ι : Type u} [Fintype ι] r hr α c hc hsub hcover hunit u, _
  intro ι _ r hr α c hc hsub hcover hunit u
  let f := chartHolderBoundaryToContinuous r hr α c u
  have hf := chartHolderBoundary_contMDiff r hr α c hc hcover u
  let D := costaBoundaryArclengthDerivativeCMap hHM ε hε hερ f hf
  change MemHolder α D
  apply costaBoundary_memHolder_of_coordinate_Holder hHM ε hε hεatlas α D
  intro q
  obtain ⟨i, hqi⟩ := hcover q
  have hsource : q ∈ (c i).source := hqi.1
  have hinterval : c i q ∈ Ioo (-r i) (r i) := hqi.2
  have hlocal := (costaBoundaryArclength_Holder_on_closed_core hHM ε hε hερ
    r hr α c hc hsub hcover hunit u i).1
  refine ⟨c i, hc i, hsource, nnHolderNorm α
    (fun t : Icc (-r i) (r i) => D ((c i).symm t)),
    Icc (-r i) (r i), Icc_mem_nhds hinterval.1 hinterval.2, ?_⟩
  exact HolderWith.restrict_iff.mp hlocal.holderWith

end SteklovLean.Costa
