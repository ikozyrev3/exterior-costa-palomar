module

public import SteklovLean.Costa.BoundaryInverseChartLipschitz
public import SteklovLean.Costa.GlobalCanonicalBoundaryHolder

@[expose] public section

/-! Exact function-class range of the actual complete boundary Holder graph. -/
noncomputable section
universe u
namespace SteklovLean.Costa
open Filter Set Manifold Bundle
open scoped Topology NNReal ContDiff Manifold Bundle

lemma chartHolderScaledToContinuous_range
    {M ι : Type*} [TopologicalSpace M] [CompactSpace M] [Fintype ι]
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) (α : ℝ≥0)
    (c : ι → OpenPartialHomeomorph M ℝ)
    (hcover : ∀ p, ∃ i, p ∈ boundaryChartOpenCore (c i) (r i))
    (ε : ℝ) (hε : 0 < ε) :
    Set.range (chartHolderScaledToContinuous r hr α c hcover ε hε) =
      Set.range (chartHolderBoundaryToContinuous r hr α c) := by
  ext f
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨(chartHolderScaledEquiv r hr α c hcover ε hε).symm v, rfl⟩
  · rintro ⟨u, rfl⟩
    refine ⟨chartHolderScaledEquiv r hr α c hcover ε hε u, ?_⟩
    change chartHolderBoundaryToContinuous r hr α c
      ((chartHolderScaledEquiv r hr α c hcover ε hε).symm
        (chartHolderScaledEquiv r hr α c hcover ε hε u)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]

set_option maxHeartbeats 1600000 in
lemma chartHolderBoundary_mem_range_of_coordinate_Holder
    {M ι : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace ℝ M] [Fintype ι]
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) (α : ℝ≥0)
    (c : ι → OpenPartialHomeomorph M ℝ)
    (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ M)
    (hsub : ∀ i, Icc (-r i) (r i) ⊆ (c i).target)
    (f : C(M, ℝ)) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f)
    (hD : ∀ i, MemHolder α (fun t : Icc (-r i) (r i) => deriv (f ∘ (c i).symm) t)) :
    f ∈ Set.range (chartHolderBoundaryToContinuous r hr α c) := by
  have hcoord : ∀ i, ContDiffOn ℝ 1 (f ∘ (c i).symm) (c i).target := by
    intro i
    exact (hf.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas (hc i)).of_le
      (show (1 : WithTop ℕ∞) ≤ ∞ by simp))).contDiffOn
  let d : (i : ι) → C(Icc (-r i) (r i), ℝ) := fun i =>
    ⟨fun t => deriv (f ∘ (c i).symm) t,
      ((hcoord i).continuousOn_deriv_of_isOpen (c i).open_target le_rfl).mono (hsub i) |>.domRestrict⟩
  let D := fun i => compactHolderOfMemHolder α (d i) (hD i)
  let u := chartHolderBoundaryOfLocalDerivatives r hr α c hsub f D (by
    intro i x hx
    have htarget := hsub i ⟨hx.1.le, hx.2.le⟩
    have hd := ((hcoord i).contDiffAt ((c i).open_target.mem_nhds htarget)).differentiableAt
      (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
    exact hd.hasDerivAt)
  exact ⟨u, rfl⟩

set_option maxHeartbeats 2400000 in
lemma costaBoundary_Holder_graph_range_iff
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
,
      ∀ f : C(CostaPhysicalHoleBoundary ε, ℝ),
        f ∈ Set.range (chartHolderBoundaryToContinuous r hr α c) ↔
          ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f ∧
          MemHolder α (costaBoundaryArclengthDerivative hHM ε hε hερ f) := by
  let hεatlas := hερ.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  change ∀ {ι : Type u} [Fintype ι] r hr α c hc hsub hcover hunit f, _
  intro ι _ r hr α c hc hsub hcover hunit f
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨chartHolderBoundary_contMDiff r hr α c hc hcover u,
      costaBoundaryArclength_memHolder_global hHM ε hε hερ
        r hr α c hc hsub hcover hunit u⟩
  · rintro ⟨hf, hglobal⟩
    apply chartHolderBoundary_mem_range_of_coordinate_Holder r hr α c hc hsub f hf
    intro i
    obtain ⟨K, hK⟩ := costaBoundary_inverse_chart_lipschitz_on_closed_core hHM ε hε hεatlas
      (c i) (hc i) (-r i) (r i) (hsub i)
    have hlocal := hglobal.holderWith.comp_holderOnWith hK.holderOnWith
    simp only [mul_one] at hlocal
    have hmem : MemHolder α (fun t : Icc (-r i) (r i) =>
        costaBoundaryArclengthDerivative hHM ε hε hερ f ((c i).symm t)) :=
      hlocal.holderWith.memHolder
    exact (costaBoundaryArclength_memHolder_iff_coordinate_Icc hHM ε hε hερ
      (c i) (hc i) (hunit i) (-r i) (r i) (hsub i) α f
      (fun t => (hf _).mdifferentiableAt one_ne_zero)).mp hmem

set_option maxHeartbeats 1600000 in
lemma costaBoundary_scaled_Holder_graph_range_iff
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
,
      ∀ f : C(CostaPhysicalHoleBoundary ε, ℝ),
        f ∈ Set.range (chartHolderScaledToContinuous r hr α c hcover ε hε) ↔
          ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f ∧
          MemHolder α (costaBoundaryArclengthDerivative hHM ε hε hερ f) := by
  let hεatlas := hερ.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  change ∀ {ι : Type u} [Fintype ι] r hr α c hc hsub hcover hunit f, _
  intro ι _ r hr α c hc hsub hcover hunit f
  rw [chartHolderScaledToContinuous_range r hr α c hcover ε hε]
  exact costaBoundary_Holder_graph_range_iff hHM ε hε hερ
    r hr α c hc hsub hcover hunit f

end SteklovLean.Costa
