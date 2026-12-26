module

public import SteklovLean.Costa.BoundaryInverseChartLipschitz
public import SteklovLean.Costa.GlobalCanonicalBoundaryHolder

@[expose] public section

/-! Reverse global-to-coordinate seminorm control for actual boundary graphs. -/
noncomputable section
universe u
namespace SteklovLean.Costa
open Filter Set Manifold Bundle
open scoped Topology NNReal ContDiff Manifold Bundle

set_option maxHeartbeats 1600000 in
lemma costaBoundaryArclength_closed_core_seminorm_reverse_bound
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
      (i : ι), ∃ K : ℝ≥0, ∀ u : chartHolderBoundaryGraph r hr α c,
        nnHolderNorm α (compactHolderToContinuous α
          (intervalHolderC1Derivative (-r i) (r i) (by linarith [hr i]) α (u.val.2 i))) ≤
        nnHolderNorm α (costaBoundaryArclengthDerivative hHM ε hε hερ
          (chartHolderBoundaryToContinuous r hr α c u)) * K ^ (α : ℝ) := by
  let hεatlas := hερ.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  change ∀ {ι : Type u} [Fintype ι] r hr α c hc hsub hcover hunit i, _
  intro ι _ r hr α c hc hsub hcover hunit i
  obtain ⟨K, hK⟩ := costaBoundary_inverse_chart_lipschitz_on_closed_core hHM ε hε hεatlas
    (c i) (hc i) (-r i) (r i) (hsub i)
  refine ⟨K, ?_⟩
  intro u
  let f := chartHolderBoundaryToContinuous r hr α c u
  let g := costaBoundaryArclengthDerivative hHM ε hε hερ f
  have hg : MemHolder α g := costaBoundaryArclength_memHolder_global hHM ε hε hερ
    r hr α c hc hsub hcover hunit u
  have hcomp := hg.holderWith.comp_holderOnWith hK.holderOnWith
  simp only [mul_one] at hcomp
  have hn := hcomp.holderWith.nnholderNorm_le
  have hcore := costaBoundaryArclength_Holder_on_closed_core hHM ε hε hερ
    r hr α c hc hsub hcover hunit u i
  change nnHolderNorm α (fun t : Icc (-r i) (r i) => g ((c i).symm t)) ≤ _ at hn
  rw [hcore.2] at hn
  exact hn

set_option maxHeartbeats 1600000 in
lemma costaBoundaryArclength_all_core_seminorm_reverse_bound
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
      , ∃ B : ℝ≥0, ∀ (u : chartHolderBoundaryGraph r hr α c) (i : ι),
        nnHolderNorm α (compactHolderToContinuous α
          (intervalHolderC1Derivative (-r i) (r i) (by linarith [hr i]) α (u.val.2 i))) ≤
        nnHolderNorm α (costaBoundaryArclengthDerivative hHM ε hε hερ
          (chartHolderBoundaryToContinuous r hr α c u)) * B := by
  classical
  let hεatlas := hερ.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  change ∀ {ι : Type u} [Fintype ι] r hr α c hc hsub hcover hunit, _
  intro ι _ r hr α c hc hsub hcover hunit
  have hlocal := fun i => costaBoundaryArclength_closed_core_seminorm_reverse_bound
    hHM ε hε hερ r hr α c hc hsub hcover hunit i
  choose K hK using hlocal
  refine ⟨Finset.univ.sup (fun i => K i ^ (α : ℝ)), ?_⟩
  intro u i
  exact (hK i u).trans (mul_le_mul_of_nonneg_left
    (Finset.le_sup (f := fun i => K i ^ (α : ℝ)) (Finset.mem_univ i)) (show 0 ≤ nnHolderNorm α
      (costaBoundaryArclengthDerivative hHM ε hε hερ
        (chartHolderBoundaryToContinuous r hr α c u)) from zero_le))

end SteklovLean.Costa
