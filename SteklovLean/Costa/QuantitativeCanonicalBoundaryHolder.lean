module

public import SteklovLean.Costa.BoundaryMetricHolderTransport
public import SteklovLean.Costa.CanonicalArclengthCore

@[expose] public section

/-! Fixed-geometry quantitative canonical boundary Holder estimates. -/
noncomputable section
universe u
namespace SteklovLean.Costa
open Filter Set Manifold Bundle
open scoped Topology NNReal ContDiff Manifold Bundle

lemma chartHolderBoundary_local_jet_norm_le
    {M ι : Type*} [TopologicalSpace M] [CompactSpace M] [Fintype ι]
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) (α : ℝ≥0)
    (c : ι → OpenPartialHomeomorph M ℝ)
    (u : chartHolderBoundaryGraph r hr α c) (i : ι) : ‖u.val.2 i‖ ≤ ‖u‖ := by
  apply (norm_le_pi_norm u.val.2 i).trans
  change ‖u.val.2‖ ≤ ‖u.val‖
  rw [Prod.norm_def]
  exact le_max_right _ _

set_option maxHeartbeats 1600000 in
lemma costaBoundaryArclength_Holder_on_closed_core_norm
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
      (u : chartHolderBoundaryGraph r hr α c) (i : ι),
      let f := chartHolderBoundaryToContinuous r hr α c u
      let H := fun t : Icc (-r i) (r i) =>
        costaBoundaryArclengthDerivative hHM ε hε hερ f ((c i).symm t)
      HolderWith ‖u‖₊ α H := by
  let hεatlas := hερ.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  change ∀ {ι : Type u} [Fintype ι] r hr α c hc hsub hcover hunit u i, _
  intro ι _ r hr α c hc hsub hcover hunit u i
  let f := chartHolderBoundaryToContinuous r hr α c u
  let H := fun t : Icc (-r i) (r i) =>
    costaBoundaryArclengthDerivative hHM ε hε hερ f ((c i).symm t)
  let D := intervalHolderC1Derivative (-r i) (r i) (by linarith [hr i]) α (u.val.2 i)
  have hcore := costaBoundaryArclength_Holder_on_closed_core hHM ε hε hερ
    r hr α c hc hsub hcover hunit u i
  have hseminorm : (nnHolderNorm α H : ℝ) ≤ ‖u‖ := by
    rw [hcore.2, ← compactHolderSpace_quotient_norm α D]
    have hD : ‖D.val.2‖ ≤ ‖D‖ := by
      change ‖D.val.2‖ ≤ ‖D.val‖
      rw [Prod.norm_def]
      exact le_max_right _ _
    exact hD.trans ((intervalHolderC1_derivative_norm_le _ _ _ _ _).trans
      (chartHolderBoundary_local_jet_norm_le r hr α c u i))
  exact hcore.1.holderWith.mono (by exact_mod_cast hseminorm)

set_option maxHeartbeats 1600000 in
lemma costaBoundaryArclength_pointwise_norm_le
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
      ∀ p : CostaPhysicalHoleBoundary ε,
        |costaBoundaryArclengthDerivative hHM ε hε hερ
          (chartHolderBoundaryToContinuous r hr α c u) p| ≤ ‖u‖ := by
  let hεatlas := hερ.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  change ∀ {ι : Type u} [Fintype ι] r hr α c hc hsub hcover hunit u p, _
  intro ι _ r hr α c hc hsub hcover hunit u p
  obtain ⟨i, hp⟩ := hcover p
  let t : Icc (-r i) (r i) := ⟨c i p, hp.2.1.le, hp.2.2.le⟩
  let D := intervalHolderC1Derivative (-r i) (r i) (by linarith [hr i]) α (u.val.2 i)
  have he := chartHolderBoundary_differential_norm_closed_coordinate r hr α c hc hsub hcover hunit u i t
  have ht : (c i).symm t = p := (c i).left_inv hp.1
  rw [ht] at he
  rw [abs_costaBoundaryArclengthDerivative hHM ε hε hερ, he, ← Real.norm_eq_abs]
  have hD : ‖compactHolderToContinuous α D‖ ≤ ‖D‖ := by
    change ‖D.val.1‖ ≤ ‖D.val‖
    rw [Prod.norm_def]
    exact le_max_left _ _
  exact (ContinuousMap.norm_coe_le_norm (compactHolderToContinuous α D) t).trans
    (hD.trans ((intervalHolderC1_derivative_norm_le _ _ _ _ _).trans
      (chartHolderBoundary_local_jet_norm_le r hr α c u i)))

set_option maxHeartbeats 2400000 in
lemma costaBoundaryArclength_global_seminorm_bound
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
      , ∃ A : ℝ, 0 ≤ A ∧ ∀ u : chartHolderBoundaryGraph r hr α c,
        (nnHolderNorm α (costaBoundaryArclengthDerivative hHM ε hε hερ
          (chartHolderBoundaryToContinuous r hr α c u)) : ℝ) ≤ A * ‖u‖ := by
  classical
  let hεatlas := hερ.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  change ∀ {ι : Type u} [Fintype ι] r hr α c hc hsub hcover hunit, _
  intro ι _ r hr α c hc hsub hcover hunit
  have hgeom : ∀ q : CostaPhysicalHoleBoundary ε,
      ∃ U : Set (CostaPhysicalHoleBoundary ε), IsOpen U ∧ q ∈ U ∧
        ∃ K : ℝ≥0, ∀ u : chartHolderBoundaryGraph r hr α c,
          HolderOnWith (K ^ (α : ℝ) * ‖u‖₊) α
            (costaBoundaryArclengthDerivative hHM ε hε hερ
              (chartHolderBoundaryToContinuous r hr α c u)) U := by
    intro q
    obtain ⟨i, hqi⟩ := hcover q
    have hsource : q ∈ (c i).source := hqi.1
    have hinterval : c i q ∈ Ioo (-r i) (r i) := hqi.2
    obtain ⟨U, hU, hqU, _, K, hK⟩ :=
      costaBoundary_chart_Holder_transport_uniform (F := ℝ) hHM ε hε hεatlas q (c i)
        (hc i) hsource (Icc (-r i) (r i)) (Icc_mem_nhds hinterval.1 hinterval.2)
    refine ⟨U, hU, hqU, K, ?_⟩
    intro u
    have hcore := costaBoundaryArclength_Holder_on_closed_core_norm hHM ε hε hερ
      r hr α c hc hsub hcover hunit u i
    have hcoordinate : HolderOnWith ‖u‖₊ α
        (costaBoundaryArclengthDerivative hHM ε hε hερ
          (chartHolderBoundaryToContinuous r hr α c u) ∘ (c i).symm)
        (Icc (-r i) (r i)) := HolderWith.restrict_iff.mp hcore
    simpa only [mul_comm] using hK _ α ‖u‖₊ hcoordinate
  choose U hU hqU K hK using hgeom
  have hcoverU : univ ⊆ ⋃ q, U q := by
    intro q _
    exact mem_iUnion.mpr ⟨q, hqU q⟩
  obtain ⟨A, hA, hbound⟩ := compact_holder_gluing_scaled_bound (F := ℝ) U hU hcoverU α
    (fun q => K q ^ (α : ℝ))
  refine ⟨A, hA, ?_⟩
  intro u
  let f := chartHolderBoundaryToContinuous r hr α c u
  have hf := chartHolderBoundary_contMDiff r hr α c hc hcover u
  let D := costaBoundaryArclengthDerivativeCMap hHM ε hε hερ f hf
  have hD : ‖D‖ ≤ ‖u‖ := by
    apply (ContinuousMap.norm_le D (norm_nonneg u)).mpr
    intro p
    exact (Real.norm_eq_abs _).trans_le
      (costaBoundaryArclength_pointwise_norm_le hHM ε hε hερ
        r hr α c hc hsub hcover hunit u p)
  exact hbound D ‖u‖₊ hD (fun q => hK q u)

end SteklovLean.Costa
