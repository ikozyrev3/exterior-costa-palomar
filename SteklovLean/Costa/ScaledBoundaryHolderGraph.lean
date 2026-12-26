module

public import SteklovLean.Costa.BoundaryHolderC1Regularity
public import SteklovLean.Costa.ScaledIntervalHolderNorm

@[expose] public section

/-! Complete epsilon-scaled global boundary carriers on actual finite covers. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace SteklovLean.Costa
open Filter Set Manifold Bundle
open scoped Topology NNReal ContDiff Manifold Bundle

section Cover
variable {M ι : Type*} [TopologicalSpace M] [CompactSpace M] [Fintype ι]
variable (r : ι → ℝ) (hr : ∀ i, 0 < r i) (α : ℝ≥0)
  (c : ι → OpenPartialHomeomorph M ℝ)

abbrev ChartHolderScaledAmbient := (i : ι) → IntervalHolderScaledAmbient (-r i) (r i)

def chartHolderScaledReading (ε : ℝ) :
    chartHolderBoundaryGraph r hr α c →L[ℝ] ChartHolderScaledAmbient r :=
  ContinuousLinearMap.pi (fun i =>
    (intervalHolderScaledReading (-r i) (r i) (by linarith [hr i]) α ε).comp
      ((ContinuousLinearMap.proj i).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (chartHolderBoundaryGraph r hr α c).subtypeL)))

omit [CompactSpace M] [Fintype ι] in
lemma chartHolderScaledReading_apply (ε : ℝ) (u : chartHolderBoundaryGraph r hr α c) (i : ι) :
    chartHolderScaledReading r hr α c ε u i =
      intervalHolderScaledReading (-r i) (r i) (by linarith [hr i]) α ε (u.val.2 i) := rfl


lemma chartHolder_norm_le_scaledReading
    (hcover : ∀ p, ∃ i, p ∈ boundaryChartOpenCore (c i) (r i))
    (ε : ℝ) (hε : 0 < ε) (u : chartHolderBoundaryGraph r hr α c) :
    ‖u‖ ≤ max 1 (max ε⁻¹ ((ε ^ (1 + (α : ℝ)))⁻¹)) *
      ‖chartHolderScaledReading r hr α c ε u‖ := by
  rw [chartHolderBoundary_norm_eq_local_family r hr α c hcover u]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg
    ((by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)) (norm_nonneg _))).mpr
  intro i
  exact (intervalHolder_norm_le_scaledReading (-r i) (r i) (by linarith [hr i]) α ε hε _).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (chartHolderScaledReading r hr α c ε u) i)
      ((by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)))

set_option maxHeartbeats 800000 in
lemma chartHolderScaledReading_injective
    (hcover : ∀ p, ∃ i, p ∈ boundaryChartOpenCore (c i) (r i)) (ε : ℝ) (hε : 0 < ε) :
    Function.Injective (chartHolderScaledReading r hr α c ε) := by
  intro u v huv
  have hb := chartHolder_norm_le_scaledReading r hr α c hcover ε hε (u - v)
  have hz : chartHolderScaledReading r hr α c ε (u - v) = 0 :=
    ((chartHolderScaledReading r hr α c ε).map_sub u v).trans (by rw [huv, sub_self])
  rw [hz, norm_zero, mul_zero] at hb
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg (u - v))))

set_option maxHeartbeats 800000 in
lemma chartHolderScaledReading_isClosed_range
    (hcover : ∀ p, ∃ i, p ∈ boundaryChartOpenCore (c i) (r i)) (ε : ℝ) (hε : 0 < ε) :
    IsClosed (Set.range (chartHolderScaledReading r hr α c ε)) := by
  let K : ℝ≥0 := ⟨max 1 (max ε⁻¹ ((ε ^ (1 + (α : ℝ)))⁻¹)),
    (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)⟩
  have hb : ∀ u, ‖u‖ ≤ (K : ℝ) * ‖chartHolderScaledReading r hr α c ε u‖ :=
    chartHolder_norm_le_scaledReading r hr α c hcover ε hε
  have hanti : AntilipschitzWith K (chartHolderScaledReading r hr α c ε) :=
    AntilipschitzWith.of_le_mul_dist (fun u v => by
      rw [dist_eq_norm u v, dist_eq_norm]
      exact (hb (u - v)).trans_eq (congrArg (fun t : ℝ => (K : ℝ) * t)
        (congrArg norm ((chartHolderScaledReading r hr α c ε).map_sub u v))))
  exact hanti.isClosed_range (chartHolderScaledReading r hr α c ε).uniformContinuous

def chartHolderScaledRange (ε : ℝ) : Submodule ℝ (ChartHolderScaledAmbient r) :=
  (chartHolderScaledReading r hr α c ε).toLinearMap.range

instance chartHolderScaledRange_normedAddCommGroup (ε : ℝ) :
    NormedAddCommGroup (chartHolderScaledRange r hr α c ε) :=
  letI : NormedAddCommGroup (ChartHolderScaledAmbient r) := inferInstance
  Submodule.normedAddCommGroup (chartHolderScaledRange r hr α c ε)

instance chartHolderScaledRange_normedSpace (ε : ℝ) :
    NormedSpace ℝ (chartHolderScaledRange r hr α c ε) := by
  letI : NormedAddCommGroup (ChartHolderScaledAmbient r) := inferInstance
  letI : NormedSpace ℝ (ChartHolderScaledAmbient r) := inferInstance
  exact Submodule.normedSpace (chartHolderScaledRange r hr α c ε)

lemma chartHolderScaledRange_complete
    (hcover : ∀ p, ∃ i, p ∈ boundaryChartOpenCore (c i) (r i)) (ε : ℝ) (hε : 0 < ε) :
    CompleteSpace (chartHolderScaledRange r hr α c ε) :=
  (chartHolderScaledReading_isClosed_range r hr α c hcover ε hε).completeSpace_coe

def chartHolderScaledEquiv
    (hcover : ∀ p, ∃ i, p ∈ boundaryChartOpenCore (c i) (r i)) (ε : ℝ) (hε : 0 < ε) :
    chartHolderBoundaryGraph r hr α c ≃L[ℝ] chartHolderScaledRange r hr α c ε :=
  (chartHolderScaledReading r hr α c ε).equivRange
    (chartHolderScaledReading_injective r hr α c hcover ε hε)
    (chartHolderScaledReading_isClosed_range r hr α c hcover ε hε)

def chartHolderScaledToContinuous
    (hcover : ∀ p, ∃ i, p ∈ boundaryChartOpenCore (c i) (r i)) (ε : ℝ) (hε : 0 < ε) :
    chartHolderScaledRange r hr α c ε →L[ℝ] C(M, ℝ) :=
  (chartHolderBoundaryToContinuous r hr α c).comp
    (chartHolderScaledEquiv r hr α c hcover ε hε).symm.toContinuousLinearMap

lemma chartHolderScaledToContinuous_injective
    (hcover : ∀ p, ∃ i, p ∈ boundaryChartOpenCore (c i) (r i)) (ε : ℝ) (hε : 0 < ε) :
    Function.Injective (chartHolderScaledToContinuous r hr α c hcover ε hε) :=
  (chartHolderBoundaryToContinuous_injective r hr α c).comp
    (chartHolderScaledEquiv r hr α c hcover ε hε).symm.injective

lemma chartHolderScaled_contMDiff [ChartedSpace ℝ M]
    (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ M)
    (hcover : ∀ p, ∃ i, p ∈ boundaryChartOpenCore (c i) (r i)) (ε : ℝ) (hε : 0 < ε)
    (u : chartHolderScaledRange r hr α c ε) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (chartHolderScaledToContinuous r hr α c hcover ε hε u) :=
  chartHolderBoundary_contMDiff r hr α c hc hcover
    ((chartHolderScaledEquiv r hr α c hcover ε hε).symm u)

end Cover
set_option maxHeartbeats 800000 in
lemma costaBoundary_exists_complete_scaled_Holder_graph
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
    let := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
    ∃ (s : Finset (CostaPhysicalHoleBoundary ε))
      (c : CostaPhysicalHoleBoundary ε → OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ)
      (r : CostaPhysicalHoleBoundary ε → ℝ) (hr : ∀ q, 0 < r q)
      (hcover : ∀ p, ∃ q : s, p ∈ boundaryChartOpenCore (c q) (r q)),
      (∀ q, q ∈ (c q).source ∧ c q q = 0 ∧
        c q ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) ∧
        (∀ u ∈ (c q).target, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (c q).symm u 1‖ = 1) ∧
        Icc (-r q) (r q) ⊆ (c q).target) ∧
      (∀ α : ℝ≥0,
        CompleteSpace (chartHolderScaledRange (fun q : s => r q) (fun q => hr q) α (fun q => c q) ε) ∧
        Function.Injective (chartHolderScaledToContinuous
          (fun q : s => r q) (fun q => hr q) α (fun q => c q) hcover ε hε) ∧
        ∀ u : chartHolderScaledRange (fun q : s => r q) (fun q => hr q) α (fun q => c q) ε,
          ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (chartHolderScaledToContinuous
            (fun q : s => r q) (fun q => hr q) α (fun q => c q) hcover ε hε u)) := by
  classical
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
  obtain ⟨s, c, r, hr, hp, hcover, _⟩ :=
    costaBoundary_exists_complete_Holder_compatibility_graph hHM ε hε hερ
  refine ⟨s, c, r, hr, hcover, hp, fun α => ?_⟩
  have hca : ∀ i : s, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    fun i => (hp i).2.2.1
  exact ⟨chartHolderScaledRange_complete _ _ _ _ hcover ε hε,
    chartHolderScaledToContinuous_injective _ _ _ _ hcover ε hε,
    chartHolderScaled_contMDiff _ _ _ _ hca hcover ε hε⟩

end SteklovLean.Costa
