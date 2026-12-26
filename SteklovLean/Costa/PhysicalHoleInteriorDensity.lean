module

public import SteklovLean.Costa.FlatOutwardConormal
public import SteklovLean.Costa.WeightedOpenLiftSource

@[expose] public section

/-! Actual inward curves enter the interior of the physical saddle-hole domain. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Set
open scoped Topology ContDiff Manifold Bundle NNReal

lemma costaBoundaryFlatInwardNormal_enters_interior
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) (q : CostaPhysicalHoleBoundary ε)
    (z : ℂ) (hz : costaTorusProjection z = q.val) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo 0 δ,
      costaTorusProjection (z + t • (-costaBoundaryFlatOutwardNormal ε q)) ∈
        interior (costaPhysicalHoleDomain ε) := by
  let F := costaInvariantTorusSaddleScale ∘ costaTorusProjection
  let N := costaBoundaryFlatOutwardNormal ε q
  have hlevel : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ costaInvariantTorusSaddleScale
      (costaTorusProjection z) := by
    rw [hz]
    exact costaPhysicalBoundary_level_contMDiffAt ε hε q
  have hF : DifferentiableAt ℝ F z :=
    ((hlevel.comp z (contMDiff_costaTorusProjection z)).contDiffAt).differentiableAt (by simp)
  have hFD : HasFDerivAt F (costaBoundaryFlatLevelCovector ε q) z := by
    rw [costaBoundaryFlatLevelCovector_eq_lift_derivative ε hε q z hz]
    exact hF.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => z + t • (-N)) (-N) 0 := by
    simpa only [one_smul, id_eq] using!
      ((hasDerivAt_id (0 : ℝ)).smul_const (-N)).const_add z
  have hcurve := (hFD.comp_hasDerivAt_of_eq 0 hline (by simp)).neg
  have hneg : -(costaBoundaryFlatLevelCovector ε q) (-N) < 0 := by
    simpa only [map_neg, neg_neg] using
      costaBoundaryFlatOutwardNormal_level_negative hHM ε hε hερ q
  obtain ⟨δ, hδ, hlt⟩ := hasDerivAt_neg_eventually_lt_right hcurve hneg
  refine ⟨δ, hδ, ?_⟩
  intro t ht
  have hless := hlt t ht
  change -F (z + t • (-N)) < -F (z + (0 : ℝ) • (-N)) at hless
  have hzero : F (z + (0 : ℝ) • (-N)) = ε := by
    simp only [zero_smul, add_zero, F, Function.comp_apply, hz]
    exact costaPhysicalBoundary_scale_eq ε q
  rw [hzero] at hless
  have hstrict : ε < costaInvariantTorusSaddleScale
      (costaTorusProjection (z + t • (-N))) := by change ε < F _; linarith
  have hsub : {q | ε < costaInvariantTorusSaddleScale q} ⊆ costaPhysicalHoleDomain ε :=
    fun p hx => show ε ≤ costaInvariantTorusSaddleScale p from le_of_lt hx
  exact (isOpen_lt continuous_const costaInvariantTorusSaddleScale_continuous).subset_interior_iff.mpr
    hsub hstrict

lemma costaPhysicalHoleDomain_closure_interior
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) :
    closure (interior (costaPhysicalHoleDomain ε)) = costaPhysicalHoleDomain ε := by
  apply Set.Subset.antisymm (costaPhysicalHoleDomain_isClosed ε).closure_interior_subset
  intro p hp
  by_cases hi : p ∈ interior (costaPhysicalHoleDomain ε)
  · exact subset_closure hi
  have hb : p ∈ frontier (costaPhysicalHoleDomain ε) :=
    (mem_frontier_iff_notMem_interior hp).mpr hi
  let q : CostaPhysicalHoleBoundary ε := ⟨p, hb⟩
  let z : ℂ := Quotient.out p
  have hz : costaTorusProjection z = q.val := Quotient.out_eq p
  obtain ⟨δ, hδ, henter⟩ :=
    costaBoundaryFlatInwardNormal_enters_interior hHM ε hε hερ q z hz
  let c : ℝ → CostaParameterTorus := fun t =>
    costaTorusProjection (z + t • (-costaBoundaryFlatOutwardNormal ε q))
  have hc : Continuous c := isCoveringMap_costaTorusProjection.continuous.comp
    (continuous_const.add (continuous_id.smul continuous_const))
  have hlim : Tendsto c (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    have hc0 : c 0 = p := by simpa only [c, zero_smul, add_zero] using hz
    simpa only [hc0] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  apply mem_closure_of_tendsto hlim
  have hupper : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < δ :=
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hupper] with t ht htδ
  exact henter t ⟨ht, htδ⟩

lemma costaPhysicalHoleInteriorReading_denseRange
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) :
    DenseRange (costaPhysicalHoleInteriorReading ε) := by
  intro q
  rw [closure_subtype]
  have heq : Subtype.val '' Set.range (costaPhysicalHoleInteriorReading ε) =
      interior (costaPhysicalHoleDomain ε) := by
    ext p
    constructor
    · rintro ⟨r, ⟨z, rfl⟩, rfl⟩
      exact z.property
    · intro hp
      let z : ℂ := Quotient.out p
      have hz : costaTorusProjection z = p := Quotient.out_eq p
      have hmem : z ∈ costaPhysicalHoleInteriorLift ε := by
        change costaTorusProjection z ∈ interior (costaPhysicalHoleDomain ε)
        rw [hz]
        exact hp
      exact ⟨costaPhysicalHoleInteriorReading ε ⟨z, hmem⟩,
        ⟨⟨z, hmem⟩, rfl⟩, hz⟩
  rw [heq, costaPhysicalHoleDomain_closure_interior hHM ε hε hερ]
  exact q.property

lemma costaPhysicalHoleWeightedSource_value_injective
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0) :
    Function.Injective (fun u : CostaPhysicalHoleWeightedSource hHM ε hε α =>
      localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1) :=
  weightedOpenC2Graph_value_injective α _ _ _ _
    (costaPhysicalHoleInteriorReading_denseRange hHM ε hε hερ)

end SteklovLean.Costa
