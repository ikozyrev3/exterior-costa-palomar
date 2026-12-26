module

public import SteklovLean.Costa.ComplexArclengthPrimitive

@[expose] public section

/-! Finite covers by genuine arclength charts with compact coordinate cores. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set Manifold Bundle
open scoped Topology ContDiff Manifold Bundle

section Topological
variable {M : Type*} [TopologicalSpace M]

def boundaryChartOpenCore (c : OpenPartialHomeomorph M ℝ) (r : ℝ) : Set M :=
  c.source ∩ c ⁻¹' Ioo (-r) r

def boundaryChartClosedCore (c : OpenPartialHomeomorph M ℝ) (r : ℝ) : Set M :=
  c.source ∩ c ⁻¹' Icc (-r) r

lemma boundaryChartOpenCore_isOpen (c : OpenPartialHomeomorph M ℝ) (r : ℝ) :
    IsOpen (boundaryChartOpenCore c r) :=
  c.isOpen_inter_preimage isOpen_Ioo

lemma boundaryChartClosedCore_eq_image (c : OpenPartialHomeomorph M ℝ) (r : ℝ)
    (hsub : Icc (-r) r ⊆ c.target) :
    boundaryChartClosedCore c r = c.symm '' Icc (-r) r := by
  ext q
  constructor
  · intro hq
    exact ⟨c q, hq.2, c.left_inv hq.1⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨c.symm.map_source (hsub ht), ?_⟩
    change c (c.symm t) ∈ Icc (-r) r
    rwa [c.right_inv (hsub ht)]

lemma boundaryChartClosedCore_isCompact (c : OpenPartialHomeomorph M ℝ) (r : ℝ)
    (hsub : Icc (-r) r ⊆ c.target) :
    IsCompact (boundaryChartClosedCore c r) := by
  rw [boundaryChartClosedCore_eq_image c r hsub]
  exact isCompact_Icc.image_of_continuousOn (c.symm.continuousOn.mono hsub)

lemma boundaryChartOpenCore_closure_subset [T2Space M]
    (c : OpenPartialHomeomorph M ℝ) (r : ℝ) (hsub : Icc (-r) r ⊆ c.target) :
    closure (boundaryChartOpenCore c r) ⊆ boundaryChartClosedCore c r := by
  apply closure_minimal _ (boundaryChartClosedCore_isCompact c r hsub).isClosed
  exact fun q hq => ⟨hq.1, le_of_lt hq.2.1, le_of_lt hq.2.2⟩


lemma boundaryChart_exists_buffered_radius (c : OpenPartialHomeomorph M ℝ)
    (hzero : (0 : ℝ) ∈ c.target) :
    ∃ r > 0, Icc (-2 * r) (2 * r) ⊆ c.target := by
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds hzero)
  refine ⟨R / 4, by positivity, fun x hx => hsub ?_⟩
  rw [mem_ball, Real.dist_eq, sub_zero]
  apply abs_lt.mpr
  constructor <;> linarith [hx.1, hx.2]


end Topological

lemma costaBoundary_exists_finite_buffered_arclength_cover
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
    let := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
    ∃ (s : Finset (CostaPhysicalHoleBoundary ε))
      (c : CostaPhysicalHoleBoundary ε → OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ)
      (r : CostaPhysicalHoleBoundary ε → ℝ),
      (∀ q, 0 < r q ∧ q ∈ (c q).source ∧ c q q = 0 ∧
        c q ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) ∧
        (∀ u ∈ (c q).target, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (c q).symm u 1‖ = 1) ∧
        Icc (-2 * r q) (2 * r q) ⊆ (c q).target) ∧
      (∀ p, ∃ q ∈ s, p ∈ boundaryChartOpenCore (c q) (r q)) ∧
      (∀ q, IsCompact (boundaryChartClosedCore (c q) (r q)) ∧
        closure (boundaryChartOpenCore (c q) (r q)) ⊆ boundaryChartClosedCore (c q) (r q)) ∧
      s.Nonempty ∧ ∃ δ > 0, ∀ q ∈ s, δ ≤ r q := by
  classical
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
  have hcharts := costaBoundary_exists_arclength_chart hHM ε hε hερ
  choose c hqc hzero hc hunit using hcharts
  have hradius : ∀ q, ∃ r > 0, Icc (-2 * r) (2 * r) ⊆ (c q).target := by
    intro q
    apply boundaryChart_exists_buffered_radius
    rw [← hzero q]
    exact (c q).map_source (hqc q)
  choose r hr hbuffer using hradius
  have hcover : (univ : Set (CostaPhysicalHoleBoundary ε)) ⊆
      ⋃ q, boundaryChartOpenCore (c q) (r q) := by
    intro p _
    refine mem_iUnion.mpr ⟨p, hqc p, ?_⟩
    change -r p < c p p ∧ c p p < r p
    rw [hzero p]
    exact ⟨by linarith [hr p], hr p⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun q => boundaryChartOpenCore (c q) (r q))
    (fun q => boundaryChartOpenCore_isOpen (c q) (r q)) hcover
  have hsn : s.Nonempty := by
    obtain ⟨p⟩ := costaPhysicalHoleBoundary_nonempty hHM ε hε hερ
    obtain ⟨q, hq⟩ := mem_iUnion.mp (hs (mem_univ p))
    obtain ⟨hqs, _⟩ := mem_iUnion.mp hq
    exact ⟨q, hqs⟩
  refine ⟨s, c, r, fun q => ⟨hr q, hqc q, hzero q, hc q, hunit q, hbuffer q⟩,
    ?_, ?_, hsn, s.inf' hsn r, ?_, ?_⟩
  · intro p
    obtain ⟨q, hq⟩ := mem_iUnion.mp (hs (mem_univ p))
    obtain ⟨hqs, hp⟩ := mem_iUnion.mp hq
    exact ⟨q, hqs, hp⟩
  · intro q
    have hsub : Icc (-r q) (r q) ⊆ (c q).target := by
      intro x hx
      exact hbuffer q ⟨by linarith [hx.1, hr q], by linarith [hx.2, hr q]⟩
    exact ⟨boundaryChartClosedCore_isCompact (c q) (r q) hsub,
      boundaryChartOpenCore_closure_subset (c q) (r q) hsub⟩

  · exact (Finset.lt_inf'_iff hsn).mpr (fun q _ => hr q)
  · intro q hq
    exact Finset.inf'_le r hq

end SteklovLean.Costa
