module

public import SteklovLean.Costa.PhysicalHoleHolderTarget
public import SteklovLean.Costa.SaddleRadialRegularity

@[expose] public section

/-! Exact physical-sphere/topological-frontier identification for all
sufficiently small Costa holes. Smooth boundary charts remain separate. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set
open scoped Topology

instance costaParameterTorus_connectedSpace : ConnectedSpace CostaParameterTorus := by
  have hs : Function.Surjective costaTorusProjection := fun q =>
    ⟨Quotient.out q, Quotient.out_eq q⟩
  exact hs.connectedSpace isCoveringMap_costaTorusProjection.continuous

lemma costaPhysicalHoleDomain_sphere_mem_frontier_of_noncritical_lift
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hε : ε < costaArticleScaleRadius hHM) (q : costaRegularTorusOpen)
    (hq : ‖costaEuclideanTorusMap q‖ = ε) (z : ℂ)
    (hz : z ∈ costaRegularParameters) (hproj : costaTorusProjection z = q.val)
    (hD : fderiv ℝ (fun z => ‖costaEuclideanCover z‖) z ≠ 0) :
    q.val ∈ frontier (costaPhysicalHoleDomain ε) := by
  have hmem : q.val ∈ costaPhysicalHoleDomain ε :=
    (costaPhysicalHoleDomain_regular_iff hHM ε hε q).mpr hq.ge
  apply (mem_frontier_iff_notMem_interior hmem).mpr
  intro hi
  have hU : ∀ᶠ w in 𝓝 z, costaTorusProjection w ∈ costaPhysicalHoleDomain ε := by
    apply isCoveringMap_costaTorusProjection.continuous.continuousAt.preimage_mem_nhds
    rw [hproj]
    exact mem_interior_iff_mem_nhds.mp hi
  have hreg : ∀ᶠ w in 𝓝 z, w ∈ costaRegularParameters :=
    isOpen_costaRegularParameters.mem_nhds hz
  have hn : ‖costaEuclideanCover z‖ = ε := by
    have he := (costaTorusPositionNorm_coe hz).symm.trans
      (congrArg costaTorusPositionNorm hproj)
    exact he.trans hq
  have hmin : IsLocalMin (fun z => ‖costaEuclideanCover z‖) z := by
    change ∀ᶠ w in 𝓝 z, ‖costaEuclideanCover z‖ ≤ ‖costaEuclideanCover w‖
    filter_upwards [hU, hreg] with w hw hwr
    rw [hn]
    have hwrT := (mem_costaRegularTorusDomain w).mpr hwr
    have he := (costaPhysicalHoleDomain_regular_iff hHM ε hε
      ⟨costaTorusProjection w, hwrT⟩).mp hw
    change ε ≤ ‖costaEuclideanTorusMap ⟨(w : CostaParameterTorus), hwrT⟩‖ at he
    rwa [costaEuclideanTorusMap_lift hwr] at he
  exact hD hmin.fderiv_eq_zero

lemma costa_exists_physical_hole_frontier_radius
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ costaArticleScaleRadius hHM ∧
      ∀ ε : ℝ, 0 < ε → ε < ρ →
        frontier (costaPhysicalHoleDomain ε) =
          {q | q ∈ costaRegularTorusDomain ∧ costaTorusPositionNorm q = ε} := by
  obtain ⟨r, hr, _, hb⟩ := costa_exists_physical_radial_regular_radius hHM
  let ρ := min (costaArticleScaleRadius hHM) r
  have hρ : 0 < ρ := lt_min (costaArticleScaleRadius_pos hHM) hr
  refine ⟨ρ, hρ, min_le_left _ _, fun ε hεpos hερ => ?_⟩
  have hεold : ε < costaArticleScaleRadius hHM := hερ.trans_le (min_le_left _ _)
  apply Subset.antisymm (costaPhysicalHoleDomain_frontier_subset_sphere hHM ε hεold)
  rintro q ⟨hreg, hq⟩
  let qreg : costaRegularTorusOpen := ⟨q, hreg⟩
  have hqnorm : ‖costaEuclideanTorusMap qreg‖ = ε := hq
  have hεr : ε ≤ 4 * r := by
    have : ρ ≤ r := min_le_right _ _
    linarith
  obtain ⟨z, hproj, _, hz, _, hD⟩ := hb qreg (hqnorm ▸ hεpos) (hqnorm ▸ hεr)
  exact costaPhysicalHoleDomain_sphere_mem_frontier_of_noncritical_lift hHM ε hεold
    qreg hqnorm z hz hproj hD

/-- The boundary is compact and avoids all three end classes; no boundary
manifold structure is asserted by this topological result. -/
lemma costaPhysicalHoleDomain_frontier_isCompact (ε : ℝ) :
    IsCompact (frontier (costaPhysicalHoleDomain ε)) := isClosed_frontier.isCompact

lemma costaPhysicalHoleDomain_frontier_subset_regular
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hε : ε < costaArticleScaleRadius hHM) :
    frontier (costaPhysicalHoleDomain ε) ⊆ costaRegularTorusDomain :=
  fun _ hq => (costaPhysicalHoleDomain_frontier_subset_sphere hHM ε hε hq).1

def costaPhysicalHoleFrontierRadius (hHM : HoffmanMeeks1985CostaEmbeddedness) : ℝ :=
  (costa_exists_physical_hole_frontier_radius hHM).choose

lemma costaPhysicalHoleFrontierRadius_pos (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    0 < costaPhysicalHoleFrontierRadius hHM :=
  (costa_exists_physical_hole_frontier_radius hHM).choose_spec.1

lemma costaPhysicalHoleFrontierRadius_le (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    costaPhysicalHoleFrontierRadius hHM ≤ costaArticleScaleRadius hHM :=
  (costa_exists_physical_hole_frontier_radius hHM).choose_spec.2.1

lemma costaPhysicalHoleDomain_frontier_eq_sphere
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaPhysicalHoleFrontierRadius hHM) :
    frontier (costaPhysicalHoleDomain ε) =
      {q | q ∈ costaRegularTorusDomain ∧ costaTorusPositionNorm q = ε} :=
  (costa_exists_physical_hole_frontier_radius hHM).choose_spec.2.2 ε hε hερ

lemma costaPhysicalHoleDomain_frontier_nonempty
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaArticleScaleRadius hHM) :
    (frontier (costaPhysicalHoleDomain ε)).Nonempty := by
  apply nonempty_frontier_iff.mpr
  refine ⟨⟨0, costaPhysicalHoleDomain_contains_ends hHM ε hερ 0 ?_⟩, ?_⟩
  · intro h
    exact h.1 rfl
  · intro he
    apply costaPhysicalHoleDomain_saddle_not_mem ε hε
    rw [he]
    exact mem_univ _


end SteklovLean.Costa
