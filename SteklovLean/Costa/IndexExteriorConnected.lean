module

public import SteklovLean.Costa.IndexExteriorBoundary
public import SteklovLean.Costa.IndexExteriorComponents

@[expose] public section

/-! Connectedness of the actual exterior from its boundary circle. -/
noncomputable section
namespace SteklovLean.Costa
open Set Filter Manifold
open scoped Topology ContDiff Manifold

/-- The physical boundary level maps into the regular exterior. -/
def costaExteriorBoundaryInclusion
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hερ : ε < costaExteriorAtlasRadius hHM) :
    CostaExteriorBoundaryLevel ε → costaRegularExteriorSet ε :=
  fun q => ⟨q.val.val, q.val.property,
    (costaPhysicalHoleDomain_regular_iff hHM ε
      (hερ.trans_le (costaExteriorAtlasRadius_le hHM)) q.val).mpr q.property.ge⟩

theorem continuous_costaExteriorBoundaryInclusion
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hερ : ε < costaExteriorAtlasRadius hHM) :
    Continuous (costaExteriorBoundaryInclusion hHM ε hερ) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- The boundary circle is connected and meets every component. -/
theorem costaRegularExterior_connectedSpace
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaExteriorAtlasRadius hHM)
    (hεfront : ε < costaPhysicalHoleFrontierRadius hHM)
    (e : AddCircle (2 * Real.pi) ≃ₜ CostaExteriorBoundaryLevel ε) :
    letI := costaExteriorChartedSpace hHM ε hε hερ
    letI := costaExteriorChartedSpace_isManifold hHM ε hε hερ
    ConnectedSpace (costaRegularExteriorSet ε) := by
  letI := costaExteriorChartedSpace hHM ε hε hερ
  letI := costaExteriorChartedSpace_isManifold hHM ε hε hερ
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let g := (costaExteriorBoundaryInclusion hHM ε hερ) ∘ e
  have hg : Continuous g :=
    (continuous_costaExteriorBoundaryInclusion hHM ε hερ).comp e.continuous
  have hb (p : costaRegularExteriorSet ε)
      (hp : CostaChallenge.SurfaceModel.IsBoundaryPoint p) : p ∈ range g := by
    have hn := (costaRegularExterior_boundary_iff hHM ε hε hερ hεfront p).mp hp
    have hnorm : ‖costaEuclideanTorusMap
        (⟨p.val, p.property.1⟩ : costaRegularTorusOpen)‖ = ε := by
      change ‖ε⁻¹ • costaEuclideanTorusMap
        (⟨p.val, p.property.1⟩ : costaRegularTorusOpen)‖ = 1 at hn
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)] at hn
      have hh := congrArg (fun x : ℝ => ε * x) hn
      simpa [← mul_assoc, mul_inv_cancel₀ hε.ne'] using hh
    let q : CostaExteriorBoundaryLevel ε := ⟨⟨p.val, p.property.1⟩, hnorm⟩
    exact ⟨e.symm q, by apply Subtype.ext; simp [g, costaExteriorBoundaryInclusion, q]⟩
  have hpre : IsPreconnected (range g) := isPreconnected_range hg
  have hall (p : costaRegularExteriorSet ε) : range g ⊆ connectedComponent p := by
    obtain ⟨q, hqp, hqb⟩ := costaRegularExterior_component_meets_boundary
      hHM ε hε hερ hεfront p
    have hq : q ∈ connectedComponent p := ConnectedComponents.coe_eq_coe'.mp hqp
    have hqr := hb q hqb
    -- A point of the range in the component identifies the same component.
    obtain ⟨z, hz⟩ := hqr
    have hzmem : g z ∈ connectedComponent p := hz ▸ hq
    exact (connectedComponent_eq hzmem) ▸ hpre.subset_connectedComponent (show g z ∈ range g from ⟨z, rfl⟩)
  let q := g (Classical.choice (inferInstance : Nonempty (AddCircle (2 * Real.pi))))
  have hq : q ∈ range g := ⟨_, rfl⟩
  have hu (p : costaRegularExteriorSet ε) : q ∈ connectedComponent p := hall p hq
  letI : Nonempty (costaRegularExteriorSet ε) := ⟨q⟩
  refine { toPreconnectedSpace := ?_, toNonempty := inferInstance }
  apply preconnectedSpace_iff_connectedComponent.mpr
  intro p
  apply Set.eq_univ_of_forall
  intro x
  rw [connectedComponent_eq (hu p), ← connectedComponent_eq (hu x)]
  exact mem_connectedComponent


end SteklovLean.Costa
