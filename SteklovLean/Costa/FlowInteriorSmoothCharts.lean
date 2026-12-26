module

public import SteklovLean.Costa.ChallengeClosedRegularity
public import SteklovLean.Costa.FlowMeridianTrace
public import SteklovLean.Costa.IndexExteriorBoundaryGeometry
public import SteklovLean.Costa.IndexInteriorChart

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Set Manifold
open scoped Topology ContDiff NNReal Manifold
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- Smooth torus charts lift locally to smooth complex coordinates without
changing the actual deformed meridian. -/
theorem costaChallenge_deform_lift_smooth (D : CostaBackground) (H : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H ε hε α)
    (q : Plane → CostaParameterTorus) (x : Plane)
    (hq : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℂ) ∞ q x)
    (hi : q x ∈ interior (costaPhysicalHoleDomain ε)) :
    ∃ g : Plane → ℂ, ContDiffAt ℝ ∞ g x ∧ g x ∈ costaPhysicalHoleInteriorLift ε ∧
      costaTorusProjection (g x) = q x ∧
      (fun y => D.deform (costaChallengeWeightedValue H ε hε α u) (q y)) =ᶠ[𝓝 x]
        costaMeridianLift D H ε hε α u ∘ g := by
  obtain ⟨U,hU,hqU,L,_,hL,hπ,_⟩ := costaTorus_exists_isometric_lift_neighborhood (q x)
  have hl (p) (hp : p ∈ U) (ht : p ∈ interior (costaPhysicalHoleDomain ε)) :
      L p ∈ costaPhysicalHoleInteriorLift ε := by
    change costaTorusProjection (L p) ∈ interior (costaPhysicalHoleDomain ε)
    rwa [hπ p hp]
  refine ⟨L ∘ q, contMDiffAt_iff_contDiffAt.mp ((hL.contMDiffAt (hU.mem_nhds hqU)).comp x hq),
    hl _ hqU hi,hπ _ hqU,?_⟩
  filter_upwards [hq.continuousAt.preimage_mem_nhds (hU.mem_nhds hqU),
    hq.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hi)] with y hy ht
  have hz := hl (q y) hy ht
  simp only [Function.comp_apply,costaMeridianLift,costaArticleSectionKernel,
    CostaBackground.deform,costaChallenge_projection,hπ _ hy]
  suffices costaChallengeWeightedValue H ε hε α u (q y) = costaTimeReading H ε hε α u (L (q y)) by
    rw [this]
  unfold costaTimeReading
  rw [show openLiftReading _ _ _ (L (q y)) = _ from openLiftReading_mem _ _ _ ⟨_,hz⟩]
  unfold costaChallengeWeightedValue
  split
  case isFalse hn => exact (hn (interior_subset (show q y ∈ interior _ from ht))).elim
  apply congrArg (costaPhysicalHoleWeightedSourceValue H ε hε α u)
  exact Subtype.ext (hπ _ hy).symm

/-- Smoothness of the actual meridian lift transfers to every maximal surface
chart at interior points of the real physical-hole domain. -/
theorem costaWeighted_interior_smooth_charts (D : CostaBackground)
    (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε (hε : 0 < ε), ε < δ → ∀ (hr : ε < costaExteriorAtlasRadius H)
      α (u : CostaPhysicalHoleWeightedSource H ε hε α),
      letI := costaExteriorChartedSpace H ε hε hr
      letI := costaExteriorChartedSpace_isManifold H ε hε hr
      let X := costaChallengeWeightedSurface H ε hε α u D ∘
        costaRegularExteriorHomeomorph H ε (hr.trans_le (costaExteriorAtlasRadius_le H))
      (∀ z : costaPhysicalHoleInteriorLift ε, z.val ∈ costaRegularParameters →
        ContDiffAt ℝ ∞ (costaMeridianLift D H ε hε α u) z.val) →
      ∀ c ∈ IsManifold.maximalAtlas SurfaceModel ∞ (costaRegularExteriorSet ε),
        ∀ p ∈ c.source, SurfaceModel.IsInteriorPoint p →
          ContDiffAt ℝ ∞ (X ∘ (c.extend SurfaceModel).symm) (c.extend SurfaceModel p) := by
  refine ⟨costaPhysicalHoleFrontierRadius H,costaPhysicalHoleFrontierRadius_pos H,?_⟩
  intro ε hε hs hr α u
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro X hz c hc p hp hi
  have hphys : p.val ∈ interior (costaPhysicalHoleDomain ε) := by
    by_contra hn
    have hh : p.val ∈ frontier (costaPhysicalHoleDomain ε) := ⟨subset_closure p.property.2,hn⟩
    rw [costaPhysicalHoleDomain_frontier_eq_sphere H ε hε hs] at hh
    apply ((SurfaceModel.isInteriorPoint_iff_not_isBoundaryPoint p).mp hi)
    rw [costaRegularExterior_boundary_iff H ε hε hr hs p]
    change ‖ε⁻¹ • costaEuclideanTorusMap ⟨p.val,p.property.1⟩‖ = 1
    rw [norm_smul, Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hε)]
    change ε⁻¹ * costaTorusPositionNorm p.val = 1
    rw [hh.2,inv_mul_cancel₀ hε.ne']
  let x := c.extend SurfaceModel p
  let q := (fun t : costaRegularExteriorSet ε => t.val) ∘ (c.extend SurfaceModel).symm
  have ht := costaIndex_maximalChart_target p c hc hp hi
  have hu : ContMDiffAt 𝓘(ℝ, Plane) SurfaceModel ∞ (c.extend SurfaceModel).symm x :=
    (contMDiffOn_extend_symm hc).contMDiffAt (by rw [← OpenPartialHomeomorph.extend_target']; exact ht)
  have hq : q x = p.val := congrArg Subtype.val ((c.extend SurfaceModel).left_inv (by simpa))
  obtain ⟨g,hg,hgi,hπ,he⟩ := costaChallenge_deform_lift_smooth D H ε hε α u q x
    ((costaChallenge_exterior_inclusion_smooth H ε hr hε _).comp x hu) (by rwa [hq])
  have hreg : g x ∈ costaRegularParameters := (mem_costaRegularTorusDomain (g x)).mp
    (by change costaTorusProjection (g x) ∈ costaRegularTorusDomain; rw [hπ,hq]; exact p.property.1)
  have hf := hz ⟨g x,hgi⟩ hreg
  have he' : X ∘ (c.extend SurfaceModel).symm =ᶠ[𝓝 x]
      ε⁻¹ • (costaMeridianLift D H ε hε α u ∘ g) := by
    filter_upwards [he] with y hy
    exact congrArg (fun v : Space => ε⁻¹ • v) hy
  have hcomp : ContDiffAt ℝ ∞ (ε⁻¹ • (costaMeridianLift D H ε hε α u ∘ g)) x :=
    (hf.comp x hg).const_smul ε⁻¹
  exact hcomp.congr_of_eventuallyEq he'


end SteklovLean.Costa
