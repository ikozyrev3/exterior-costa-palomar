module

public import SteklovLean.Costa.ChallengeClosedDifferential
public import SteklovLean.Costa.FlowChallengeTrace
public import SteklovLean.Costa.IndexExteriorBoundaryGeometry
public import SteklovLean.Costa.IndexInteriorChart

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter Manifold CostaChallenge
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M]

theorem costaInterior_chart_injective (X : M → Space) (p : M)
    (hx : ContMDiffAt SurfaceModel 𝓘(ℝ, Space) 2 X p)
    (hin : Function.Injective (mfderiv SurfaceModel 𝓘(ℝ, Space) X p))
    (c : OpenPartialHomeomorph M (EuclideanHalfSpace 2))
    (hc : c ∈ IsManifold.maximalAtlas SurfaceModel ∞ M) (hp : p ∈ c.source)
    (hi : SurfaceModel.IsInteriorPoint p) :
    Function.Injective (fderiv ℝ (X ∘ (c.extend SurfaceModel).symm) (c.extend SurfaceModel p)) := by
  have ht := costaIndex_maximalChart_target p c hc hp hi
  have hs : p ∈ (c.extend SurfaceModel).source := by simpa
  have hu : ContMDiffAt 𝓘(ℝ, Plane) SurfaceModel ∞ (c.extend SurfaceModel).symm (c.extend SurfaceModel p) := (contMDiffOn_extend_symm hc).contMDiffAt (by rw [← OpenPartialHomeomorph.extend_target']; exact ht)
  have h1 := IsManifold.maximalAtlas_subset_of_le (m := 1) (n := ∞) (by norm_num) hc
  have he := mfderiv_extend_comp_mfderivWithin_extend_symm' h1 hs
  rw [mfderivWithin_of_mem_nhds (mem_of_superset ht (c.extend_target_subset_range))] at he
  have hleft := (c.extend SurfaceModel).left_inv hs
  have hX := hx.mdifferentiableAt (by norm_num)
  suffices hmf : Function.Injective (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Space) (X ∘ (c.extend SurfaceModel).symm) (c.extend SurfaceModel p)) by
    rw [mfderiv_eq_fderiv] at hmf
    exact hmf
  rw [mfderiv_comp _ (by rwa [hleft]) (hu.mdifferentiableAt (by simp))]
  intro a b hab
  have h' : Function.Injective (mfderiv SurfaceModel 𝓘(ℝ, Space) X
      ((c.extend SurfaceModel).symm (c.extend SurfaceModel p))) := by rwa [hleft]
  have h := congrArg (mfderiv SurfaceModel 𝓘(ℝ, Plane) (c.extend SurfaceModel) p) (h' hab)
  exact (DFunLike.congr_fun he a).symm.trans (h.trans (DFunLike.congr_fun he b))

theorem costaWeighted_interior_trace (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε (hε : 0 < ε), ε < δ → ∀ (hr : ε < costaExteriorAtlasRadius H)
      α (u : CostaPhysicalHoleWeightedSource H ε hε α),
      letI := costaExteriorChartedSpace H ε hε hr
      letI := costaExteriorChartedSpace_isManifold H ε hε hr
      let X := costaChallengeWeightedSurface H ε hε α u D ∘
        costaRegularExteriorHomeomorph H ε (hr.trans_le (costaExteriorAtlasRadius_le H))
      (∀ z : costaPhysicalHoleInteriorLift ε, z.val ∈ costaRegularParameters →
        let f := costaMeridianLift D H ε hε α u
        let A := fderiv ℝ f z.val
        ContDiffAt ℝ 2 f z.val ∧ Function.Injective A ∧
          ((LinearMap.range A.toLinearMap)ᗮ).orthogonalProjectionOnto
            (parametricCurvatureJet 1 Complex.I (A,fderiv ℝ (fderiv ℝ f) z.val)) = 0) →
      ∀ c ∈ IsManifold.maximalAtlas SurfaceModel ∞ (costaRegularExteriorSet ε),
        ∀ p ∈ c.source, SurfaceModel.IsInteriorPoint p →
        parametricMeanCurvatureTraceNumerator (X ∘ (c.extend SurfaceModel).symm)
          (c.extend SurfaceModel).target (c.extend SurfaceModel p) = 0 := by
  obtain ⟨a,ha',hA⟩ := costaChallengeWeightedSurface_two D ha H
  obtain ⟨b,hb,hB⟩ := costaChallengeWeightedSurface_mfderiv_injective D ha H
  refine ⟨min a (min b (costaPhysicalHoleFrontierRadius H)),
    lt_min ha' (lt_min hb (costaPhysicalHoleFrontierRadius_pos H)),?_⟩
  intro ε hε hs hr α u
  let := costaExteriorChartedSpace H ε hε hr
  let := costaExteriorChartedSpace_isManifold H ε hε hr
  intro X hz c hc p hp hi
  obtain ⟨haε,hbε,hfε⟩ := (lt_min_iff.mp hs).imp_right lt_min_iff.mp
  have hphys : p.val ∈ interior (costaPhysicalHoleDomain ε) := by
    by_contra hn
    have hh : p.val ∈ frontier (costaPhysicalHoleDomain ε) := ⟨subset_closure p.property.2,hn⟩
    rw [costaPhysicalHoleDomain_frontier_eq_sphere H ε hε hfε] at hh
    apply ((SurfaceModel.isInteriorPoint_iff_not_isBoundaryPoint p).mp hi)
    rw [costaRegularExterior_boundary_iff H ε hε hr hfε p]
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
  obtain ⟨g,hg,hgi,hπ,he⟩ := costaChallenge_deform_lift D H ε hε α u q x
    (((costaChallenge_exterior_inclusion_smooth H ε hr hε _).comp x hu).of_le (by norm_num))
    (by rwa [hq])
  obtain ⟨hf,_,hz'⟩ := hz ⟨g x,hgi⟩ ((mem_costaRegularTorusDomain (g x)).mp
    (by change costaTorusProjection (g x) ∈ costaRegularTorusDomain; rw [hπ,hq]; exact p.property.1))
  have hin := costaInterior_chart_injective X p (hA ε hε haε hr α u p)
    (hB ε hε hbε hr α u p) c hc hp hi
  have he' : X ∘ (c.extend SurfaceModel).symm =ᶠ[𝓝 x]
      ε⁻¹ • (costaMeridianLift D H ε hε α u ∘ g) := by
    filter_upwards [he] with y hy
    exact congrArg (fun v : Space => ε⁻¹ • v) hy
  exact costaChallenge_trace_of_lift _ g x ε⁻¹ _ _ ht he' hf hg
    (costaChallenge_lift_surjective _ g x ε⁻¹ _ he' hf hg hin) hz'


end SteklovLean.Costa
