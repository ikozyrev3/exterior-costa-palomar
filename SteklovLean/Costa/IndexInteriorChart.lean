module

public import SteklovLean.Costa.IndexSheetTransition

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter Manifold CostaChallenge
open ModelWithCorners IsManifold
open scoped Topology ContDiff Manifold
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M]

-- Adapted from Mathlib's mem_interior_range_of_mem_interior_range_of_mem_atlas
-- for a maximal atlas chart of the immersion.
theorem costaIndex_maximalChart_target (x : M)
    (e' : OpenPartialHomeomorph M (EuclideanHalfSpace 2))
    (he' : e' ∈ IsManifold.maximalAtlas SurfaceModel ∞ M) (hex' : x ∈ e'.source)
    (hi : SurfaceModel.IsInteriorPoint x) :
    (e'.extend SurfaceModel).target ∈ 𝓝 (e'.extend SurfaceModel x) := by
  apply mem_interior_iff_mem_nhds.mp
  let I := SurfaceModel
  let e := chartAt (EuclideanHalfSpace 2) x
  have hex : x ∈ e.source := mem_chart_source _ _
  have he : e ∈ IsManifold.maximalAtlas I ∞ M := chart_mem_maximalAtlas _
  have hx : e.extend I x ∈ interior (e.extend I).target := I.isInteriorPoint_iff.mp hi
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let φ := I.extendCoordChange e e'
  have hφ : ContDiffOn ℝ ∞ φ φ.source := contDiffOn_extendCoordChange
    he he'
  suffices h : Function.Surjective (fderivWithin ℝ φ φ.source (e.extend I x)) →
      e'.extend I x ∈ interior (range I) by
    refine e'.mem_interior_extend_target (by simp [hex']) <| h ?_
    exact (isInvertible_fderivWithin_extendCoordChange hn he
      he' <| by simp [hex, hex']).surjective
  intro hφx'
  have hφx : φ.source ∈ 𝓝 (e.extend I x) := by
    simp_rw [φ, extendCoordChange, PartialEquiv.trans_source, PartialEquiv.symm_source,
      Filter.inter_mem_iff, mem_interior_iff_mem_nhds.1 hx, true_and, e'.extend_source]
    exact e.extend_preimage_mem_nhds hex <| e'.open_source.mem_nhds hex'
  rw [fderivWithin_of_mem_nhds hφx] at hφx'
  rw [show e'.extend I x = φ (e.extend I x) by simp [φ, hex]]
  replace hφ := (hφ.differentiableOn hn).differentiableAt hφx
  exact hφ.mem_interior_convex_of_surjective_fderiv hφx I.convex_range I.isClosed_range
    I.nonempty_interior (φ.mapsTo.mono_right <| by simp [φ, inter_assoc]) hφx'

variable (D : CostaBackground) (u : ℝ → CostaSquareTorus → ℝ) (ε : ℝ)
local notation "F" => costaArticleBackgroundCoverMap D u ε
local notation "G" => (ε⁻¹ • F)

theorem costaIndex_article_trace_of_exterior (hε : 0 < ε)
    (Y : SurfaceImmersion M) (hy : IsExteriorFBMS Y)
    (z : ℂ) (hf : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ F y)
    (ht : costaArticleBackgroundTangentCross D u ε z ≠ 0)
    (hx : G z ∈ range Y.toFun) (hn : 1 < ‖G z‖)
    (hs : ∀ U ∈ 𝓝 z, G '' U ∈ 𝓝[range Y.toFun] (G z)) :
    costaIndexArticleMinimalAt D u ε z := by
  obtain ⟨p,hp⟩ := hx
  obtain ⟨ext,hm,_⟩ := hy
  have hi : SurfaceModel.IsInteriorPoint p := by
    rw [SurfaceModel.isInteriorPoint_iff_not_isBoundaryPoint, ← ext.unit_sphere_preimage,hp]
    exact hn.ne'
  obtain ⟨c,hc,hpc,hj⟩ := Y.exists_maximalChart_injective_coordinateDerivative p
  have hu := costaIndex_maximalChart_target p c hc hpc hi
  rw [fderivWithin_of_mem_nhds hu] at hj
  let x := c.extend SurfaceModel p
  let f := Y.maximalChartParametrization c
  have he : f x = G z := by
    change Y.toFun ((c.extend SurfaceModel).symm ((c.extend SurfaceModel) p)) = G z
    rw [(c.extend SurfaceModel).left_inv (by simpa using hpc), hp]
  have hd : ContDiffAt ℝ 2 f x := by
    have h := Y.isImmersion.contMDiff.comp_contMDiffOn (contMDiffOn_extend_symm hc)
    exact ((contMDiffOn_iff_contDiffOn.mp h).contDiffAt (by rwa [OpenPartialHomeomorph.extend_target'] at hu)).of_le (by simp)
  apply costaIndex_article_trace_of_sheet D u ε ε⁻¹ (inv_ne_zero hε.ne') z
    (hf.self_of_nhds.of_le (by simp)) ht (hf.mono fun _ h => h.const_smul ε⁻¹) _ f x hd hj he
    _ _ hu (hm c hc p hpc)
  · have hi : Function.Injective (fderiv ℝ F z) := by
      apply ((fderiv ℝ F z).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp
      have hne : ((fderiv ℝ F z).toLinearMap.normDet : ℝ) ≠ 0 := by
        rw [costaIndex_normDet_cross]
        exact norm_ne_zero_iff.mpr ht
      exact_mod_cast hne
    rw [((hf.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.const_smul ε⁻¹).fderiv]
    exact fun a b hab => hi (smul_right_injective _ (inv_ne_zero hε.ne') hab)
  · intro U hU
    have h : Tendsto f (𝓝 x) (𝓝[range Y.toFun] (G z)) := by
      rw [← he]
      exact tendsto_nhdsWithin_iff.mpr ⟨hd.continuousAt,Eventually.of_forall fun y =>
        ⟨(c.extend SurfaceModel).symm y,rfl⟩⟩
    exact h.eventually (hs U hU)


end SteklovLean.Costa
