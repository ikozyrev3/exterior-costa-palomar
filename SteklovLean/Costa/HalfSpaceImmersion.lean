module

public import SteklovLean.Costa.HalfSpaceSmoothExtension
public import SteklovLean.Costa.IndexExteriorImmersion

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Filter Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2000000

/-- Transport the reflection extension to the Euclidean half-plane model,
keeping the first coordinate as the normal coordinate. -/
theorem costaSurfaceModel_local_extension {f : Plane → Space} {x : Plane}
    (hf : ∀ᶠ y in 𝓝[range SurfaceModel] x, ContDiffWithinAt ℝ ∞ f (range SurfaceModel) y) :
    ∃ g : Plane → Space, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝[range SurfaceModel] x] f := by
  let e : Plane ≃L[ℝ] (ℝ × ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  have he : MapsTo e (range SurfaceModel) HalfSpaceReflection.upper := by
    rw [show range SurfaceModel = _ from range_modelWithCornersEuclideanHalfSpace 2]
    exact fun _ hy => ⟨hy,trivial⟩
  have hi : MapsTo e.symm HalfSpaceReflection.upper (range SurfaceModel) := by
    rw [show range SurfaceModel = _ from range_modelWithCornersEuclideanHalfSpace 2]
    exact fun _ hy => hy.1
  have ht := (e.symm.continuous.continuousWithinAt (x := e x)).tendsto_nhdsWithin hi
  rw [e.symm_apply_apply] at ht
  have h : ∀ᶠ y in 𝓝[HalfSpaceReflection.upper] (e x),
      ContDiffWithinAt ℝ ∞ (f ∘ e.symm) HalfSpaceReflection.upper y := by
    filter_upwards [ht.eventually hf] with y hy
    exact hy.comp y e.symm.contDiff.contDiffWithinAt hi
  obtain ⟨g,hg,hgf⟩ := HalfSpaceReflection.local_extension h
  refine ⟨g ∘ e,hg.comp e.contDiff,?_⟩
  filter_upwards [(e.continuous.continuousWithinAt.tendsto_nhdsWithin he).eventually hgf] with y hy
  simpa using hy

/-- A smooth surface with injective differential has complementary charts
even at boundary points. The extension agrees only on the physical side. -/
theorem costaSurfaceModel_isImmersion
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M] (X : M → Space)
    (hs : ContMDiff SurfaceModel 𝓘(ℝ, Space) ∞ X)
    (hi : ∀ p, Function.Injective (mvfderiv SurfaceModel X p)) :
    IsImmersion SurfaceModel 𝓘(ℝ, Space) ∞ X := by
  apply IsImmersionOfComplement.isImmersion (F := ℝ)
  intro p
  let a := chartAt (EuclideanHalfSpace 2) p
  let c := extChartAt SurfaceModel p
  let y := c p
  let f := X ∘ c.symm
  have hf : ContDiffOn ℝ ∞ f c.target :=
    (hs.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)).contDiffOn
  obtain ⟨g,hg,he⟩ := costaSurfaceModel_local_extension (x := y) (f := f) (by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := SurfaceModel) p] with z hz
    exact (hf z hz).mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin_of_mem hz))
  have hy : y ∈ range SurfaceModel := ⟨a p,rfl⟩
  have hd : Function.Injective (fderiv ℝ g y) := by
    have h := hi p
    unfold mvfderiv mfderiv at h
    rw [ite_eq_left ((hs p).mdifferentiableAt (by simp))] at h
    have hder := he.fderivWithin_eq (𝕜 := ℝ) (he.eq_of_nhdsWithin hy)
    rw [fderivWithin_eq_fderiv (SurfaceModel.uniqueDiffOn _ hy)
      (hg.differentiable (by simp) y)] at hder
    rw [hder]
    exact h
  have ht : Tendsto c (𝓝 p) (𝓝[range SurfaceModel] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuousAt_extChartAt p,Eventually.of_forall fun z => ⟨a z,rfl⟩⟩
  have hlocal : ∀ᶠ z in 𝓝 p, X z = g (c z) := by
    filter_upwards [ht.eventually he,extChartAt_source_mem_nhds (I := SurfaceModel) p] with z hz hz'
    rw [hz]
    exact congrArg X (c.left_inv hz').symm
  obtain ⟨U,hU,ho,hp⟩ := mem_nhds_iff.mp hlocal
  let b := a.restrOpen U ho
  have hb : b ∈ IsManifold.maximalAtlas SurfaceModel ∞ M := by
    have hba : b = a.restr U := by
      change a.restrOpen U ho = a.restrOpen (interior U) isOpen_interior
      simp only [ho.interior_eq]
    rw [hba]
    exact restr_mem_maximalAtlas (contDiffGroupoid ∞ SurfaceModel) (IsManifold.chart_mem_maximalAtlas p) ho
  apply costa_half_chart_isImmersion X hs.continuous p b hb
    (by rw [OpenPartialHomeomorph.restrOpen_source]; exact ⟨mem_chart_source _ _,hp⟩)
    univ isOpen_univ (mem_univ _) g hg.contDiffOn hd
  intro z hz
  rw [OpenPartialHomeomorph.restrOpen_source] at hz
  exact hU hz.2

end SteklovLean.Costa
