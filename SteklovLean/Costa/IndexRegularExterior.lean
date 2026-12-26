module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import SteklovLean.Costa.IndexCanonicalExterior
public import SteklovLean.Costa.IndexHalfSpaceCharts

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter Manifold
open scoped Topology ContDiff Manifold

/-- The regular exterior in the torus and the exterior in the regular carrier
are the same subspace. -/
def costaRegularExteriorHomeomorph (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : ε < costaArticleScaleRadius hHM) :
    costaRegularExteriorSet ε ≃ₜ CostaArticleExteriorDomain ε where
  toFun q := ⟨⟨q.val, q.property.1⟩,
    (costaPhysicalHoleDomain_regular_iff hHM ε hε ⟨q.val, q.property.1⟩).mp q.property.2⟩
  invFun q := ⟨q.val.val, q.val.property,
    (costaPhysicalHoleDomain_regular_iff hHM ε hε q.val).mpr q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma costaRegularExterior_closedEmbedding (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : ε < costaArticleScaleRadius hHM) :
    Topology.IsClosedEmbedding
      (fun q : costaRegularExteriorSet ε => (costaRegularExteriorHomeomorph hHM ε hε q).val) :=
  (costaArticleExterior_closedEmbedding ε).comp
    (costaRegularExteriorHomeomorph hHM ε hε).isClosedEmbedding

/-- The scaled position on the regular exterior. -/
def costaRegularExteriorPosition (ε : ℝ) (q : costaRegularExteriorSet ε) : CostaAmbient :=
  ε⁻¹ • costaEuclideanTorusMap ⟨q.val, q.property.1⟩


/-- The position in each adapted chart has a smooth ambient extension. -/
lemma costaExteriorPosition_chart_expression
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaExteriorAtlasRadius hHM) (q : costaRegularExteriorSet ε) :
    let d := costaExteriorAtlasChart hHM ε hε hερ q
    let a := costaHalfChart (costaRegularExteriorSet ε) d q
      (costaExteriorAtlasChart_spec hHM ε hε hερ q).2.1
    ∀ y ∈ (a.extend CostaChallenge.SurfaceModel).target,
      costaRegularExteriorPosition ε ((a.extend CostaChallenge.SurfaceModel).symm y) =
        ε⁻¹ • costaTorusPosition (d.symm (costaPairPlane.symm y)) := by
  dsimp only
  intro y hy
  let d := costaExteriorAtlasChart hHM ε hε hερ q
  let a := costaHalfChart (costaRegularExteriorSet ε) d q
    (costaExteriorAtlasChart_spec hHM ε hε hερ q).2.1
  change costaRegularExteriorPosition ε ((a.extend CostaChallenge.SurfaceModel).symm y) = _
  have hy' : y ∈ (CostaChallenge.SurfaceModel.symm ⁻¹' a.target) ∩
      range CostaChallenge.SurfaceModel := by
    simpa only [OpenPartialHomeomorph.extend_target] using hy
  have ht : costaHalfPair (CostaChallenge.SurfaceModel.symm y) ∈ d.target := hy'.1
  have hp : costaHalfPair (CostaChallenge.SurfaceModel.symm y) = costaPairPlane.symm y := by
    obtain ⟨z, rfl⟩ := hy'.2
    rw [CostaChallenge.SurfaceModel.left_inv]
    rfl
  have hi : (((a.extend CostaChallenge.SurfaceModel).symm y) : CostaParameterTorus) =
      d.symm (costaPairPlane.symm y) := by
    change (costaHalfChartInv _ d q (costaExteriorAtlasChart_spec hHM ε hε hερ q).2.1 (CostaChallenge.SurfaceModel.symm y)).val = _
    rw [costaHalfChartInv_val _ d q _ _ ht, hp]
  unfold costaRegularExteriorPosition
  change ε⁻¹ • costaTorusPosition _ = _
  rw [hi]

lemma contMDiffOn_costaTorusPosition :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, CostaAmbient) ∞ costaTorusPosition costaRegularTorusDomain := by
  intro q hq
  exact (costaAmbientCoordinates.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp q
    (contMDiffAt_costaTorusParametrization hq)).contMDiffWithinAt

/-- The scaled physical position is smooth for the constructed atlas. -/
theorem contMDiff_costaRegularExteriorPosition
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaExteriorAtlasRadius hHM) :
    letI := costaExteriorChartedSpace hHM ε hε hερ
    letI := costaExteriorChartedSpace_isManifold hHM ε hε hερ
    ContMDiff CostaChallenge.SurfaceModel 𝓘(ℝ, CostaAmbient) ∞
      (costaRegularExteriorPosition ε) := by
  letI := costaExteriorChartedSpace hHM ε hε hερ
  letI := costaExteriorChartedSpace_isManifold hHM ε hε hερ
  apply contMDiff_of_locally_contMDiffOn
  intro q
  let d := costaExteriorAtlasChart hHM ε hε hερ q
  have hs := (costaExteriorAtlasChart_spec hHM ε hε hερ q)
  let a := costaHalfChart (costaRegularExteriorSet ε) d q hs.2.1
  have ha : a ∈ IsManifold.maximalAtlas CostaChallenge.SurfaceModel ∞
      (costaRegularExteriorSet ε) :=
    IsManifold.subset_maximalAtlas (show a ∈ atlas (EuclideanHalfSpace 2)
      (costaRegularExteriorSet ε) from ⟨q, rfl⟩)
  let b := OpenPartialHomeomorph.refl CostaAmbient
  have hb : b ∈ IsManifold.maximalAtlas 𝓘(ℝ, CostaAmbient) ∞ CostaAmbient :=
    IsManifold.subset_maximalAtlas (by simp [b])
  refine ⟨a.source, a.open_source, hs.1, ?_⟩
  apply (contMDiffOn_iff_of_mem_maximalAtlas' ha hb (Subset.rfl) (by simp [b])).2
  have htr : ContMDiffOn 𝓘(ℝ, CostaAmbient) 𝓘(ℝ, CostaAmbient) ∞
      (fun x : CostaAmbient => ε⁻¹ • x) univ :=
    (contDiff_id.const_smul ε⁻¹).contMDiff.contMDiffOn
  let F : CostaChallenge.Plane → CostaAmbient := fun y =>
    ε⁻¹ • costaTorusPosition (d.symm (costaPairPlane.symm y))
  have hF : ContDiffOn ℝ ∞ F ((a.extend CostaChallenge.SurfaceModel).target) := by
    have h1 : ContMDiffOn 𝓘(ℝ, CostaChallenge.Plane) 𝓘(ℝ, ℂ) ∞
        (fun y => d.symm (costaPairPlane.symm y)) (a.extend CostaChallenge.SurfaceModel).target :=
      hs.2.2.2.comp costaPairPlane.symm.contDiff.contMDiff.contMDiffOn (by
        intro y hy
        have hy' : y ∈ (CostaChallenge.SurfaceModel.symm ⁻¹' a.target) ∩ range CostaChallenge.SurfaceModel := by
          simpa only [OpenPartialHomeomorph.extend_target] using hy
        have ht : CostaChallenge.SurfaceModel.symm y ∈ a.target := hy'.1
        have hp : costaHalfPair (CostaChallenge.SurfaceModel.symm y) =
            costaPairPlane.symm y := by
          obtain ⟨z, rfl⟩ := hy'.2
          rw [CostaChallenge.SurfaceModel.left_inv]
          rfl
        change costaHalfPair (CostaChallenge.SurfaceModel.symm y) ∈ d.target at ht
        rwa [hp] at ht)
    have h2 : ContMDiffOn 𝓘(ℝ, CostaChallenge.Plane) 𝓘(ℝ, CostaAmbient) ∞
        (fun y => costaTorusPosition (d.symm (costaPairPlane.symm y)))
        (a.extend CostaChallenge.SurfaceModel).target :=
      contMDiffOn_costaTorusPosition.comp h1 (by
        intro y hy
        have hy' : y ∈ (CostaChallenge.SurfaceModel.symm ⁻¹' a.target) ∩ range CostaChallenge.SurfaceModel := by
          simpa only [OpenPartialHomeomorph.extend_target] using hy
        have ht' : CostaChallenge.SurfaceModel.symm y ∈ a.target := hy'.1
        have hp' : costaHalfPair (CostaChallenge.SurfaceModel.symm y) = costaPairPlane.symm y := by
          obtain ⟨z, rfl⟩ := hy'.2
          rw [CostaChallenge.SurfaceModel.left_inv]
          rfl
        have hi : ((a.extend CostaChallenge.SurfaceModel).symm y).val =
            d.symm (costaPairPlane.symm y) := by
          change (costaHalfChartInv _ d q hs.2.1 (CostaChallenge.SurfaceModel.symm y)).val = _
          rw [costaHalfChartInv_val _ d q hs.2.1 _ ht', hp']
        have hmem := ((a.extend CostaChallenge.SurfaceModel).symm y).property.1
        rwa [hi] at hmem)
    exact contMDiffOn_iff_contDiffOn.mp (htr.comp h2 (mapsTo_univ _ _))
  rw [← OpenPartialHomeomorph.extend_target_eq_image_source]
  apply hF.congr
  intro y hy
  change costaRegularExteriorPosition ε ((a.extend CostaChallenge.SurfaceModel).symm y) = F y
  exact costaExteriorPosition_chart_expression hHM ε hε hερ q y hy


end SteklovLean.Costa
