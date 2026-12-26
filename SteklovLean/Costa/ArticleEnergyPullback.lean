module

public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.Costa.ArticlePairingSymmetry
public import SteklovLean.Costa.ArticleRobinShiftedCompletion

@[expose] public section

/-! The actual shifted-energy pullback when the boundary measure is preserved. -/
noncomputable section
set_option maxHeartbeats 1600000
namespace SteklovLean.Costa
open MeasureTheory
open scoped NNReal

noncomputable def costaArticlePhysicalHoleEnergyPullbackSource
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (e : costaArticleSymmetryGroup)
    (he : MeasurePreserving (costaPhysicalBoundaryAction ε e)
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha)
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha))
    (hemb : MeasurableEmbedding (costaPhysicalBoundaryAction ε e)) :
    costaArticlePhysicalHoleEnergySource hHM ε hε ha hn α →L[ℝ]
      costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α := by
  let A := costaArticlePhysicalHoleEnergySourceLinearEquiv hHM ε hε ha hn α
  let E := costaArticlePhysicalHoleEnergySourceToCompletion hHM ε hε ha hn α
  let P := costaPhysicalHoleWeightedSourcePullback hHM ε hε α e
  let L := E.toLinearMap.comp (P.toLinearMap.comp A.toLinearMap)
  refine L.mkContinuous 1 ?_
  intro u
  rw [one_mul]
  have hinner : inner ℝ (L u) (L u) = inner ℝ u u := by
    let w := (costaArticlePhysicalHoleEnergySourceLinearEquiv hHM ε hε ha hn α).symm
      (P u.toSource)
    have hw : L u = costaArticlePhysicalHoleEnergyCompletionEmbedding hHM ε hε ha hn α w := rfl
    rw [hw, costaArticlePhysicalHoleEnergyCompletionEmbedding_inner]
    change costaArticlePhysicalHoleShiftedPairing hHM ε hε ha α
      (P u.toSource) (P u.toSource) =
      costaArticlePhysicalHoleShiftedPairing hHM ε hε ha α u.toSource u.toSource
    exact costaArticlePhysicalHoleShiftedPairing_pullback_of_boundary
      hHM ε hε ha α e he hemb u.toSource u.toSource
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hinner
  nlinarith [norm_nonneg (L u), norm_nonneg u]

noncomputable def costaArticlePhysicalHoleEnergyPullback
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (e : costaArticleSymmetryGroup)
    (he : MeasurePreserving (costaPhysicalBoundaryAction ε e)
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha)
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha))
    (hemb : MeasurableEmbedding (costaPhysicalBoundaryAction ε e)) :
    costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α →L[ℝ]
      costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α :=
  (costaArticlePhysicalHoleEnergyPullbackSource hHM ε hε ha hn α e he hemb).fromCompletion

theorem costaArticlePhysicalHoleEnergyPullback_apply
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (e : costaArticleSymmetryGroup)
    (he : MeasurePreserving (costaPhysicalBoundaryAction ε e)
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha)
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha))
    (hemb : MeasurableEmbedding (costaPhysicalBoundaryAction ε e))
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaArticlePhysicalHoleEnergyPullback hHM ε hε ha hn α e he hemb
      (costaArticlePhysicalHoleEnergySourceToCompletion hHM ε hε ha hn α u) =
      costaArticlePhysicalHoleEnergySourceToCompletion hHM ε hε ha hn α
        (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u) := by
  let A := costaArticlePhysicalHoleEnergySourceLinearEquiv hHM ε hε ha hn α
  change (costaArticlePhysicalHoleEnergyPullbackSource hHM ε hε ha hn α e he hemb).fromCompletion
    ((A.symm u : costaArticlePhysicalHoleEnergySource hHM ε hε ha hn α) :
      UniformSpace.Completion _) = _
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

/-- The completed pullback preserves energy norm by density. -/
theorem costaArticlePhysicalHoleEnergyPullback_norm
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (e : costaArticleSymmetryGroup)
    (he : MeasurePreserving (costaPhysicalBoundaryAction ε e)
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha)
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha))
    (hemb : MeasurableEmbedding (costaPhysicalBoundaryAction ε e))
    (u : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α) :
    ‖costaArticlePhysicalHoleEnergyPullback hHM ε hε ha hn α e he hemb u‖ = ‖u‖ := by
  let E := costaArticlePhysicalHoleEnergySourceToCompletion hHM ε hε ha hn α
  let P := costaArticlePhysicalHoleEnergyPullback hHM ε hε ha hn α e he hemb
  have hd : DenseRange E := costaArticlePhysicalHoleEnergySourceToCompletion_denseRange
    hHM ε hε ha hn α
  change ‖P u‖ = ‖u‖
  refine hd.induction_on u ?_ ?_
  · exact isClosed_eq P.continuous.norm continuous_norm
  · intro a
    change ‖costaArticlePhysicalHoleEnergyPullback hHM ε hε ha hn α e he hemb
      (costaArticlePhysicalHoleEnergySourceToCompletion hHM ε hε ha hn α a)‖ =
      ‖costaArticlePhysicalHoleEnergySourceToCompletion hHM ε hε ha hn α a‖
    rw [costaArticlePhysicalHoleEnergyPullback_apply]
    let A := costaArticlePhysicalHoleEnergySourceLinearEquiv hHM ε hε ha hn α
    have hnorm (b : CostaPhysicalHoleWeightedSource hHM ε hε α) :
        ‖costaArticlePhysicalHoleEnergySourceToCompletion hHM ε hε ha hn α b‖ ^ 2 =
        costaArticlePhysicalHoleShiftedPairing hHM ε hε ha α b b := by
      rw [← real_inner_self_eq_norm_sq]
      exact costaArticlePhysicalHoleEnergyCompletionEmbedding_inner hHM ε hε ha hn α
        (A.symm b) (A.symm b)
    have hp := costaArticlePhysicalHoleShiftedPairing_pullback_of_boundary
      hHM ε hε ha α e he hemb a a
    have hs : ‖costaArticlePhysicalHoleEnergySourceToCompletion hHM ε hε ha hn α
        (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e a)‖ ^ 2 =
        ‖costaArticlePhysicalHoleEnergySourceToCompletion hHM ε hε ha hn α a‖ ^ 2 := by
      exact (hnorm (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e a)).trans
        (hp.trans (hnorm a).symm)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

end SteklovLean.Costa
