module

public import SteklovLean.Costa.ArticleRobinShiftedEnergy
public import SteklovLean.Costa.PhysicalHoleSymmetryAction

@[expose] public section

/-! The article symmetries preserve the actual restricted flat area. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace SteklovLean.Costa
open MeasureTheory Set
open scoped NNReal

theorem costaPhysicalHoleAction_measurePreserving (ε : ℝ)
    (e : costaArticleSymmetryGroup) :
    MeasurePreserving (costaPhysicalHoleAction ε e)
      (costaPhysicalHoleFlatAreaMeasure ε) (costaPhysicalHoleFlatAreaMeasure ε) := by
  let D := costaPhysicalHoleDomain ε
  let i := fun q : CostaPhysicalHoleCarrier ε => q.val
  have hD : MeasurableSet D := (costaPhysicalHoleDomain_isClosed ε).measurableSet
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe hD
  have hpre : (costaArticleFullTorusAction e) ⁻¹' D = D := by
    ext q
    exact costaPhysicalHoleDomain_invariant ε e q
  have hp := (measurePreserving_costaArticleFullTorusAction e).restrict_preimage hD
  rw [hpre] at hp
  refine ⟨(costaPhysicalHoleAction_isometry ε e).continuous.measurable, ?_⟩
  apply hi.map_injective
  rw [Measure.map_map hi.measurable (costaPhysicalHoleAction_isometry ε e).continuous.measurable]
  have heq : i ∘ costaPhysicalHoleAction ε e = (costaArticleFullTorusAction e) ∘ i := rfl
  rw [heq, ← Measure.map_map (costaArticleFullTorusAction e).continuous.measurable hi.measurable,
    costaPhysicalHoleFlatAreaMeasure_map_subtypeVal]
  exact hp.map_eq

theorem costaPhysicalHoleAction_integral_comp (ε : ℝ)
    (e : costaArticleSymmetryGroup) (f : CostaPhysicalHoleCarrier ε → ℝ) :
    (∫ q, f (costaPhysicalHoleAction ε e q) ∂costaPhysicalHoleFlatAreaMeasure ε) =
      ∫ q, f q ∂costaPhysicalHoleFlatAreaMeasure ε := by
  exact (costaPhysicalHoleAction_measurePreserving ε e).integral_comp
    (costaPhysicalHoleActionEquiv ε e).toHomeomorph.measurableEmbedding f


end SteklovLean.Costa
