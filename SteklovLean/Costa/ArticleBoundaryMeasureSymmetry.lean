module

public import SteklovLean.Costa.ArticleBoundaryEquiv
public import SteklovLean.Costa.ArticleBoundaryMeasureGlue

@[expose] public section

/-! The article action preserves canonical boundary volume by transporting
the global smooth parametrization and its speed. -/
noncomputable section
set_option maxHeartbeats 1600000
namespace SteklovLean.Costa
open MeasureTheory Set
open scoped ContDiff Topology ENNReal

theorem costaPhysicalBoundaryAction_measurePreserving_of_parametrization
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (z : ℝ → ℂ) (hz : ContDiff ℝ ∞ z)
    (hf : ∀ t, costaTorusProjection (z t) ∈ frontier (costaPhysicalHoleDomain ε))
    (c : AddCircle (2 * Real.pi) ≃ₜ CostaPhysicalHoleBoundary ε)
    (hc : ∀ t ∈ Ico 0 (2 * Real.pi),
      (c (t : AddCircle (2 * Real.pi))).val = costaTorusProjection (z t))
    (e : costaArticleSymmetryGroup) :
    MeasurePreserving (costaPhysicalBoundaryAction ε e)
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha)
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha) := by
  let S := costaPhysicalHolePlaneIsometry e
  let z' : ℝ → ℂ := fun t => S (z t)
  let a := costaPhysicalBoundaryActionEquiv ε e
  let c' := c.trans a.toHomeomorph
  have hz' : ContDiff ℝ ∞ z' := S.contDiff.comp hz
  have hp (t : ℝ) : costaTorusProjection (z' t) =
      costaArticleFullTorusAction e (costaTorusProjection (z t)) :=
    costaPhysicalHolePlaneIsometry_projection e (z t)
  have hf' (t : ℝ) : costaTorusProjection (z' t) ∈ frontier (costaPhysicalHoleDomain ε) := by
    rw [hp]
    exact (costaPhysicalBoundary_action_invariant ε e _).mpr (hf t)
  have hc' (t : ℝ) (ht : t ∈ Ico 0 (2 * Real.pi)) :
      (c' (t : AddCircle (2 * Real.pi))).val = costaTorusProjection (z' t) := by
    rw [hp, ← hc t ht]
    rfl
  have hs (t : ℝ) : ‖deriv z' t‖ = ‖deriv z t‖ := by
    have hd : HasDerivAt z (deriv z t) t := (hz.differentiable (by simp) t).hasDerivAt
    have hd' := S.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
    change HasDerivAt z' (S (deriv z t)) t at hd'
    rw [hd'.deriv, S.norm_map]
  have hmap : Measure.map (costaPhysicalBoundaryAction ε e)
      (costaPhysicalHoleBoundaryArticleArclengthMeasure ε c z) =
      costaPhysicalHoleBoundaryArticleArclengthMeasure ε c' z' := by
    unfold costaPhysicalHoleBoundaryArticleArclengthMeasure costaParametricArclengthMeasure
    have hmc : Measurable (fun t : ℝ => c (t : AddCircle (2 * Real.pi))) :=
      (c.continuous.comp (AddCircle.continuous_mk' _)).measurable
    have hm : Measurable (costaPhysicalBoundaryAction ε e) :=
      (costaPhysicalBoundaryAction_measurableEmbedding ε e).measurable
    rw [Measure.map_map hm hmc]
    have hspeed : (fun t => ENNReal.ofReal ‖deriv z' t‖) =
        (fun t => ENNReal.ofReal ‖deriv z t‖) := funext fun t => congrArg ENNReal.ofReal (hs t)
    rw [hspeed]
    rfl
  rw [costaPhysicalHoleBoundaryArticleArclengthMeasure_eq_rie hHM ε hε ha z hz hf c hc,
      costaPhysicalHoleBoundaryArticleArclengthMeasure_eq_rie hHM ε hε ha z' hz' hf' c' hc'] at hmap
  exact ⟨(costaPhysicalBoundaryAction_measurableEmbedding ε e).measurable, hmap⟩

/-- On sufficiently small genuine Costa holes every article symmetry
preserves the canonical boundary volume. -/
theorem costaPhysicalBoundaryAction_measurePreserving_small
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ε : ℝ) (hε : 0 < ε) (_ : ε < ε₀)
      (ha : ε < costaBoundaryAtlasRadius hHM) (e : costaArticleSymmetryGroup),
      MeasurePreserving (costaPhysicalBoundaryAction ε e)
        (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha)
        (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha) := by
  obtain ⟨ε₀, hε₀, hg⟩ :=
    costaPhysicalHoleBoundary_global_article_arclength_measure_eq_rie hHM
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hsmall ha e
  obtain ⟨z, hz, hf, c, hc, _⟩ := hg ε hε hsmall ha
  exact costaPhysicalBoundaryAction_measurePreserving_of_parametrization
    hHM ε hε ha z hz hf c hc e


end SteklovLean.Costa
