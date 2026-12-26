module

public import SteklovLean.Costa.WeightedOpenLiftSource

@[expose] public section

/-! Actual C2 regularity on the open lift of the weighted physical-hole source. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace SteklovLean.Costa
open scoped Topology NNReal

section Generic
variable {X E F : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [CompactSpace X] [NormedSpace ℝ E] in
lemma openLiftReading_continuousOn (S : Set E) (π : S → X) (hπ : Continuous π)
    (f : C(X, F)) : ContinuousOn (openLiftReading S π f) S := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have heq : (fun z : S => openLiftReading S π f z.val) = f ∘ π := by
    funext z
    exact openLiftReading_mem S π f z
  change Continuous (fun z : S => openLiftReading S π f z.val)
  rw [heq]
  exact f.continuous.comp hπ

end Generic

section Weighted
variable {X E F : Type*} [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma weightedOpenC2Graph_contDiffOn (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x)
    (S : Set E) (hS : IsOpen S) (π : S → X) (hπ : Continuous π)
    (u : weightedOpenC2Graph (F := F) α w hw S π) :
    ContDiffOn ℝ 2 (openLiftReading S π (localWeightedHolderScalarMultiplier w u.val.1)) S := by
  apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 1) hS.uniqueDiffOn).mpr
  refine ⟨by norm_num, openLiftReading S π u.val.2.1, ?_, ?_⟩
  · apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0) hS.uniqueDiffOn).mpr
    refine ⟨by norm_num, openLiftReading S π (scaledLocalHolderToContinuous α w hw u.val.2.2), ?_, ?_⟩
    · exact contDiffOn_zero.mpr (openLiftReading_continuousOn S π hπ _)
    · intro z hz
      have hd := weightedOpenC2Graph_second_derivative α w hw S π u ⟨z, hz⟩
      rw [openLiftReading_mem S π _ ⟨z, hz⟩]
      exact hd.hasFDerivWithinAt
  · intro z hz
    have hd := weightedOpenC2Graph_first_derivative α w hw S π u ⟨z, hz⟩
    rw [openLiftReading_mem S π _ ⟨z, hz⟩]
    exact hd.hasFDerivWithinAt

lemma weightedOpenC2Graph_fderiv (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x)
    (S : Set E) (π : S → X) (u : weightedOpenC2Graph (F := F) α w hw S π) (z : S) :
    fderiv ℝ (openLiftReading S π (localWeightedHolderScalarMultiplier w u.val.1)) z.val =
      u.val.2.1 (π z) :=
  (weightedOpenC2Graph_first_derivative α w hw S π u z).fderiv

lemma weightedOpenC2Graph_fderiv_gradient (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x)
    (S : Set E) (π : S → X) (u : weightedOpenC2Graph (F := F) α w hw S π) (z : S) :
    fderiv ℝ (openLiftReading S π u.val.2.1) z.val =
      scaledLocalHolderToContinuous α w hw u.val.2.2 (π z) :=
  (weightedOpenC2Graph_second_derivative α w hw S π u z).fderiv

lemma weightedOpenC2Graph_second_fderiv (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x)
    (S : Set E) (hS : IsOpen S) (π : S → X)
    (u : weightedOpenC2Graph (F := F) α w hw S π) (z : S) :
    fderiv ℝ (fderiv ℝ (openLiftReading S π (localWeightedHolderScalarMultiplier w u.val.1))) z.val =
      scaledLocalHolderToContinuous α w hw u.val.2.2 (π z) := by
  have heq : fderiv ℝ (openLiftReading S π (localWeightedHolderScalarMultiplier w u.val.1))
      =ᶠ[𝓝 z.val] openLiftReading S π u.val.2.1 := by
    filter_upwards [hS.mem_nhds z.property] with x hx
    rw [show openLiftReading S π u.val.2.1 x = u.val.2.1 (π ⟨x, hx⟩) from
      openLiftReading_mem S π _ ⟨x, hx⟩]
    exact weightedOpenC2Graph_fderiv α w hw S π u ⟨x, hx⟩
  rw [heq.fderiv_eq]
  exact weightedOpenC2Graph_fderiv_gradient α w hw S π u z

end Weighted

lemma costaPhysicalHoleInteriorReading_continuous (ε : ℝ) :
    Continuous (costaPhysicalHoleInteriorReading ε) :=
  (isCoveringMap_costaTorusProjection.continuous.comp continuous_subtype_val).subtype_mk _

lemma costaPhysicalHoleWeightedSource_contDiffOn
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    ContDiffOn ℝ 2 (openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1))
      (costaPhysicalHoleInteriorLift ε) :=
  weightedOpenC2Graph_contDiffOn α _ _ _ (costaPhysicalHoleInteriorLift_isOpen ε) _
    (costaPhysicalHoleInteriorReading_continuous ε) u

end SteklovLean.Costa
