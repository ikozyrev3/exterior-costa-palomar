module

public import SteklovLean.Costa.WeightedOpenLiftSource

@[expose] public section

/-! The article's supremum of the pointwise sum, compared with the complete
weighted two-jet product norm. Constants do not depend on the weight or hole. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Costa
open scoped Topology NNReal

section Generic
variable {X E F : Type*} [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local instance weightedSourceGradientNormedAddCommGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance weightedSourceGradientNormedSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance

def weightedOpenC2PointwiseSize (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x)
    (S : Set E) (π : S → X) (u : weightedOpenC2Graph (F := F) α w hw S π) : C(X, ℝ) :=
  ⟨fun x => ‖u.val.1 x‖ + ‖u.val.2.1 x‖ + ‖u.val.2.2.val.1 x‖, by
    have h0 : Continuous (fun x : X => ‖u.val.1 x‖) := u.val.1.continuous.norm
    have h1 : Continuous (fun x : X => ‖u.val.2.1 x‖) := u.val.2.1.continuous.norm
    have h2 : Continuous (fun x : X => ‖u.val.2.2.val.1 x‖) :=
      (u.val.2.2.val.1 : C(X, E →L[ℝ] (E →L[ℝ] F))).continuous.norm
    exact (h0.add h1).add h2⟩

def weightedOpenC2ArticleSize (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x)
    (S : Set E) (π : S → X) (u : weightedOpenC2Graph (F := F) α w hw S π) : ℝ :=
  ‖weightedOpenC2PointwiseSize α w hw S π u‖ + ‖u.val.2.2.val.2‖

lemma weightedOpenC2PointwiseSize_nonneg (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x)
    (S : Set E) (π : S → X) (u : weightedOpenC2Graph (F := F) α w hw S π) (x : X) :
    0 ≤ weightedOpenC2PointwiseSize α w hw S π u x :=
  add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)


lemma weightedOpenC2ArticleSize_comparison (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x)
    (S : Set E) (π : S → X) (u : weightedOpenC2Graph (F := F) α w hw S π) :
    ‖u‖ ≤ weightedOpenC2ArticleSize α w hw S π u ∧
      weightedOpenC2ArticleSize α w hw S π u ≤ 4 * ‖u‖ := by
  let P := weightedOpenC2PointwiseSize α w hw S π u
  have hpoint (x : X) : ‖u.val.1 x‖ + ‖u.val.2.1 x‖ + ‖u.val.2.2.val.1 x‖ ≤ ‖P‖ := by
    have hp := P.norm_coe_le_norm x
    rw [Real.norm_eq_abs, abs_of_nonneg (weightedOpenC2PointwiseSize_nonneg α w hw S π u x)] at hp
    exact hp
  have h0 : ‖u.val.1‖ ≤ ‖P‖ := (ContinuousMap.norm_le _ (norm_nonneg P)).mpr fun x => by
    linarith [hpoint x, norm_nonneg (u.val.2.1 x), norm_nonneg (u.val.2.2.val.1 x)]
  have h1 : ‖u.val.2.1‖ ≤ ‖P‖ := (ContinuousMap.norm_le _ (norm_nonneg P)).mpr fun x => by
    linarith [hpoint x, norm_nonneg (u.val.1 x), norm_nonneg (u.val.2.2.val.1 x)]
  have h2 : ‖u.val.2.2.val.1‖ ≤ ‖P‖ := (ContinuousMap.norm_le _ (norm_nonneg P)).mpr fun x => by
    linarith [hpoint x, norm_nonneg (u.val.1 x), norm_nonneg (u.val.2.1 x)]
  have hnorm : ‖u‖ = max ‖u.val.1‖ (max ‖u.val.2.1‖
      (max ‖u.val.2.2.val.1‖ ‖u.val.2.2.val.2‖)) := rfl
  have h0u : ‖u.val.1‖ ≤ ‖u‖ := by rw [hnorm]; exact le_max_left _ _
  have h1u : ‖u.val.2.1‖ ≤ ‖u‖ := by
    rw [hnorm]; exact (le_max_left _ _).trans (le_max_right _ _)
  have h2u : ‖u.val.2.2.val.1‖ ≤ ‖u‖ := by
    rw [hnorm]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h3u : ‖u.val.2.2.val.2‖ ≤ ‖u‖ := by
    rw [hnorm]; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hP : ‖P‖ ≤ 3 * ‖u‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg u))).mpr
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (weightedOpenC2PointwiseSize_nonneg α w hw S π u x)]
    change ‖u.val.1 x‖ + ‖u.val.2.1 x‖ + ‖u.val.2.2.val.1 x‖ ≤ _
    linarith [(u.val.1.norm_coe_le_norm x).trans h0u,
      (u.val.2.1.norm_coe_le_norm x).trans h1u,
      (u.val.2.2.val.1.norm_coe_le_norm x).trans h2u]
  change ‖u‖ ≤ ‖P‖ + ‖u.val.2.2.val.2‖ ∧ ‖P‖ + ‖u.val.2.2.val.2‖ ≤ 4 * ‖u‖
  constructor
  · rw [hnorm]
    exact max_le (h0.trans (le_add_of_nonneg_right (norm_nonneg _)))
      (max_le (h1.trans (le_add_of_nonneg_right (norm_nonneg _)))
        (max_le (h2.trans (le_add_of_nonneg_right (norm_nonneg _)))
          (le_add_of_nonneg_left (norm_nonneg P))))
  · linarith

end Generic

abbrev costaPhysicalHoleWeightedArticleSize
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) : ℝ :=
  weightedOpenC2ArticleSize α _ _ _ _ u

lemma costaPhysicalHoleWeightedArticleSize_comparison
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    ‖u‖ ≤ costaPhysicalHoleWeightedArticleSize hHM ε hε α u ∧
      costaPhysicalHoleWeightedArticleSize hHM ε hε α u ≤ 4 * ‖u‖ :=
  weightedOpenC2ArticleSize_comparison α _ _ _ _ u

end SteklovLean.Costa
