module

public import SteklovLean.Costa.PhysicalHoleHolderTarget

@[expose] public section

/-! Actual article symmetries on the full closed physical-hole carrier,
including the weight and the exact local Holder pairs. -/
noncomputable section
namespace SteklovLean.Costa
open Set
open scoped Topology NNReal

def costaPhysicalHoleAction (ε : ℝ) (e : costaArticleSymmetryGroup)
    (q : CostaPhysicalHoleCarrier ε) : CostaPhysicalHoleCarrier ε :=
  ⟨costaArticleFullTorusAction e q.val, (costaPhysicalHoleDomain_invariant ε e q.val).mpr q.property⟩

lemma costaPhysicalHoleAction_one (ε : ℝ) (q : CostaPhysicalHoleCarrier ε) :
    costaPhysicalHoleAction ε 1 q = q := by
  apply Subtype.ext
  change costaArticleFullTorusAction 1 q.val = q.val
  rw [map_one]
  rfl

lemma costaPhysicalHoleAction_mul (ε : ℝ) (e f : costaArticleSymmetryGroup)
    (q : CostaPhysicalHoleCarrier ε) :
    costaPhysicalHoleAction ε (e * f) q = costaPhysicalHoleAction ε e (costaPhysicalHoleAction ε f q) := by
  apply Subtype.ext
  change costaArticleFullTorusAction (e * f) q.val =
    costaArticleFullTorusAction e (costaArticleFullTorusAction f q.val)
  rw [map_mul]
  rfl

lemma costaPhysicalHoleAction_isometry (ε : ℝ) (e : costaArticleSymmetryGroup) :
    Isometry (costaPhysicalHoleAction ε e) := by
  intro p q
  exact (costaArticleFullTorusAction e).isometry p.val q.val

def costaPhysicalHoleActionEquiv (ε : ℝ) (e : costaArticleSymmetryGroup) :
    CostaPhysicalHoleCarrier ε ≃ᵢ CostaPhysicalHoleCarrier ε where
  toFun := costaPhysicalHoleAction ε e
  invFun := costaPhysicalHoleAction ε e⁻¹
  left_inv q := by rw [← costaPhysicalHoleAction_mul, inv_mul_cancel, costaPhysicalHoleAction_one]
  right_inv q := by rw [← costaPhysicalHoleAction_mul, mul_inv_cancel, costaPhysicalHoleAction_one]
  isometry_toFun := costaPhysicalHoleAction_isometry ε e


lemma costaPhysicalHoleWeight_action
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (e : costaArticleSymmetryGroup)
    (q : CostaPhysicalHoleCarrier ε) :
    costaPhysicalHoleWeight hHM ε (costaPhysicalHoleAction ε e q) = costaPhysicalHoleWeight hHM ε q :=
  costaArticleSaddleWeight_invariant hHM e q.val

lemma costaPhysicalHolePotential_action (ε : ℝ) (e : costaArticleSymmetryGroup)
    (q : CostaPhysicalHoleCarrier ε) :
    costaCompactifiedPotential (costaPhysicalHoleAction ε e q).val = costaCompactifiedPotential q.val :=
  costaCompactifiedPotential_article_action e q.val

def costaPhysicalHoleContinuousPullback (ε : ℝ) (e : costaArticleSymmetryGroup) :
    C(CostaPhysicalHoleCarrier ε, ℝ) →L[ℝ] C(CostaPhysicalHoleCarrier ε, ℝ) :=
  ContinuousMap.compCLM (R := ℝ) ℝ
    ⟨costaPhysicalHoleAction ε e, (costaPhysicalHoleAction_isometry ε e).continuous⟩

lemma costaPhysicalHoleContinuousPullback_norm_eq (ε : ℝ) (e : costaArticleSymmetryGroup)
    (f : C(CostaPhysicalHoleCarrier ε, ℝ)) :
    ‖costaPhysicalHoleContinuousPullback ε e f‖ = ‖f‖ := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
    intro q
    exact f.norm_coe_le_norm (costaPhysicalHoleAction ε e q)
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro q
    have h := (costaPhysicalHoleContinuousPullback ε e f).norm_coe_le_norm (costaPhysicalHoleAction ε e⁻¹ q)
    change ‖f (costaPhysicalHoleAction ε e (costaPhysicalHoleAction ε e⁻¹ q))‖ ≤ _ at h
    simpa only [← costaPhysicalHoleAction_mul, mul_inv_cancel, costaPhysicalHoleAction_one] using h

def costaPhysicalHoleHolderPairAction
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (e : costaArticleSymmetryGroup)
    (p : LocalWeightedHolderPairs (CostaPhysicalHoleCarrier ε)
      (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi))) :
    LocalWeightedHolderPairs (CostaPhysicalHoleCarrier ε)
      (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi)) :=
  ⟨(costaPhysicalHoleAction ε e p.val.1,
    (costaPhysicalHoleAction ε e p.val.2.1, costaPhysicalHoleAction ε e p.val.2.2)),
    (by intro h; exact p.property.1 ((costaPhysicalHoleAction_isometry ε e).injective h)),
    (by
      change dist (costaPhysicalHoleAction ε e p.val.2.1) (costaPhysicalHoleAction ε e p.val.1) <
        costaPhysicalHoleWeight hHM ε (costaPhysicalHoleAction ε e p.val.1) / (8 * Real.pi)
      rw [(costaPhysicalHoleAction_isometry ε e).dist_eq, costaPhysicalHoleWeight_action]
      exact p.property.2.1),
    (by
      change dist (costaPhysicalHoleAction ε e p.val.2.2) (costaPhysicalHoleAction ε e p.val.1) <
        costaPhysicalHoleWeight hHM ε (costaPhysicalHoleAction ε e p.val.1) / (8 * Real.pi)
      rw [(costaPhysicalHoleAction_isometry ε e).dist_eq, costaPhysicalHoleWeight_action]
      exact p.property.2.2)⟩


lemma costaPhysicalHoleHolderDifference_action
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (α : ℝ≥0) (e : costaArticleSymmetryGroup)
    (f : CostaPhysicalHoleCarrier ε → F)
    (p : LocalWeightedHolderPairs (CostaPhysicalHoleCarrier ε)
      (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi))) :
    localWeightedHolderDifference α (fun q => costaPhysicalHoleWeight hHM ε q ^ (1 + (α : ℝ)))
      (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi))
      (fun q => f (costaPhysicalHoleAction ε e q)) p =
    localWeightedHolderDifference α (fun q => costaPhysicalHoleWeight hHM ε q ^ (1 + (α : ℝ)))
      (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi)) f
      (costaPhysicalHoleHolderPairAction hHM ε e p) := by
  simp only [localWeightedHolderDifference, costaPhysicalHoleHolderPairAction,
    costaPhysicalHoleWeight_action, (costaPhysicalHoleAction_isometry ε e).dist_eq]

end SteklovLean.Costa
