module

public import SteklovLean.Costa.ArticleGreenShift
public import SteklovLean.Costa.ArticleRobinWeakCompactFactorization
public import SteklovLean.Costa.ArticleSourceCompactReading

@[expose] public section

/-! The compact mass correction for the actual fixed-hole shifted form. -/
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
namespace SteklovLean.Costa

open MeasureTheory
open scoped NNReal BoundedContinuousFunction

attribute [local instance] weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

/-- The continuous-data Riesz solution with the actual weighted source value
as volume datum. Its weak pairing is precisely the flat-area mass pairing. -/
noncomputable def costaArticlePhysicalHoleMassCorrection
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0) :
    CostaPhysicalHoleWeightedSource hHM ε hε α →L[ℝ]
      costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α :=
  (costaArticlePhysicalHoleContinuousWeakSolutionCLM hHM ε hε hεatlas hεnormal α).comp
    ((costaPhysicalHoleBoundedToContinuousCLM ε).comp
      ((costaWeightedSourceBoundedReading hHM ε hε α).mkContinuous
        (3 * costaArticleScaleRadius hHM) (by
          intro u
          apply (BoundedContinuousFunction.norm_le (by
            have := costaArticleScaleRadius_pos hHM
            positivity)).2
          intro q
          change ‖costaWeightedSourceValueContinuousOperator hHM ε hε α u q‖ ≤ _
          rw [costaWeightedSourceValueContinuousOperator_apply,
            localWeightedHolderScalarMultiplier_apply, norm_smul,
            Real.norm_of_nonneg (costaPhysicalHoleWeight_pos hHM ε hε q).le]
          exact (mul_le_mul
            (costaPhysicalHoleWeight_upper_bound hHM ε q)
            ((u.val.1.norm_coe_le_norm q).trans (le_max_left _ _))
            (norm_nonneg _) (by have := costaArticleScaleRadius_pos hHM; positivity)))))


theorem costaArticlePhysicalHoleMassCorrection_weakEquation
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (v : costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α) :
    inner ℝ (costaArticlePhysicalHoleMassCorrection hHM ε hε hεatlas hεnormal α u)
      (costaArticlePhysicalHoleEnergyCompletionEmbedding hHM ε hε hεatlas hεnormal α v) =
      ∫ q, costaPhysicalHoleWeightedSourceValue hHM ε hε α u q *
        costaPhysicalHoleWeightedSourceValue hHM ε hε α v.toSource q
          ∂costaPhysicalHoleFlatAreaMeasure ε := by
  exact costaArticlePhysicalHoleContinuousWeakSolution_spec hHM ε hε hεatlas hεnormal α
    (costaPhysicalHoleWeightedSourceValue hHM ε hε α u) v

/-- A classical homogeneous Jacobi–Robin source satisfying Green's identity
is a fixed vector of the shifted mass correction in the energy completion. -/
theorem costaArticlePhysicalHoleMassCorrection_green_fixed
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (hgreen : costaArticlePhysicalHoleGreenIdentity hHM ε hε hεatlas α u 0 0) :
    costaArticlePhysicalHoleEnergyCompletionEmbedding hHM ε hε hεatlas hεnormal α ⟨u⟩ =
      (costaCompactifiedPotentialSup + 1) •
        costaArticlePhysicalHoleMassCorrection hHM ε hε hεatlas hεnormal α u := by
  let W := costaCompactifiedPotentialSup + 1
  let U := costaPhysicalHoleWeightedSourceValue hHM ε hε α u
  let f : C(CostaPhysicalHoleCarrier ε, ℝ) := W • U
  obtain ⟨V, hV, huniq⟩ :=
    costaArticlePhysicalHoleEnergyCompletion_weakSolution_forcing_existsUnique
      hHM ε hε hεatlas hεnormal α f
  have hleft : ∀ v : costaArticlePhysicalHoleEnergySource
      hHM ε hε hεatlas hεnormal α,
      inner ℝ (costaArticlePhysicalHoleEnergyCompletionEmbedding
        hHM ε hε hεatlas hεnormal α ⟨u⟩)
        (costaArticlePhysicalHoleEnergyCompletionEmbedding
          hHM ε hε hεatlas hεnormal α v) =
        ∫ q, f q * costaPhysicalHoleWeightedSourceValue hHM ε hε α v.toSource q
          ∂costaPhysicalHoleFlatAreaMeasure ε := by
    intro v
    rw [costaArticlePhysicalHoleEnergyCompletionEmbedding_inner]
    change costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α u v.toSource = _
    rw [costaArticlePhysicalHoleShiftedPairing_of_green hHM ε hε hεatlas α
      u v.toSource 0 0 hgreen]
    simp [f, W, U]
  have hright : ∀ v : costaArticlePhysicalHoleEnergySource
      hHM ε hε hεatlas hεnormal α,
      inner ℝ ((costaCompactifiedPotentialSup + 1) •
        costaArticlePhysicalHoleMassCorrection hHM ε hε hεatlas hεnormal α u)
        (costaArticlePhysicalHoleEnergyCompletionEmbedding
          hHM ε hε hεatlas hεnormal α v) =
        ∫ q, f q * costaPhysicalHoleWeightedSourceValue hHM ε hε α v.toSource q
          ∂costaPhysicalHoleFlatAreaMeasure ε := by
    intro v
    rw [real_inner_smul_left, costaArticlePhysicalHoleMassCorrection_weakEquation]
    change W * (∫ q, U q * costaPhysicalHoleWeightedSourceValue
      hHM ε hε α v.toSource q ∂costaPhysicalHoleFlatAreaMeasure ε) = _
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with q
    change W * (U q * _) = (W * U q) * _
    ring
  exact (huniq _ hleft).trans (huniq _ hright).symm

end SteklovLean.Costa
