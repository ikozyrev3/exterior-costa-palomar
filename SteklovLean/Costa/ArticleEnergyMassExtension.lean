module

public import SteklovLean.Costa.ArticleMassSymmetry

@[expose] public section

/-! Extension of the actual flat mass correction to the energy completion. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace SteklovLean.Costa
open MeasureTheory
open scoped NNReal

/-- The flat square mass of an energy-source vector is bounded by its
shifted energy. -/
theorem costaArticlePhysicalHoleEnergy_mass_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (u : costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α) :
    (∫ q, (costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource q) ^ 2
      ∂costaPhysicalHoleFlatAreaMeasure ε) ≤ ‖u‖ ^ 2 := by
  let μ := costaPhysicalHoleFlatAreaMeasure ε
  let f := costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource
  let D := costaArticlePhysicalHoleH1Density hHM ε hε α u.toSource
  let : IsFiniteMeasure μ := costaPhysicalHoleFlatAreaMeasure_isFinite ε
  have hf : Integrable (fun q => (f q) ^ 2) μ :=
    (f.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hD : Continuous D := by
    change Continuous (fun q => ‖u.toSource.val.2.1 q‖ ^ 2 + (f q) ^ 2)
    exact (((u.toSource.val.2.1).continuous.norm).pow 2).add (f.continuous.pow 2)
  have hDi : Integrable D μ := hD.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hmono : (∫ q, (f q) ^ 2 ∂μ) ≤ ∫ q, D q ∂μ := by
    apply integral_mono hf hDi
    intro q
    change (f q) ^ 2 ≤ ‖u.toSource.val.2.1 q‖ ^ 2 + (f q) ^ 2
    linarith [sq_nonneg ‖u.toSource.val.2.1 q‖]
  calc
    _ ≤ costaArticlePhysicalHoleH1Energy hHM ε hε α u.toSource := hmono
    _ ≤ costaArticlePhysicalHoleShiftedBilinForm hHM ε hε hεatlas α u.toSource u.toSource :=
      costaArticlePhysicalHoleShiftedBilinForm_controls_h1 hHM ε hε hεatlas α u.toSource
    _ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u

/-- The mass correction on the energy source has norm at most one. -/
theorem costaArticlePhysicalHoleMassCorrection_energy_norm_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (u : costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α) :
    ‖costaArticlePhysicalHoleMassCorrection hHM ε hε hεatlas hεnormal α u.toSource‖ ≤ ‖u‖ := by
  let f := costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource
  obtain ⟨V, hV, _⟩ := costaArticlePhysicalHoleEnergyCompletion_weakSolution_forcing_norm_le
    hHM ε hε hεatlas hεnormal α f
  have heq : costaArticlePhysicalHoleMassCorrection
      hHM ε hε hεatlas hεnormal α u.toSource = V := by
    obtain ⟨W, hW, huniq⟩ := costaArticlePhysicalHoleEnergyCompletion_weakSolution_forcing_existsUnique
      hHM ε hε hεatlas hεnormal α f
    apply (huniq _ ?_).trans (huniq _ hV.1).symm
    intro v
    exact costaArticlePhysicalHoleMassCorrection_weakEquation
      hHM ε hε hεatlas hεnormal α u.toSource v
  rw [heq]
  apply hV.2.trans
  have hsq : (∫ q, ‖f q‖ ^ (2 : ℝ) ∂costaPhysicalHoleFlatAreaMeasure ε) ≤ ‖u‖ ^ 2 := by
    calc
      _ = ∫ q, (f q) ^ 2 ∂costaPhysicalHoleFlatAreaMeasure ε := by
        apply integral_congr_ae
        filter_upwards [] with q
        rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
      _ ≤ _ := costaArticlePhysicalHoleEnergy_mass_le hHM ε hε hεatlas hεnormal α u
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _))

/-- Bounded linear map on the energy source, with the true mass pairing. -/
noncomputable def costaArticlePhysicalHoleEnergyMassCorrection
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0) :
    costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α →L[ℝ]
      costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α :=
  LinearMap.mkContinuous
    ((costaArticlePhysicalHoleMassCorrection hHM ε hε hεatlas hεnormal α).toLinearMap.comp
      (costaArticlePhysicalHoleEnergySourceLinearEquiv
        hHM ε hε hεatlas hεnormal α).toLinearMap)
    1 (by
      intro u
      change ‖costaArticlePhysicalHoleMassCorrection
        hHM ε hε hεatlas hεnormal α u.toSource‖ ≤ 1 * ‖u‖
      simpa using costaArticlePhysicalHoleMassCorrection_energy_norm_le
        hHM ε hε hεatlas hεnormal α u)

/-- The energy-bounded mass correction extends uniquely to the shifted
energy completion. -/
noncomputable def costaArticlePhysicalHoleCompletedMassCorrection
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0) :
    costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α →L[ℝ]
      costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α :=
  (costaArticlePhysicalHoleEnergyMassCorrection
    hHM ε hε hεatlas hεnormal α).fromCompletion

theorem costaArticlePhysicalHoleCompletedMassCorrection_apply
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (u : costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α) :
    costaArticlePhysicalHoleCompletedMassCorrection hHM ε hε hεatlas hεnormal α
      (costaArticlePhysicalHoleEnergyCompletionEmbedding hHM ε hε hεatlas hεnormal α u) =
        costaArticlePhysicalHoleMassCorrection hHM ε hε hεatlas hεnormal α u.toSource := by
  change (costaArticlePhysicalHoleEnergyMassCorrection hHM ε hε hεatlas hεnormal α).fromCompletion
    (u : UniformSpace.Completion _) = _
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

theorem costaArticlePhysicalHoleCompletedMassCorrection_symmetric
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (u v : costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α) :
    inner ℝ (costaArticlePhysicalHoleCompletedMassCorrection hHM ε hε hεatlas hεnormal α u) v =
      inner ℝ (costaArticlePhysicalHoleCompletedMassCorrection hHM ε hε hεatlas hεnormal α v) u := by
  let E := costaArticlePhysicalHoleEnergyCompletionEmbedding hHM ε hε hεatlas hεnormal α
  let T := costaArticlePhysicalHoleCompletedMassCorrection hHM ε hε hεatlas hεnormal α
  have hd : DenseRange E := UniformSpace.Completion.denseRange_coe
  change inner ℝ (T u) v = inner ℝ (T v) u
  refine hd.induction_on u ?_ ?_
  · exact isClosed_eq (T.continuous.inner continuous_const)
      (continuous_const.inner continuous_id)
  · intro a
    refine hd.induction_on v ?_ ?_
    · exact isClosed_eq (continuous_const.inner continuous_id)
        (T.continuous.inner continuous_const)
    · intro b
      dsimp only [T, E]
      rw [costaArticlePhysicalHoleCompletedMassCorrection_apply,
        costaArticlePhysicalHoleCompletedMassCorrection_apply]
      exact costaArticlePhysicalHoleMassCorrection_symmetric
        hHM ε hε hεatlas hεnormal α a.toSource b.toSource


end SteklovLean.Costa
