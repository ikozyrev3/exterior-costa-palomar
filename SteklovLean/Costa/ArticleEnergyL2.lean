module

public import SteklovLean.Costa.ArticleEnergyMassExtension

@[expose] public section

/-! The physical flat-area L² reading of the shifted energy space. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace SteklovLean.Costa
open MeasureTheory
open scoped NNReal ENNReal

/-- The continuous physical value regarded as a flat-area L² function. -/
noncomputable def costaPhysicalHoleValueL2
    (ε : ℝ) : C(CostaPhysicalHoleCarrier ε, ℝ) →L[ℝ]
      Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure ε) := by
  let : IsFiniteMeasure (costaPhysicalHoleFlatAreaMeasure ε) :=
    costaPhysicalHoleFlatAreaMeasure_isFinite ε
  exact ContinuousMap.toLp 2 _ ℝ

theorem costaPhysicalHoleValueL2_inner
    (ε : ℝ) (f g : C(CostaPhysicalHoleCarrier ε, ℝ)) :
    inner ℝ (costaPhysicalHoleValueL2 ε f) (costaPhysicalHoleValueL2 ε g) =
      ∫ q, f q * g q ∂costaPhysicalHoleFlatAreaMeasure ε := by
  let : IsFiniteMeasure (costaPhysicalHoleFlatAreaMeasure ε) :=
    costaPhysicalHoleFlatAreaMeasure_isFinite ε
  exact (ContinuousMap.inner_toLp (μ := costaPhysicalHoleFlatAreaMeasure ε) f g).trans
    (by simp only [conj_trivial, mul_comm])

/-- The actual value map, viewed on the energy source. -/
noncomputable def costaArticlePhysicalHoleEnergyValueL2
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0) :
    costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α →L[ℝ]
      Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure ε) := by
  let L : costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α →ₗ[ℝ]
      Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure ε) := {
    toFun := fun u => costaPhysicalHoleValueL2 ε
      (costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource)
    map_add' := by
      intro u v
      have he : costaPhysicalHoleWeightedSourceValue hHM ε hε α (u + v).toSource =
          costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource +
            costaPhysicalHoleWeightedSourceValue hHM ε hε α v.toSource := by
        ext q
        change costaPhysicalHoleWeight hHM ε q * (u.toSource.val.1 q + v.toSource.val.1 q) = _
        simp only [ContinuousMap.add_apply, costaPhysicalHoleWeightedSourceValue_apply]
        ring
      rw [he, map_add]
    map_smul' := by
      intro c u
      have he : costaPhysicalHoleWeightedSourceValue hHM ε hε α (c • u).toSource =
          c • costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource := by
        ext q
        change costaPhysicalHoleWeight hHM ε q * (c * u.toSource.val.1 q) = _
        simp only [ContinuousMap.smul_apply, smul_eq_mul, costaPhysicalHoleWeightedSourceValue_apply]
        ring
      rw [he, map_smul]
      rfl
  }
  refine L.mkContinuous 1 ?_
  intro u
  rw [one_mul]
  have hsq : ‖L u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ (costaPhysicalHoleValueL2 ε _) (costaPhysicalHoleValueL2 ε _) ≤ _
    rw [costaPhysicalHoleValueL2_inner]
    simpa only [pow_two] using costaArticlePhysicalHoleEnergy_mass_le
      hHM ε hε hεatlas hεnormal α u
  nlinarith [norm_nonneg (L u), norm_nonneg u]

end SteklovLean.Costa
