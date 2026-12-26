module

public import SteklovLean.Costa.ActualGTUniformProblemFamily
public import SteklovLean.Costa.ArticleUniformSequenceExtraction

@[expose] public section

/-! The intrinsic article Robin `Z` datum directly controls the continuous
physical Robin residual.  This is the boundary quantity needed by the
rescaled exterior trace argument and does not use a chart-cover comparison. -/

noncomputable section
set_option synthInstance.maxHeartbeats 160000
namespace SteklovLean.Costa

open Filter
open Manifold
open scoped NNReal Topology ContDiff Manifold

attribute [local instance] weightedRobinSourceNormedAddCommGroup
  weightedRobinSourceNormedSpace weightedRobinSourceCompleteSpace

/-- The first summand of the actual article `Z` datum is the norm of the
continuous physical Robin residual. -/
theorem costaActualGTArticleRobinZData_controls_continuous_norm
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεop : ε < costaWeightedRobinOperatorRadius hHM)
    (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    ‖costaWeightedSourceBoundaryRobinContinuousOperator hHM ε hε
      (hεop.trans_le (costaWeightedRobinOperatorRadius_le hHM)) α u‖ ≤
        costaActualGTArticleRobinZData hHM ε hε hεop α hα u := by
  dsimp [costaActualGTArticleRobinZData]
  calc
    _ ≤ _ + ε * ‖_‖ := le_add_of_nonneg_right (mul_nonneg hε.le (norm_nonneg _))
    _ ≤ _ + ε * ‖_‖ + _ := le_add_of_nonneg_right
      (mul_nonneg (Real.rpow_nonneg hε.le _)
      (NNReal.coe_nonneg _))

/-- The intrinsic Robin `Z` datum is absolutely homogeneous on the actual
weighted source carrier. -/
theorem costaActualGTArticleRobinZData_smul
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεop : ε < costaWeightedRobinOperatorRadius hHM)
    (α : ℝ≥0) (hα : α ≤ 1)
    (c : ℝ) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaActualGTArticleRobinZData hHM ε hε hεop α hα (c • u) =
      |c| * costaActualGTArticleRobinZData hHM ε hε hεop α hα u := by
  let hεnormal := hεop.trans_le (costaWeightedRobinOperatorRadius_le hHM)
  let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let f : C(CostaPhysicalHoleBoundary ε, ℝ) :=
    costaWeightedSourceBoundaryRobinContinuousOperator hHM ε hε hεnormal α u
  let fc : C(CostaPhysicalHoleBoundary ε, ℝ) :=
    costaWeightedSourceBoundaryRobinContinuousOperator hHM ε hε hεnormal α (c • u)
  let hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f := by
    change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1
      (costaWeightedSourceBoundaryRobinReading hHM ε hε hεatlas α u)
    exact (costaWeightedRobinOperator_function_class hHM ε hε hεop α hα u).1
  let hfc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 fc := by
    change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1
      (costaWeightedSourceBoundaryRobinReading hHM ε hε hεatlas α (c • u))
    exact (costaWeightedRobinOperator_function_class hHM ε hε hεop α hα
      (c • u)).1
  let D := costaBoundaryArclengthDerivative hHM ε hε hεnormal f
  let DC := costaBoundaryArclengthDerivativeCMap hHM ε hε hεnormal f hf
  have hfc_eq : fc = c • f := by
    dsimp [fc, f]
    exact map_smul (costaWeightedSourceBoundaryRobinContinuousOperator
      hHM ε hε hεnormal α) c u
  have hDC_smul :
      costaBoundaryArclengthDerivativeCMap hHM ε hε hεnormal fc hfc =
        c • DC := by
    ext q
    change costaBoundaryArclengthDerivative hHM ε hε hεnormal fc q =
      c * costaBoundaryArclengthDerivative hHM ε hε hεnormal f q
    rw [hfc_eq]
    change scalarFieldDerivative
      (costaBoundaryCanonicalTangent hHM ε hε hεnormal)
      (c • f) q = c * scalarFieldDerivative
        (costaBoundaryCanonicalTangent hHM ε hε hεnormal) f q
    change scalarFieldDerivative
      (costaBoundaryCanonicalTangent hHM ε hε hεnormal)
      (fun p => c * f p) q = c * scalarFieldDerivative
        (costaBoundaryCanonicalTangent hHM ε hε hεnormal) f q
    exact scalarFieldDerivative_const_mul_rule
      (costaBoundaryCanonicalTangent hHM ε hε hεnormal) c f q
      ((hf q).mdifferentiableAt (by simp))
  have hD_smul :
      costaBoundaryArclengthDerivative hHM ε hε hεnormal fc = c • D := by
    funext q
    have h := congrArg (fun g : C(CostaPhysicalHoleBoundary ε, ℝ) => g q)
      hDC_smul
    exact h
  have hDholder : MemHolder α D := by
    change MemHolder α (costaBoundaryArclengthDerivative hHM ε hε
      (hεop.trans_le (costaWeightedRobinOperatorRadius_le hHM)) f)
    dsimp [f]
    exact (costaWeightedRobinOperator_function_class hHM ε hε hεop α hα u).2
  have hDholder_smul :
      nnHolderNorm α (costaBoundaryArclengthDerivative hHM ε hε
        hεnormal fc) = ‖c‖₊ * nnHolderNorm α D := by
    rw [hD_smul]
    exact hDholder.nnHolderNorm_smul c
  change ‖fc‖ + ε *
      ‖costaBoundaryArclengthDerivativeCMap hHM ε hε hεnormal fc hfc‖ +
      ε ^ (1 + (α : ℝ)) *
        (nnHolderNorm α
          (costaBoundaryArclengthDerivative hHM ε hε hεnormal fc) : ℝ) =
    |c| * (‖f‖ + ε * ‖DC‖ + ε ^ (1 + (α : ℝ)) *
      (nnHolderNorm α D : ℝ))
  have hnormf : ‖fc‖ = |c| * ‖f‖ := by
    rw [hfc_eq]
    simp [norm_smul, Real.norm_eq_abs]
  rw [hnormf, hDC_smul, hDholder_smul]
  simp only [norm_smul, Real.norm_eq_abs, NNReal.coe_mul]
  simp only [coe_nnnorm, Real.norm_eq_abs]
  ring

/-- The intrinsic actual Robin `Z` datum vanishes on the zero source. -/
theorem costaActualGTArticleRobinZData_zero
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεop : ε < costaWeightedRobinOperatorRadius hHM)
    (α : ℝ≥0) (hα : α ≤ 1) :
    costaActualGTArticleRobinZData hHM ε hε hεop α hα 0 = 0 := by
  let hεnormal := hεop.trans_le (costaWeightedRobinOperatorRadius_le hHM)
  let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let f : C(CostaPhysicalHoleBoundary ε, ℝ) :=
    costaWeightedSourceBoundaryRobinContinuousOperator hHM ε hε hεnormal α 0
  let hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f := by
    change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1
      (costaWeightedSourceBoundaryRobinReading hHM ε hε hεatlas α 0)
    exact (costaWeightedRobinOperator_function_class hHM ε hε hεop α hα 0).1
  have hfzero : f = 0 := by
    dsimp [f]
    exact map_zero (costaWeightedSourceBoundaryRobinContinuousOperator
      hHM ε hε hεnormal α)
  have hDzero :
      costaBoundaryArclengthDerivative hHM ε hε hεnormal f = 0 := by
    rw [hfzero]
    funext q
    simp [costaBoundaryArclengthDerivative, scalarFieldDerivative,
      zero_apply]
  have hDCzero :
      costaBoundaryArclengthDerivativeCMap hHM ε hε hεnormal f hf = 0 := by
    ext q
    change costaBoundaryArclengthDerivative hHM ε hε hεnormal f q = 0
    exact congrFun hDzero q
  change ‖f‖ + ε *
      ‖costaBoundaryArclengthDerivativeCMap hHM ε hε hεnormal f hf‖ +
      ε ^ (1 + (α : ℝ)) *
      (nnHolderNorm α
          (costaBoundaryArclengthDerivative hHM ε hε hεnormal f) : ℝ) = 0
  have hnormf : ‖f‖ = 0 := by rw [hfzero]; simp
  rw [hDCzero, hDzero, hnormf]
  simp

/-- Nonnegativity of the intrinsic actual Robin `Z` datum. -/
theorem costaActualGTArticleRobinZData_nonneg
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεop : ε < costaWeightedRobinOperatorRadius hHM)
    (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    0 ≤ costaActualGTArticleRobinZData hHM ε hε hεop α hα u := by
  dsimp [costaActualGTArticleRobinZData]
  positivity

/-- The exact article residual on the equivariant contradiction carrier,
using the intrinsic physical Robin `Z` norm rather than a chart-target norm. -/
def costaUniformIntrinsicArticleResidual
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : α ≤ 1)
    (e : CostaSmallParameter (costaUniformSequenceCutoff hHM))
    (u : CostaUniformSequenceSource hHM α e) : ℝ :=
  let hεvalue := (costaUniformSequenceParameter_lt_boundaryRadius hHM e).trans_le
    (costaWeightedHoleBoundaryRadius_le_value hHM)
  let hεop := (costaUniformSequenceParameter_lt_boundaryRadius hHM e).trans_le
    (costaWeightedHoleBoundaryRadius_le_Robin hHM)
  ‖costaWeightedHoleJacobi hHM e.val e.property.1 hεvalue α hα u.val‖ +
    costaActualGTArticleRobinZData hHM e.val e.property.1 hεop α hα u.val

lemma costaUniformIntrinsicArticleResidual_zero
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : α ≤ 1)
    (e : CostaSmallParameter (costaUniformSequenceCutoff hHM)) :
    costaUniformIntrinsicArticleResidual hHM α hα e 0 = 0 := by
  simp [costaUniformIntrinsicArticleResidual,
    costaActualGTArticleRobinZData_zero]

lemma costaUniformIntrinsicArticleResidual_smul
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : α ≤ 1)
    (e : CostaSmallParameter (costaUniformSequenceCutoff hHM))
    (c : ℝ) (u : CostaUniformSequenceSource hHM α e) :
    costaUniformIntrinsicArticleResidual hHM α hα e (c • u) =
      |c| * costaUniformIntrinsicArticleResidual hHM α hα e u := by
  simp only [costaUniformIntrinsicArticleResidual, Submodule.coe_smul,
    map_smul, norm_smul, Real.norm_eq_abs,
    costaActualGTArticleRobinZData_smul]
  ring

lemma costaUniformIntrinsicArticleResidual_nonneg
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : α ≤ 1)
    (e : CostaSmallParameter (costaUniformSequenceCutoff hHM))
    (u : CostaUniformSequenceSource hHM α e) :
    0 ≤ costaUniformIntrinsicArticleResidual hHM α hα e u := by
  apply add_nonneg (norm_nonneg _)
  exact costaActualGTArticleRobinZData_nonneg hHM e.val e.property.1
    ((costaUniformSequenceParameter_lt_boundaryRadius hHM e).trans_le
      (costaWeightedHoleBoundaryRadius_le_Robin hHM)) α hα u.val

/-- Vanishing of the intrinsic article `Z` datum implies vanishing of the
continuous physical Robin residual along a varying family of holes. -/
theorem costaWeightedRobinContinuousOperator_tendsto_zero_of_actual_Z
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hεop : ∀ n, ε n < costaWeightedRobinOperatorRadius hHM)
    (α : ℝ≥0) (hα : α ≤ 1)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hZ : Tendsto
      (fun n => costaActualGTArticleRobinZData hHM (ε n) (hε n)
        (hεop n) α hα (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => ‖costaWeightedSourceBoundaryRobinContinuousOperator hHM
      (ε n) (hε n)
      ((hεop n).trans_le (costaWeightedRobinOperatorRadius_le hHM)) α
      (u n)‖) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => norm_nonneg _)
    (fun n => costaActualGTArticleRobinZData_controls_continuous_norm
      hHM (ε n) (hε n) (hεop n) α hα (u n)) hZ

end SteklovLean.Costa
