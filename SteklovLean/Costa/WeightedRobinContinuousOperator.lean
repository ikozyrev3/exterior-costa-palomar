module

public import SteklovLean.Costa.WeightedRobinRegularity

@[expose] public section

/-! The actual full-source Robin reading as a continuous linear operator to
continuous functions on the true physical boundary. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
namespace SteklovLean.Costa
open Manifold
open scoped Topology ContDiff Manifold NNReal

local instance robinTraceCovectorNormedAddCommGroup : NormedAddCommGroup (ℂ →L[ℝ] ℝ) := inferInstance
local instance robinTraceCovectorNormedSpace : NormedSpace ℝ (ℂ →L[ℝ] ℝ) := inferInstance

section FixedEvaluation
variable {M E F : Type*} [TopologicalSpace M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

local instance fixedEvaluationOperatorNormedAddCommGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance fixedEvaluationOperatorNormedSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance

def continuousCovectorApplyFixed (v : C(M, E)) : C(M, E →L[ℝ] F) →L[ℝ] C(M, F) :=
  LinearMap.mkContinuous {
    toFun := fun f : C(M, E →L[ℝ] F) => (⟨fun q => f q (v q), f.continuous.clm_apply v.continuous⟩ : C(M, F))
    map_add' := by intro f g; ext q; rfl
    map_smul' := by intro a f; ext q; rfl }
    ‖v‖ (by
      intro f
      apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg v) (norm_nonneg f))).mpr
      intro q
      exact ((f q).le_opNorm (v q)).trans
        ((mul_le_mul (f.norm_coe_le_norm q) (v.norm_coe_le_norm q) (norm_nonneg _) (norm_nonneg _)).trans_eq
          (mul_comm _ _)))

end FixedEvaluation

def costaWeightedSourceBoundaryGradientTrace
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) :
    CostaPhysicalHoleWeightedSource hHM ε hε α →L[ℝ] C(CostaPhysicalHoleBoundary ε, ℂ →L[ℝ] ℝ) :=
  (ContinuousMap.compCLM (R := ℝ) (ℂ →L[ℝ] ℝ)
    ⟨costaPhysicalBoundaryToHole ε, costaPhysicalBoundaryToHole_continuous ε⟩).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp
      ((weightedOpenTwoJetFirst α (costaPhysicalHoleWeight hHM ε)).comp
        (CostaPhysicalHoleWeightedSource hHM ε hε α).subtypeL))

def costaWeightedSourceBoundaryRobinContinuousOperator
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0) :
    CostaPhysicalHoleWeightedSource hHM ε hε α →L[ℝ] C(CostaPhysicalHoleBoundary ε, ℝ) := by
  let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let N : C(CostaPhysicalHoleBoundary ε, ℂ) := ⟨costaBoundaryFlatOutwardNormal ε,
    (contMDiff_costaBoundaryFlatOutwardNormal hHM ε hε hεnormal).continuous⟩
  let m : C(CostaPhysicalHoleBoundary ε, ℝ) := ⟨costaBoundaryConormalScale hHM ε hεatlas,
    (contMDiff_costaBoundaryConormalScale hHM ε hε hεatlas).continuous⟩
  exact ((ContinuousLinearMap.mul ℝ C(CostaPhysicalHoleBoundary ε, ℝ) m).comp
    ((continuousCovectorApplyFixed N).comp (costaWeightedSourceBoundaryGradientTrace hHM ε hε α))) +
    ε⁻¹ • costaWeightedSourceBoundaryValueTrace hHM ε hε α

lemma costaWeightedSourceBoundaryRobinContinuousOperator_apply
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (q : CostaPhysicalHoleBoundary ε) :
    costaWeightedSourceBoundaryRobinContinuousOperator hHM ε hε hεnormal α u q =
      costaWeightedSourceBoundaryRobinReading hHM ε hε
        (hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)) α u q := rfl

end SteklovLean.Costa
