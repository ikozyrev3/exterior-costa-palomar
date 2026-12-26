module

public import SteklovLean.Costa.WeightedHoleLaplacian

@[expose] public section

/-! The actual full weighted-source Jacobi reading on the physical hole.
The weighted C0 estimate is uniform in epsilon. Full Holder target membership
of the lower-order term and a uniform inverse are separate obligations. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1600000
namespace SteklovLean.Costa
open Complex InnerProductSpace Laplacian
open scoped Topology NNReal
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
attribute [local instance] boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
attribute [local instance] weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

def costaWeightedSourceValueContinuousOperator
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) :
    CostaPhysicalHoleWeightedSource hHM ε hε α →L[ℝ] C(CostaPhysicalHoleCarrier ε, ℝ) :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((weightedOpenTwoJetFirst α (costaPhysicalHoleWeight hHM ε)).comp
      (CostaPhysicalHoleWeightedSource hHM ε hε α).subtypeL)

lemma costaWeightedSourceValueContinuousOperator_apply
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (q : CostaPhysicalHoleCarrier ε) :
    costaWeightedSourceValueContinuousOperator hHM ε hε α u q =
      localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1 q := rfl

def costaPhysicalHolePotential (ε : ℝ) : C(CostaPhysicalHoleCarrier ε, ℝ) :=
  ⟨fun q => costaCompactifiedPotential q.val, continuous_costaCompactifiedPotential.comp continuous_subtype_val⟩

lemma costaPhysicalHolePotential_norm_le (ε : ℝ) (q : CostaPhysicalHoleCarrier ε) :
    ‖costaPhysicalHolePotential ε q‖ ≤ costaCompactifiedPotentialSup :=
  (⟨costaCompactifiedPotential, continuous_costaCompactifiedPotential⟩ :
    C(CostaParameterTorus, ℝ)).norm_coe_le_norm q.val


def costaWeightedHoleJacobiContinuousOperator
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) :
    CostaPhysicalHoleWeightedSource hHM ε hε α →L[ℝ] C(CostaPhysicalHoleCarrier ε, ℝ) :=
  (costaPhysicalHoleHolderTargetToContinuous hHM ε hε α).comp (costaWeightedHoleLaplacian hHM ε hε α) +
    (localWeightedHolderScalarMultiplier (costaPhysicalHolePotential ε)).comp
      (costaWeightedSourceValueContinuousOperator hHM ε hε α)

lemma costaWeightedHoleJacobiContinuousOperator_apply
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (q : CostaPhysicalHoleCarrier ε) :
    costaWeightedHoleJacobiContinuousOperator hHM ε hε α u q =
      costaPhysicalHoleHolderTargetToContinuous hHM ε hε α (costaWeightedHoleLaplacian hHM ε hε α u) q +
        costaPhysicalHolePotential ε q * costaWeightedSourceValueContinuousOperator hHM ε hε α u q := rfl

lemma costaWeightedHoleJacobiContinuousOperator_actual
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (z : costaPhysicalHoleInteriorLift ε) :
    let f := openLiftReading (costaPhysicalHoleInteriorLift ε) (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
    costaWeightedHoleJacobiContinuousOperator hHM ε hε α u (costaPhysicalHoleInteriorReading ε z) =
      laplacian f z.val + costaCompactifiedPotential (costaTorusProjection z.val) * f z.val := by
  dsimp only
  rw [costaWeightedHoleJacobiContinuousOperator_apply, costaWeightedHoleLaplacian_actual]
  rw [openLiftReading_mem _ _ _ z]
  rfl

lemma costaWeightedHoleJacobiContinuousOperator_actual_geometric
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (z : costaPhysicalHoleInteriorLift ε)
    (hz : costaTorusProjection z.val ∈ costaRegularTorusDomain) :
    let f := openLiftReading (costaPhysicalHoleInteriorLift ε) (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
    costaWeightedHoleJacobiContinuousOperator hHM ε hε α u (costaPhysicalHoleInteriorReading ε z) =
      laplacian f z.val +
        (costaConformalMetricFactor ⟨costaTorusProjection z.val, hz⟩ *
          costaSquaredSecondFundamentalForm ⟨costaTorusProjection z.val, hz⟩) * f z.val := by
  rw [costaWeightedHoleJacobiContinuousOperator_actual,
    costaCompactifiedPotential_eq_geometric ⟨costaTorusProjection z.val, hz⟩]


end SteklovLean.Costa
