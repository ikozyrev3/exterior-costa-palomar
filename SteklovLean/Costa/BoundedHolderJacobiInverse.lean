module

public import SteklovLean.Costa.FourierHolderRepresentative

@[expose] public section

/-! Closed-graph boundedness of the actual C0 Holder inverse. No C2 Holder
regularity or Schauder conclusion is assumed here. -/
noncomputable section
namespace SteklovLean.Costa
open scoped NNReal

def costaInvariantHolderJacobiInverseLinear (hN : CostaNoEquivariantKernel)
    (α : ℝ≥0) (hα : α < 1) : CostaTorusHaarL2 →ₗ[ℝ] CostaCompactHolderTarget α where
  toFun f := compactHolderOfMemHolder α (costaInvariantContinuousJacobiInverse hN f)
    (costaInvariantContinuousJacobiInverse_memHolder hN α hα f)
  map_add' f g := by
    apply compactHolderToContinuous_injective α
    exact (costaInvariantContinuousJacobiInverse hN).map_add f g
  map_smul' c f := by
    apply compactHolderToContinuous_injective α
    exact (costaInvariantContinuousJacobiInverse hN).map_smul c f


lemma costaInvariantHolderJacobiInverseLinear_graph_closed (hN : CostaNoEquivariantKernel)
    (α : ℝ≥0) (hα : α < 1) :
    IsClosed ((costaInvariantHolderJacobiInverseLinear hN α hα).graph :
      Set (CostaTorusHaarL2 × CostaCompactHolderTarget α)) := by
  have he : ((costaInvariantHolderJacobiInverseLinear hN α hα).graph :
      Set (CostaTorusHaarL2 × CostaCompactHolderTarget α)) =
      {p | costaHolderTargetToContinuous α p.2 = costaInvariantContinuousJacobiInverse hN p.1} := by
    ext p
    change p.2 = costaInvariantHolderJacobiInverseLinear hN α hα p.1 ↔
      costaHolderTargetToContinuous α p.2 = costaInvariantContinuousJacobiInverse hN p.1
    constructor
    · intro h
      exact congrArg (costaHolderTargetToContinuous α) h
    · intro h
      exact (compactHolderToContinuous_injective α) h
  rw [he]
  exact isClosed_eq
    ((costaHolderTargetToContinuous α).continuous.comp continuous_snd)
    ((costaInvariantContinuousJacobiInverse hN).continuous.comp continuous_fst)

def costaInvariantHolderJacobiInverse (hN : CostaNoEquivariantKernel)
    (α : ℝ≥0) (hα : α < 1) : CostaTorusHaarL2 →L[ℝ] CostaCompactHolderTarget α :=
  ContinuousLinearMap.ofIsClosedGraph (costaInvariantHolderJacobiInverseLinear_graph_closed hN α hα)


def costaHolderJacobiInverseZeroOrder (hN : CostaNoEquivariantKernel)
    (α : ℝ≥0) (hα : α < 1) : CostaCompactHolderTarget α →L[ℝ] CostaCompactHolderTarget α :=
  (costaInvariantHolderJacobiInverse hN α hα).comp (costaHolderTargetToHaarL2 α)


end SteklovLean.Costa
