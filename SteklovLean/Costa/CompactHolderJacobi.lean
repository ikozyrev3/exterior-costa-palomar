module

public import SteklovLean.Costa.ClosedKernelC2Regularity
public import SteklovLean.Costa.CompactHolderLaplacian
public import SteklovLean.Costa.CompactHolderMultiplication
public import SteklovLean.Costa.CompactPotentialHolder

@[expose] public section

/-! The actual Costa Jacobi differential operator on the full Holder carriers. -/
noncomputable section
namespace SteklovLean.Costa
open scoped NNReal

def costaHolderPotentialMultiplication (α : ℝ≥0) (hα : α ≤ 1) :
    CostaCompactHolderTarget α →L[ℝ] CostaCompactHolderTarget α :=
  compactHolderScalarMulCLM α (costaCompactifiedPotentialHolder α hα)

lemma costaHolderPotentialMultiplication_apply (α : ℝ≥0) (hα : α ≤ 1)
    (f : CostaCompactHolderTarget α) (q : CostaParameterTorus) :
    costaHolderTargetToContinuous α (costaHolderPotentialMultiplication α hα f) q =
      costaCompactifiedPotential q * costaHolderTargetToContinuous α f q := rfl

def costaHolderJacobi (α : ℝ≥0) (hα : α ≤ 1) :
    CostaCompactHolderSource α →L[ℝ] CostaCompactHolderTarget α :=
  costaHolderLaplacian α +
    (costaHolderPotentialMultiplication α hα).comp (costaHolderSourceFunctionCLM α hα)

lemma costaHolderJacobi_actual (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaCompactHolderSource α) (q : CostaParameterTorus) :
    costaHolderTargetToContinuous α (costaHolderJacobi α hα u) q =
      costaCompactJacobiOperator (costaHolderSourceToCompactC2 α u) q := by
  change costaHolderTargetToContinuous α (costaHolderLaplacian α u) q +
    costaCompactifiedPotential q * u.val.1 q =
      costaCompactScalarLaplacian (costaHolderSourceToCompactC2 α u) q +
        costaCompactifiedPotential q * u.val.1 q
  exact congrArg (fun t ↦ t + costaCompactifiedPotential q * u.val.1 q)
    (costaHolderLaplacian_actual α u q)


lemma costaHolderJacobi_HaarL2 (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaCompactHolderSource α) :
    costaHolderTargetToHaarL2 α (costaHolderJacobi α hα u) =
      costaCompactJacobiHaarL2Operator (costaHolderSourceToCompactC2 α u) := by
  apply congrArg costaContinuousToHaarL2
  apply ContinuousMap.ext
  intro q
  exact costaHolderJacobi_actual α hα u q

lemma costaHolderJacobi_closed_graph (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaCompactHolderSource α) :
    (costaHolderSourceToHaarL2 α u, costaHolderTargetToHaarL2 α (costaHolderJacobi α hα u)) ∈
      costaHaarJacobiClosedRealization.graph := by
  have he : (costaHolderSourceToHaarL2 α u,
      costaHolderTargetToHaarL2 α (costaHolderJacobi α hα u)) =
      (costaCompactC2ToHaarL2 (costaHolderSourceToCompactC2 α u),
        costaCompactJacobiHaarL2Operator (costaHolderSourceToCompactC2 α u)) :=
    Prod.ext (costaHolderSourceToHaarL2_compactC2 α u) (costaHolderJacobi_HaarL2 α hα u)
  exact he.symm ▸ costaHaarJacobiClosed_graph_contains_C2 (costaHolderSourceToCompactC2 α u)


end SteklovLean.Costa
