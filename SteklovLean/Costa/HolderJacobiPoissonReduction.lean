module

public import SteklovLean.Costa.BoundedHolderJacobiInverse
public import SteklovLean.Costa.CompactHolderJacobi
public import SteklovLean.Costa.HolderPoissonFourier

@[expose] public section

/-! The actual Holder Jacobi solution satisfies a Poisson equation with full
Holder right-hand side. No Schauder regularity is supplied as a hypothesis. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory
open scoped NNReal

lemma costaHolderPotentialMultiplication_toHaarL2 (α : ℝ≥0) (hα : α ≤ 1)
    (f : CostaCompactHolderTarget α) :
    costaHolderTargetToHaarL2 α (costaHolderPotentialMultiplication α hα f) =
      costaHaarPotentialMultiplication (costaHolderTargetToHaarL2 α f) := by
  apply Lp.ext
  filter_upwards [costaContinuousToHaarL2_coeFn
      (costaHolderTargetToContinuous α (costaHolderPotentialMultiplication α hα f)),
    costaHaarPotentialMultiplication_ae (costaHolderTargetToHaarL2 α f),
    costaContinuousToHaarL2_coeFn (costaHolderTargetToContinuous α f)] with q hM hV hf
  change costaHolderTargetToHaarL2 α (costaHolderPotentialMultiplication α hα f) q = _
  change costaHolderTargetToHaarL2 α (costaHolderPotentialMultiplication α hα f) q =
    costaHolderTargetToContinuous α (costaHolderPotentialMultiplication α hα f) q at hM
  change costaHolderTargetToHaarL2 α f q = costaHolderTargetToContinuous α f q at hf
  rw [hM, hV, hf]
  rfl

def costaHolderJacobiPoissonRightHandSide (hN : CostaNoEquivariantKernel)
    (α : ℝ≥0) (hα : α < 1) : CostaCompactHolderTarget α →L[ℝ] CostaCompactHolderTarget α :=
  ContinuousLinearMap.id ℝ _ -
    (costaHolderPotentialMultiplication α hα.le).comp (costaHolderJacobiInverseZeroOrder hN α hα)


lemma costaHolderJacobiPoissonRightHandSide_toHaarL2 (hN : CostaNoEquivariantKernel)
    (α : ℝ≥0) (hα : α < 1) (f : CostaCompactHolderTarget α) :
    costaHolderTargetToHaarL2 α (costaHolderJacobiPoissonRightHandSide hN α hα f) =
      costaHolderTargetToHaarL2 α f -
        costaHaarPotentialMultiplication
          (costaHolderTargetToHaarL2 α (costaHolderJacobiInverseZeroOrder hN α hα f)) := by
  change costaHolderTargetToHaarL2 α
    (f - costaHolderPotentialMultiplication α hα.le (costaHolderJacobiInverseZeroOrder hN α hα f)) = _
  rw [(costaHolderTargetToHaarL2 α).map_sub, costaHolderPotentialMultiplication_toHaarL2]

lemma costaHolderJacobiPoisson_closed_graph (hN : CostaNoEquivariantKernel)
    (α : ℝ≥0) (hα : α < 1) (f : CostaCompactHolderTarget α)
    (hf : ∀ e : costaArticleSymmetryGroup, ∀ q,
      costaHolderTargetToContinuous α f (costaArticleFullTorusAction e q) =
        costaArticleCharacter e * costaHolderTargetToContinuous α f q) :
    (costaHolderTargetToHaarL2 α (costaHolderJacobiInverseZeroOrder hN α hα f),
      costaHolderTargetToHaarL2 α (costaHolderJacobiPoissonRightHandSide hN α hα f)) ∈
        costaHaarLaplacianClosedRealization.graph := by
  apply (costaHaarJacobiClosed_graph_add_potential_iff _ _).mp
  have he : costaHolderTargetToHaarL2 α (costaHolderJacobiPoissonRightHandSide hN α hα f) +
      costaHaarPotentialMultiplication
        (costaHolderTargetToHaarL2 α (costaHolderJacobiInverseZeroOrder hN α hα f)) =
      costaHolderTargetToHaarL2 α f := by
    rw [costaHolderJacobiPoissonRightHandSide_toHaarL2, sub_add_cancel]
  have hJ := costaHolderContinuousJacobiInverse_solves hN α f hf
  exact (congrArg (fun t : CostaTorusHaarL2 ↦
    (costaHolderTargetToHaarL2 α (costaHolderJacobiInverseZeroOrder hN α hα f), t) ∈
      costaHaarJacobiClosedRealization.graph) he).mpr hJ

lemma costaHolderJacobiPoissonRightHandSide_integral_zero (hN : CostaNoEquivariantKernel)
    (α : ℝ≥0) (hα : α < 1) (f : CostaCompactHolderTarget α)
    (hf : ∀ e : costaArticleSymmetryGroup, ∀ q,
      costaHolderTargetToContinuous α f (costaArticleFullTorusAction e q) =
        costaArticleCharacter e * costaHolderTargetToContinuous α f q) :
    ∫ q, costaHolderTargetToContinuous α (costaHolderJacobiPoissonRightHandSide hN α hα f) q
      ∂costaTorusHaarProbability = 0 :=
  costaHolderPoisson_integral_zero α _ (costaHolderJacobiPoisson_closed_graph hN α hα f hf)

end SteklovLean.Costa
