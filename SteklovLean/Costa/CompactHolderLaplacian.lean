module

public import SteklovLean.Costa.CompactHolderIntrinsic
public import SteklovLean.Costa.CompactHolderLinearMap
public import SteklovLean.Costa.HaarLaplacianRealization

@[expose] public section

/-! The actual flat compact Laplacian as a bounded map on the full Holder carriers. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 200000
namespace SteklovLean.Costa
open Complex InnerProductSpace Laplacian
open scoped NNReal

def costaFlatHessianTrace : (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).comp
    (ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) (1 : ℂ))) +
  ((ContinuousLinearMap.apply ℝ ℝ I).comp
    (ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) I))

lemma costaFlatHessianTrace_apply (H : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) :
    costaFlatHessianTrace H = H 1 1 + H I I := rfl

set_option backward.isDefEq.respectTransparency false in
local instance costaFlatHessianTraceNorm : Norm ((ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) →L[ℝ] ℝ) := by
  exact ContinuousLinearMap.hasOpNorm (𝕜 := ℝ) (𝕜₂ := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) (F := ℝ)


def costaHolderSourceHessian (α : ℝ≥0) :
    CostaCompactHolderSource α →L[ℝ]
      CompactHolderSpace (X := CostaParameterTorus) (F := ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) α :=
  ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).comp
    (compactHolderC2Graph (F := ℝ) α costaTorusProjection).subtypeL


def costaHolderLaplacian (α : ℝ≥0) :
    CostaCompactHolderSource α →L[ℝ] CostaCompactHolderTarget α :=
  (compactHolderPostCLM α costaFlatHessianTrace).comp (costaHolderSourceHessian α)


lemma costaCompactScalarLaplacian_eq_hessian_trace (u : costaCompactC2ScalarDomain)
    (q : CostaParameterTorus) :
    costaCompactScalarLaplacian u q = costaFlatHessianTrace (costaCompactC2Hessian u q) := by
  change laplacian (u.val ∘ costaTorusProjection) (Quotient.out q) = _
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply]
  rfl

lemma costaHolderLaplacian_actual (α : ℝ≥0) (u : CostaCompactHolderSource α)
    (q : CostaParameterTorus) :
    costaHolderTargetToContinuous α (costaHolderLaplacian α u) q =
      costaCompactScalarLaplacian (costaHolderSourceToCompactC2 α u) q := by
  have h := congrArg (fun H : C(CostaParameterTorus, ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) ↦
    costaFlatHessianTrace (H q)) (costaHolderSource_hessian α u)
  exact h.symm.trans (costaCompactScalarLaplacian_eq_hessian_trace
    (costaHolderSourceToCompactC2 α u) q).symm


lemma costaHolderLaplacian_HaarL2 (α : ℝ≥0) (u : CostaCompactHolderSource α) :
    costaHolderTargetToHaarL2 α (costaHolderLaplacian α u) =
      costaCompactLaplacianHaarL2Operator (costaHolderSourceToCompactC2 α u) := by
  apply congrArg costaContinuousToHaarL2
  apply ContinuousMap.ext
  intro q
  exact costaHolderLaplacian_actual α u q

lemma costaHolderLaplacian_closed_graph (α : ℝ≥0) (u : CostaCompactHolderSource α) :
    (costaHolderSourceToHaarL2 α u,
      costaHolderTargetToHaarL2 α (costaHolderLaplacian α u)) ∈
        costaHaarLaplacianClosedRealization.graph := by
  have he : (costaHolderSourceToHaarL2 α u,
      costaHolderTargetToHaarL2 α (costaHolderLaplacian α u)) =
      (costaCompactC2ToHaarL2 (costaHolderSourceToCompactC2 α u),
        costaCompactLaplacianHaarL2Operator (costaHolderSourceToCompactC2 α u)) :=
    Prod.ext (costaHolderSourceToHaarL2_compactC2 α u) (costaHolderLaplacian_HaarL2 α u)
  exact he.symm ▸ costaHaarLaplacianClosedRealization_graph_contains_C2
    (costaHolderSourceToCompactC2 α u)

end SteklovLean.Costa
