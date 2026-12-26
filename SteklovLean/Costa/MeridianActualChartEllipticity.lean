module

public import SteklovLean.Costa.FlowHeightEquation
public import SteklovLean.Costa.MeridianActualChartJets

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex
open scoped RealInnerProductSpace ContDiff NNReal
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000

/-- Rank-one variation of a scalar Hessian on the real GT plane. -/
def costaGTChartRankOne (ξ : CostaGTPlane →L[ℝ] ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℝ 2 ℝ).compContinuousLinearMap (fun _ => ξ)

@[simp] theorem costaGTChartRankOne_apply (ξ : CostaGTPlane →L[ℝ] ℝ) (x y : CostaGTPlane) :
    costaGTChartRankOne ξ ![x,y] = ξ x * ξ y := by
  simp [costaGTChartRankOne,ContinuousMultilinearMap.compContinuousLinearMap_apply]

/-- The actual height operator after reconstructing the physical jets from a
GT gradient, Hessian and the physical chart's inverse differential. -/
def costaGTChartHeightOperator (s : ℝ) (E : CostaGTPlane ≃L[ℝ] ℂ)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℂ)
    (F : ℂ × ℝ → Space) (p : ℂ × ℝ) (J : CostaGTPlane →L[ℝ] ℝ)
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ) : ℝ :=
  costaHeightOperator F p (costaGTPhysicalGradientFromJet s E J)
    (costaGTPhysicalHessianFromJet s E J H A)

theorem costaGTPhysicalHessianFromJet_rank_one (s : ℝ) (E : CostaGTPlane ≃L[ℝ] ℂ)
    (J : CostaGTPlane →L[ℝ] ℝ)
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℂ)
    (ξ : CostaGTPlane →L[ℝ] ℝ) :
    costaGTPhysicalHessianFromJet s E J (H + costaGTChartRankOne ξ) A =
      costaGTPhysicalHessianFromJet s E J H A +
        s • ((ξ.comp E.symm.toContinuousLinearMap).smulRight (ξ.comp E.symm.toContinuousLinearMap)) := by
  ext x y
  simp [costaGTPhysicalHessianFromJet_apply,ContinuousLinearMap.smulRight_apply]
  ring


end SteklovLean.Costa
