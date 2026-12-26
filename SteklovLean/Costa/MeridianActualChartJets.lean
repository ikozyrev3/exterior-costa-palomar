module

public import SteklovLean.Costa.ActualGTUniformReconstructedHessian

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set
open scoped ContDiff

/-- The physical gradient reconstructed from a chart gradient and the inverse
of the actual physical chart differential. -/
def costaGTPhysicalGradientFromJet (s : ℝ) (E : CostaGTPlane ≃L[ℝ] ℂ)
    (J : CostaGTPlane →L[ℝ] ℝ) : ℂ →L[ℝ] ℝ :=
  s • J.comp E.symm.toContinuousLinearMap

/-- The physical Hessian reconstructed from the chart Hessian, with the
nonlinear chart-acceleration correction retained exactly. -/
def costaGTPhysicalHessianFromJet (s : ℝ) (E : CostaGTPlane ≃L[ℝ] ℂ)
    (J : CostaGTPlane →L[ℝ] ℝ)
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℂ) :
    ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  let B := E.symm.toContinuousLinearMap
  costaGTFin2HessianCurry
    (s • H.compContinuousLinearMap (fun _ => B) -
      (costaGTPhysicalGradientFromJet s E J).compContinuousMultilinearMap
        (A.compContinuousLinearMap (fun _ => B)))

@[simp] theorem costaGTPhysicalGradientFromJet_apply (s : ℝ) (E : CostaGTPlane ≃L[ℝ] ℂ)
    (J : CostaGTPlane →L[ℝ] ℝ) (z : ℂ) :
    costaGTPhysicalGradientFromJet s E J z = s * J (E.symm z) := by
  simp [costaGTPhysicalGradientFromJet]

@[simp] theorem costaGTPhysicalHessianFromJet_apply (s : ℝ) (E : CostaGTPlane ≃L[ℝ] ℂ)
    (J : CostaGTPlane →L[ℝ] ℝ)
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℂ) (x y : ℂ) :
    costaGTPhysicalHessianFromJet s E J H A x y =
      s * H ![E.symm x,E.symm y] -
        costaGTPhysicalGradientFromJet s E J (A ![E.symm x,E.symm y]) := by
  have hv : (fun i : Fin 2 => E.symm (![x,y] i)) = ![E.symm x,E.symm y] := by
    funext i
    fin_cases i <;> rfl
  simp [costaGTPhysicalHessianFromJet,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe,hv]

end SteklovLean.Costa
