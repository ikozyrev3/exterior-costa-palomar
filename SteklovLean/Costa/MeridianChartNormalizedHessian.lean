module

public import SteklovLean.Costa.MeridianChartNormalizedLower

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set
open scoped ContDiff

/-- The full physical Hessian, including chart acceleration, in the
scale-free inverse-chart variables used by the meridian estimates. -/
theorem costaGTPhysicalHessianFromJet_normalized
    (s ρ : ℝ) (hs : s ≠ 0) (E : CostaGTPlane ≃L[ℝ] ℂ)
    (J : CostaGTPlane →L[ℝ] ℝ)
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℂ) :
    (s*ρ^2) • costaGTPhysicalHessianFromJet s E J H A =
      costaGTFin2HessianCurry (H.compContinuousLinearMap
        (fun _ => (s*ρ) • E.symm.toContinuousLinearMap)) -
      costaGTNormalizedAccelerationHessian ((s*ρ) • E.symm.toContinuousLinearMap)
        (s⁻¹ • A) (costaGTPhysicalGradientFromJet s E J) := by
  have hz := costaGTNormalizedAccelerationHessian_eq_physical s ρ hs E J A
  ext x y
  have hzxy := congrArg (fun f : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => f x y) hz
  simp only [smul_apply, sub_apply, costaGTPhysicalHessianFromJet_apply,
    zero_apply, mul_zero, zero_sub, neg_apply, smul_eq_mul] at hzxy ⊢
  have hargs : (![ (s*ρ) • E.symm x, (s*ρ) • E.symm y] : Fin 2 → CostaGTPlane) =
      fun i => (s*ρ) • (![E.symm x,E.symm y] : Fin 2 → CostaGTPlane) i := by
    funext i
    fin_cases i <;> rfl
  simp only [costaGTFin2HessianCurry_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, smul_apply,
    ContinuousLinearEquiv.coe_coe]
  rw [show (fun i : Fin 2 => (s * ρ) • E.symm (![x,y] i)) =
    ![(s*ρ) • E.symm x,(s*ρ) • E.symm y] by funext i; fin_cases i <;> rfl]
  rw [hargs,H.map_smul_univ]
  simp only [Fin.prod_const,smul_eq_mul]
  nlinarith only [hzxy]

/-- Pointwise scale-free bound separating the flat Hessian and the
geometric acceleration correction. -/
theorem costaGTPhysicalHessianFromJet_normalized_norm_le
    (s ρ : ℝ) (hs : s ≠ 0) (E : CostaGTPlane ≃L[ℝ] ℂ)
    (J : CostaGTPlane →L[ℝ] ℝ)
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℂ) :
    ‖(s*ρ^2) • costaGTPhysicalHessianFromJet s E J H A‖ ≤
      ‖H‖ * ‖(s*ρ) • E.symm.toContinuousLinearMap‖^2 +
      ‖costaGTNormalizedAccelerationHessian ((s*ρ) • E.symm.toContinuousLinearMap)
        (s⁻¹ • A) (costaGTPhysicalGradientFromJet s E J)‖ := by
  rw [costaGTPhysicalHessianFromJet_normalized s ρ hs E J H A]
  have h := H.norm_compContinuousLinearMap_le
    (fun _ => (s*ρ) • E.symm.toContinuousLinearMap)
  simp only [Fin.prod_univ_two] at h
  have hc : ‖costaGTFin2HessianCurry (H.compContinuousLinearMap
      (fun _ => (s*ρ) • E.symm.toContinuousLinearMap))‖ ≤
      ‖H‖ * ‖(s*ρ) • E.symm.toContinuousLinearMap‖^2 := by
    simpa only [costaGTFin2HessianCurry, ContinuousMultilinearMap.curryRight_norm,
      ContinuousMultilinearMap.curry0_norm, pow_two] using h
  exact (norm_sub_le
    (costaGTFin2HessianCurry (H.compContinuousLinearMap
      (fun _ => (s*ρ) • E.symm.toContinuousLinearMap)))
    (costaGTNormalizedAccelerationHessian ((s*ρ) • E.symm.toContinuousLinearMap)
      (s⁻¹ • A) (costaGTPhysicalGradientFromJet s E J))).trans (add_le_add hc le_rfl)


end SteklovLean.Costa
