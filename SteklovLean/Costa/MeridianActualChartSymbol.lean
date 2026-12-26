module

public import SteklovLean.Costa.MeridianActualChartEllipticity

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex
open scoped RealInnerProductSpace ContDiff
set_option maxHeartbeats 4000000

/-- Exact principal symbol of the nonlinear GT chart operator. The inverse
physical-chart differential and the source normalization are explicit. -/
theorem costaGTChartHeightOperator_symbol_formula
    (s : ℝ) (E : CostaGTPlane ≃L[ℝ] ℂ)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℂ)
    (F : ℂ × ℝ → Space) (p : ℂ × ℝ)
    (J : CostaGTPlane →L[ℝ] ℝ)
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ)
    (ξ : CostaGTPlane →L[ℝ] ℝ) :
    let ζ := ξ.comp E.symm.toContinuousLinearMap
    let l := costaGTPhysicalGradientFromJet s E J
    let T := fderiv ℝ F p
    costaGTChartHeightOperator s E A F p J (H + costaGTChartRankOne ξ) -
      costaGTChartHeightOperator s E A F p J H =
      s * ‖ζ 1 • T (flowJetTangent l I) - ζ I • T (flowJetTangent l 1)‖ ^ 2 := by
  intro ζ l T
  have hidentity : costaHeightPrincipal T l (ζ.smulRight ζ) =
      ‖ζ 1 • T (flowJetTangent l I) - ζ I • T (flowJetTangent l 1)‖ ^ 2 := by
    unfold costaHeightPrincipal
    rw [← real_inner_self_eq_norm_sq]
    simp only [ContinuousLinearMap.smulRight_apply,smul_apply,smul_eq_mul,
      real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right]
    rw [real_inner_comm (T (flowJetTangent l 1)) (T (flowJetTangent l I))]
    ring
  have hchange : costaGTChartHeightOperator s E A F p J (H + costaGTChartRankOne ξ) -
      costaGTChartHeightOperator s E A F p J H =
        s * costaHeightPrincipal T l (ζ.smulRight ζ) := by
    unfold costaGTChartHeightOperator costaHeightOperator
    rw [costaGTPhysicalHessianFromJet_rank_one]
    simp only [costaHeightPrincipal,add_apply,smul_apply,smul_eq_mul]
    ring
  exact hchange.trans (congrArg (fun x : ℝ => s*x) hidentity)

/-- The two ambient vectors whose Gram matrix is the principal coefficient
matrix of the exact nonlinear operator in GT coordinates. -/
def costaGTChartSymbolFrame (E : CostaGTPlane ≃L[ℝ] ℂ)
    (T : (ℂ × ℝ) →L[ℝ] Space) (l : ℂ →L[ℝ] ℝ) : Space × Space :=
  let a := E.symm (1 : ℂ)
  let b := E.symm I
  let X := T (flowJetTangent l I)
  let Y := T (flowJetTangent l 1)
  (a.1 • X - b.1 • Y, a.2 • X - b.2 • Y)

/-- Explicit Gram-matrix expression for the transformed principal symbol.
It retains the exact source scale and physical inverse chart differential. -/
theorem costaGTChartHeightOperator_symbol_gram
    (s : ℝ) (E : CostaGTPlane ≃L[ℝ] ℂ)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℂ)
    (F : ℂ × ℝ → Space) (p : ℂ × ℝ)
    (J : CostaGTPlane →L[ℝ] ℝ)
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ)
    (ξ : CostaGTPlane →L[ℝ] ℝ) :
    let P := costaGTChartSymbolFrame E (fderiv ℝ F p) (costaGTPhysicalGradientFromJet s E J)
    let x := ξ (1,0)
    let y := ξ (0,1)
    costaGTChartHeightOperator s E A F p J (H + costaGTChartRankOne ξ) -
      costaGTChartHeightOperator s E A F p J H =
      s * (inner ℝ P.1 P.1 * x^2 + 2 * inner ℝ P.1 P.2 * x*y + inner ℝ P.2 P.2 * y^2) := by
  intro P x y
  let l := costaGTPhysicalGradientFromJet s E J
  let T := fderiv ℝ F p
  let u := E.symm (1 : ℂ)
  let v := E.symm I
  let X := T (flowJetTangent l I)
  let Y := T (flowJetTangent l 1)
  have hξ (q : CostaGTPlane) : ξ q = q.1 * x + q.2 * y := by
    have hq : q = q.1 • (1,0) + q.2 • (0,1) := by ext <;> simp
    calc
      ξ q = ξ (q.1 • (1,0) + q.2 • (0,1)) := congrArg ξ hq
      _ = q.1 * x + q.2 * y := by rw [map_add,map_smul,map_smul]; rfl
  have hvector : (ξ.comp E.symm.toContinuousLinearMap) 1 • X -
      (ξ.comp E.symm.toContinuousLinearMap) I • Y = x • P.1 + y • P.2 := by
    change ξ u • X - ξ v • Y = _
    rw [hξ u,hξ v]
    dsimp [P,costaGTChartSymbolFrame,u,v,X,Y,l,T]
    module
  have hsquare : ‖x • P.1 + y • P.2‖ ^ 2 =
      inner ℝ P.1 P.1 * x^2 + 2 * inner ℝ P.1 P.2 * x*y + inner ℝ P.2 P.2 * y^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    rw [real_inner_comm P.2 P.1]
    ring
  have h := costaGTChartHeightOperator_symbol_formula s E A F p J H ξ
  change _ = s * ‖(ξ.comp E.symm.toContinuousLinearMap) 1 • X -
    (ξ.comp E.symm.toContinuousLinearMap) I • Y‖ ^ 2 at h
  rw [hvector,hsquare] at h
  exact h

end SteklovLean.Costa
