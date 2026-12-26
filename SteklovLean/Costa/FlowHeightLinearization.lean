module

public import SteklovLean.Costa.FlowHeightEquation

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal RealInnerProductSpace
set_option maxHeartbeats 1200000

local notation "Grad" => (ℂ →L[ℝ] ℝ)
local notation "Hess" => (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
local notation "Chart" => (ℂ × ℝ →L[ℝ] Space)

theorem costaHeightPrincipal_add (A : Chart) (l : Grad) (U V : Hess) :
    costaHeightPrincipal A l (U+V) = costaHeightPrincipal A l U + costaHeightPrincipal A l V := by
  simp only [costaHeightPrincipal,add_apply]
  ring

theorem costaHeightPrincipal_smul (A : Chart) (l : Grad) (t : ℝ) (U : Hess) :
    costaHeightPrincipal A l (t • U) = t * costaHeightPrincipal A l U := by
  simp only [costaHeightPrincipal,smul_apply,smul_eq_mul]
  ring

theorem costaHeightOperator_hessian_affine (K : ℂ × ℝ → Space)
    (p : ℂ × ℝ) (l : Grad) (U V : Hess) :
    costaHeightOperator K p l (U+V) =
      costaHeightOperator K p l U + costaHeightPrincipal (fderiv ℝ K p) l V := by
  simp only [costaHeightOperator,costaHeightPrincipal_add]
  ring


theorem costaHeightOperator_hessian_directional_derivative (K : ℂ × ℝ → Space)
    (p : ℂ × ℝ) (l : Grad) (U V : Hess) :
    HasDerivAt (fun t : ℝ => costaHeightOperator K p l (U+t • V))
      (costaHeightPrincipal (fderiv ℝ K p) l V) 0 := by
  have he : (fun t : ℝ => costaHeightOperator K p l (U+t • V)) =
      fun t => costaHeightOperator K p l U + t * costaHeightPrincipal (fderiv ℝ K p) l V := by
    funext t
    rw [costaHeightOperator_hessian_affine,costaHeightPrincipal_smul]
  rw [he]
  have hd := ((hasDerivAt_id (0:ℝ)).mul_const (costaHeightPrincipal (fderiv ℝ K p) l V)).const_add (costaHeightOperator K p l U)
  convert hd using 1
  · rfl
  · simp

end SteklovLean.Costa
