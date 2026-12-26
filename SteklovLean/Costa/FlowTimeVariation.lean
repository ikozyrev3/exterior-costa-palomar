module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import SteklovLean.Costa.FlowChartJet

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open scoped RealInnerProductSpace
variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem timeLine (x : E) (s : ℝ) :
    HasDerivAt (fun t : ℝ => (x,t*s)) (0,s) 0 := by
  simpa using (hasDerivAt_const (0 : ℝ) x).prodMk ((hasDerivAt_id' (0 : ℝ)).mul_const s)

theorem timeSlice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E × ℝ → F) (x : E) (s : ℝ) (hf : DifferentiableAt ℝ f (x,0)) :
    HasDerivAt (fun t : ℝ => f (x,t*s)) (fderiv ℝ f (x,0) (0,s)) 0 := by
  have h : HasFDerivAt f (fderiv ℝ f (x,0)) ((fun t : ℝ => (x,t*s)) 0) := by
    simpa using hf.hasFDerivAt
  exact h.comp_hasDerivAt 0 (timeLine x s)

/-- Simultaneous variation in value, gradient and Hessian of graph time. -/
theorem flowTimeJet_variation (f : E × ℝ → V) (x : E) (s : ℝ)
    (l : E →L[ℝ] ℝ) (U : E →L[ℝ] (E →L[ℝ] ℝ))
    (hf : ContDiffAt ℝ 3 f (x,0)) :
    let D := fderiv ℝ f
    let H := fderiv ℝ D
    let K := fderiv ℝ H
    let z := (x,(0 : ℝ))
    (∀ a, HasDerivAt (fun t : ℝ => D (x,t*s) (flowJetTangent (t • l) a))
      (H z (0,s) (a,0) + D z (0,l a)) 0) ∧
    (∀ a b, HasDerivAt (fun t : ℝ =>
      flowJetHessian (D (x,t*s)) (H (x,t*s)) (t • l) (t • U) a b)
      (K z (0,s) (b,0) (a,0) + H z (0,l b) (a,0) + H z (b,0) (0,l a) +
        U b a • D z (0,1)) 0) := by
  intro D H K z
  have hd := hf.fderiv_right (m := 2) (by norm_num)
  have hh := hd.fderiv_right (m := 1) (by norm_num)
  have dD := timeSlice D x s (hd.differentiableAt (by norm_num))
  have dH := timeSlice H x s (hh.differentiableAt one_ne_zero)
  constructor
  · intro a
    simpa [flowJetTangent, H, z] using dD.clm_apply (timeLine a (l a))
  · intro a b
    have h := ((dH.clm_apply (timeLine b (l b))).clm_apply (timeLine a (l a))).add
      (((hasDerivAt_id' (0 : ℝ)).mul_const (U b a)).smul
        (dD.clm_apply (hasDerivAt_const (0 : ℝ) ((0,1) : E × ℝ))))
    simpa [flowJetHessian, flowJetTangent, K, z, Pi.add_def] using h


end SteklovLean.Costa
