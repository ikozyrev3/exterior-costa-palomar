module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

@[expose] public section

/-! # The actual real derivative of complex log norm, without a branch cut -/
noncomputable section
namespace SteklovLean.Costa
open scoped RealInnerProductSpace

lemma hasFDerivAt_complex_log_norm {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ ↦ Real.log ‖w‖)
      (Complex.reCLM.comp ((z⁻¹) • (1 : ℂ →L[ℝ] ℂ))) z := by
  have hn : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have h := (((hasStrictFDerivAt_norm_sq z).hasFDerivAt).log hn).const_smul (1 / 2 : ℝ)
  convert! h using 1
  · funext w
    simp only [Pi.smul_apply, smul_eq_mul, Real.log_pow]
    ring
  · ext w
    simp [ContinuousLinearMap.comp_apply, Complex.mul_re, Complex.inv_re, Complex.inv_im,
      real_inner_eq_re_inner ℂ, RCLike.inner_apply,
      ← Complex.normSq_eq_norm_sq]
    ring

lemma hasFDerivAt_log_norm_of_hasDerivAt {f : ℂ → ℂ} {f' z : ℂ}
    (hf : HasDerivAt f f' z) (hn : f z ≠ 0) :
    HasFDerivAt (fun w : ℂ ↦ Real.log ‖f w‖)
      (Complex.reCLM.comp ((f' / f z) • (1 : ℂ →L[ℝ] ℂ))) z := by
  have h := (hasFDerivAt_complex_log_norm hn).comp z hf.complexToReal_fderiv
  convert! h using 1
  ext w
  simp [ContinuousLinearMap.comp_apply, Complex.mul_re, div_eq_mul_inv,
    smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]

end SteklovLean.Costa
