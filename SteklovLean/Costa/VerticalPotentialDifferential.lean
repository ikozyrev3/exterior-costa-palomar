module

public import SteklovLean.Costa.LogNormDifferential
public import SteklovLean.Costa.VerticalLogarithmicData

@[expose] public section

/-! # The actual global real vertical primitive -/
noncomputable section
namespace SteklovLean.Costa
open Filter
open scoped Topology

lemma hasFDerivAt_costaVerticalLogPotential {z : ℂ} (hz : z ∈ costaRegularParameters) :
    HasFDerivAt costaVerticalLogPotential
      (Complex.reCLM.comp ((saddleDifferential z 2) • (1 : ℂ →L[ℝ] ℂ))) z := by
  have hQ := hasDerivAt_costaVerticalQuotient hz
  have hlog := hasFDerivAt_log_norm_of_hasDerivAt hQ (costaVerticalQuotient_ne_zero hz)
  have h := hlog.const_smul (costaA / (8 * e₁)).re
  have hd := hQ.deriv
  rw [← hd] at h
  convert! h using 1
  ext w
  change (saddleDifferential z 2 * w).re =
      (costaA / (8 * e₁)).re * ((deriv costaVerticalQuotient z / costaVerticalQuotient z) * w).re
  rw [← costaVertical_logarithmic_identity hz]
  simp only [mul_assoc, Complex.mul_re, costaVerticalLogScale_im, zero_mul, sub_zero]


end SteklovLean.Costa
