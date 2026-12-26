module

public import SteklovLean.Costa.ConformalMetricContraction

@[expose] public section

/-! Squared norm of the actual Costa second fundamental form in conformal coordinates. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Manifold Bundle
open SteklovLean.ImmersionMinimalCoordinates
open scoped Manifold Bundle BigOperators RealInnerProductSpace

lemma conformal_linear_norm_sum {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (b : OrthonormalBasis (Fin 2) ℝ V) (c : V ≃ₗ[ℝ] (Fin 2 → ℝ))
    (a : ℝ) (ha : 0 < a)
    (hm : ∀ v w, inner ℝ v w = a * (c v 0 * c w 0 + c v 1 * c w 1))
    (L : V →L[ℝ] W) :
    ∑ i : Fin 2, ‖L (b i)‖ ^ 2 = a⁻¹ *
      (‖L (c.symm ![1, 0])‖ ^ 2 + ‖L (c.symm ![0, 1])‖ ^ 2) := by
  have h := conformal_two_dimensional_trace b c a ha hm
    (ContinuousLinearMap.bilinearComp (innerSL ℝ) L L)
  simpa only [ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, smul_eq_mul] using h

lemma conformal_bilinear_norm_sum {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (b : OrthonormalBasis (Fin 2) ℝ V) (c : V ≃ₗ[ℝ] (Fin 2 → ℝ))
    (a : ℝ) (ha : 0 < a)
    (hm : ∀ v w, inner ℝ v w = a * (c v 0 * c w 0 + c v 1 * c w 1))
    (B : V →L[ℝ] V →L[ℝ] W) :
    ∑ i : Fin 2, ∑ j : Fin 2, ‖B (b i) (b j)‖ ^ 2 = a⁻¹ ^ 2 *
      (‖B (c.symm ![1, 0]) (c.symm ![1, 0])‖ ^ 2 +
       ‖B (c.symm ![1, 0]) (c.symm ![0, 1])‖ ^ 2 +
       ‖B (c.symm ![0, 1]) (c.symm ![1, 0])‖ ^ 2 +
       ‖B (c.symm ![0, 1]) (c.symm ![0, 1])‖ ^ 2) := by
  simp_rw [conformal_linear_norm_sum b c a ha hm (B _)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have h0 := conformal_linear_norm_sum b c a ha hm (B.flip (c.symm ![1, 0]))
  have h1 := conformal_linear_norm_sum b c a ha hm (B.flip (c.symm ![0, 1]))
  simp only [ContinuousLinearMap.flip_apply] at h0 h1
  rw [h0, h1]
  ring

def costaSecondFundamentalCoordinateNormSq (q : costaRegularTorusOpen) : ℝ :=
  ‖ambientPointwiseSecondFundamentalForm costaTorusC2Immersion q (1 : ℂ) (1 : ℂ)‖ ^ 2 +
  ‖ambientPointwiseSecondFundamentalForm costaTorusC2Immersion q (1 : ℂ) I‖ ^ 2 +
  ‖ambientPointwiseSecondFundamentalForm costaTorusC2Immersion q I (1 : ℂ)‖ ^ 2 +
  ‖ambientPointwiseSecondFundamentalForm costaTorusC2Immersion q I I‖ ^ 2

def costaSquaredSecondFundamentalForm (q : costaRegularTorusOpen) : ℝ :=
  costaSecondFundamentalCoordinateNormSq q / costaConformalMetricFactor q ^ 2

set_option backward.isDefEq.respectTransparency false in
lemma costaSquaredSecondFundamentalForm_eq_orthonormal_sum (q : costaRegularTorusOpen) :
    letI := costaIntrinsicRiemannianBundle
    ∀ b : OrthonormalBasis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) q),
      ∑ i : Fin 2, ∑ j : Fin 2,
        ‖ambientPointwiseSecondFundamentalForm costaTorusC2Immersion q (b i) (b j)‖ ^ 2 =
        costaSquaredSecondFundamentalForm q := by
  let := costaIntrinsicRiemannianBundle
  intro b
  let c : TangentSpace 𝓘(ℝ, ℂ) q ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ ![Complex.re v, Complex.im v]
      invFun := fun v ↦ (v 0 : ℂ) + I * (v 1 : ℂ)
      left_inv := by intro v; apply Complex.ext <;> simp
      right_inv := by intro v; ext i; fin_cases i <;> simp
      map_add' := by intro v w; ext i; fin_cases i <;> rfl
      map_smul' := by
        intro a v
        ext i
        fin_cases i
        · change Complex.re (a • (show ℂ from v)) = a * Complex.re v
          simp only [Complex.smul_re, smul_eq_mul]
        · change Complex.im (a • (show ℂ from v)) = a * Complex.im v
          simp only [Complex.smul_im, smul_eq_mul] }
  have hm (v w : TangentSpace 𝓘(ℝ, ℂ) q) :
      inner ℝ v w = costaConformalMetricFactor q * (c v 0 * c w 0 + c v 1 * c w 1) :=
    pullbackInner_costaTorus q v w
  have h := conformal_bilinear_norm_sum b c _ (costaConformalMetricFactor_pos q) hm
    (ambientPointwiseSecondFundamentalForm costaTorusC2Immersion q)
  simpa [c, costaSquaredSecondFundamentalForm, costaSecondFundamentalCoordinateNormSq,
    div_eq_mul_inv, inv_pow, mul_comm] using! h

lemma costaSquaredSecondFundamentalForm_nonneg (q : costaRegularTorusOpen) :
    0 ≤ costaSquaredSecondFundamentalForm q := by
  unfold costaSquaredSecondFundamentalForm costaSecondFundamentalCoordinateNormSq
  positivity

end SteklovLean.Costa
