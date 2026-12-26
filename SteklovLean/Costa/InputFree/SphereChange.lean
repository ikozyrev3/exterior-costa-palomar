module

public import SteklovLean.Costa.InputFree.SphereCoordinates

@[expose] public section

/-!
# Change of variables from the triangle to the sphere coordinates

The Jacobian of `costaSphereInv` is `|m|²/(1-t²)`.
-/

noncomputable section
namespace SteklovLean.Costa
open Complex Set Metric Filter Topology MeasureTheory

/-- The two parts of the triangle, up to the curve where `℘'²` is real. -/
def costaTriangleA : Set ℂ := {z ∈ costaTriangle | (costaSquare z).im < 0}
def costaTriangleB : Set ℂ := {z ∈ costaTriangle | 0 < (costaSquare z).im}

/-- The Jacobian. -/
def costaSphereJac (p : ℝ × ℝ) : ℝ := ‖costaSphereScale (costaSphereInv p)‖^2 / (1 - p.1^2)

theorem one_sub_sq_pos {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) : 0 < 1 - t^2 := by nlinarith [ht.1, ht.2]

theorem rectangle_fst {p : ℝ × ℝ} (hp : p ∈ costaRectangleA ∪ costaRectangleB) :
    p.1 ∈ Ioo (-1:ℝ) 1 := by rcases hp with h | h <;> exact h.1

theorem rectangle_snd {p : ℝ × ℝ} (hp : p ∈ costaRectangleA ∪ costaRectangleB) :
    p.2 ∈ Ioo (Real.pi/4) Real.pi := by
  have := Real.pi_pos
  rcases hp with h | h <;> exact ⟨by linarith [h.2.1], by linarith [h.2.2]⟩

/-- Equal values of `℘'²` force equal coordinates. -/
theorem costaSphereValue_injOn : InjOn costaSphereValue (costaRectangleA ∪ costaRectangleB) := by
  intro p hp q hq h
  have ha := rectangle_fst hp
  have hb := rectangle_fst hq
  have h1 := congrArg norm h
  have hn (p : ℝ × ℝ) (hp : p.1 ∈ Ioo (-1:ℝ) 1) :
      ‖costaSphereValue p‖ = costaA.re ^ 2 * ((1 + p.1) / (1 - p.1)) := by
    rw [costaSphereValue, norm_mul, norm_real, Real.norm_of_nonneg (sphere_factor_pos hp).le,
      show (2 * p.2 * I : ℂ) = ((2 * p.2 : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I,
      mul_one]
  rw [hn p ha, hn q hb] at h1
  have h2 := mul_left_cancel₀ (pow_pos costaA_re_pos 2).ne' h1
  have ht : p.1 = q.1 := by
    rw [div_eq_div_iff (by linarith [ha.2]) (by linarith [hb.2])] at h2
    linarith
  have h3 : exp (2 * p.2 * I) = exp (2 * q.2 * I) := by
    rw [costaSphereValue, costaSphereValue, ht] at h
    exact mul_left_cancel₀ (ofReal_ne_zero.mpr (sphere_factor_pos hb).ne') h
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp h3
  have h4 : 2 * p.2 = 2 * q.2 + n * (2 * Real.pi) := by
    have := congrArg im hn
    simpa using this
  have hp2 := rectangle_snd hp
  have hq2 := rectangle_snd hq
  have hπ := Real.pi_pos
  have h5 : (n:ℝ) < 1 := by nlinarith [hp2.2, hq2.1]
  have h6 : (-1:ℝ) < n := by nlinarith [hp2.1, hq2.2]
  have h7 : n < 1 := by exact_mod_cast h5
  have h8 : -1 < n := by exact_mod_cast h6
  obtain rfl : n = 0 := by omega
  refine Prod.ext ht ?_
  push_cast at h4
  linarith

theorem costaSphereInv_injOn : InjOn costaSphereInv (costaRectangleA ∪ costaRectangleB) :=
  fun p hp q hq h => costaSphereValue_injOn hp hq (by
    rw [← costaSquare_sphereInv hp, ← costaSquare_sphereInv hq, h])

/-- Every number outside the closed first quadrant and the negative axis has coordinates. -/
theorem costaSphereValue_surj {σ : ℂ} :
    (σ.im < 0 → ∃ p ∈ costaRectangleA, costaSphereValue p = σ) ∧
    (0 < σ.im → σ.re < 0 → ∃ p ∈ costaRectangleB, costaSphereValue p = σ) := by
  have key (hσ : σ ≠ 0) (x : ℝ) (hx : ((‖σ‖ : ℝ) : ℂ) * exp (2 * x * I) = σ) :
      ∃ t ∈ Ioo (-1:ℝ) 1, costaSphereValue (t, x) = σ := by
    have ha := pow_pos costaA_re_pos 2
    have hs := norm_pos_iff.mpr hσ
    have hd : 0 < ‖σ‖ + costaA.re^2 := by positivity
    refine ⟨(‖σ‖ - costaA.re^2) / (‖σ‖ + costaA.re^2), ⟨?_, ?_⟩, ?_⟩
    · rw [lt_div_iff₀ hd]; linarith
    · rw [div_lt_one hd]; linarith
    · rw [costaSphereValue]
      have : costaA.re^2 * ((1 + (‖σ‖ - costaA.re^2) / (‖σ‖ + costaA.re^2)) /
          (1 - (‖σ‖ - costaA.re^2) / (‖σ‖ + costaA.re^2))) = ‖σ‖ := by
        have h1 : 1 - (‖σ‖ - costaA.re^2) / (‖σ‖ + costaA.re^2) =
          2 * costaA.re^2 / (‖σ‖ + costaA.re^2) := by field_simp; ring
        have h2 : 1 + (‖σ‖ - costaA.re^2) / (‖σ‖ + costaA.re^2) =
          2 * ‖σ‖ / (‖σ‖ + costaA.re^2) := by field_simp; ring
        have h3 := costaA_re_pos.ne'
        rw [h1, h2]; field_simp
      simp only [this]
      exact hx
  have hpol : ((‖σ‖ : ℝ) : ℂ) * exp (arg σ * I) = σ := norm_mul_exp_arg_mul_I σ
  have hπ := Real.pi_pos
  constructor
  · intro h
    have h0 : σ ≠ 0 := fun k => h.ne (by rw [k]; rfl)
    have h1 := arg_neg_iff.mpr h
    have h2 := neg_pi_lt_arg σ
    obtain ⟨t, ht, he⟩ := key h0 (Real.pi + arg σ / 2) (by
      rw [show (2 * ((Real.pi + arg σ / 2 : ℝ) : ℂ) * I) = arg σ * I + 2 * Real.pi * I by
        push_cast; ring, exp_periodic]; exact hpol)
    exact ⟨_, ⟨ht, by simp only; linarith, by simp only; linarith⟩, he⟩
  · intro h h'
    have h0 : σ ≠ 0 := fun k => h.ne' (by rw [k]; rfl)
    have h1 : Real.pi / 2 < arg σ := by
      by_contra hn
      have hn := not_lt.mp hn
      have h2 : 0 ≤ arg σ := arg_nonneg_iff.mpr h.le
      have h3 := (abs_arg_le_pi_div_two_iff (z := σ)).mp (by rw [abs_of_nonneg h2]; exact hn)
      linarith
    have h2 : arg σ < Real.pi := lt_of_le_of_ne (arg_le_pi σ) fun k => by
      rw [arg_eq_pi_iff] at k; exact h.ne' k.2
    obtain ⟨t, ht, he⟩ := key h0 (arg σ / 2) (by
      rw [show (2 * ((arg σ / 2 : ℝ) : ℂ) * I) = arg σ * I by push_cast; ring]; exact hpol)
    exact ⟨_, ⟨ht, by simp only; linarith, by simp only; linarith⟩, he⟩

theorem costaSphereInv_image_A : costaSphereInv '' costaRectangleA = costaTriangleA := by
  ext z; constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨costaSphereInv_mem (.inl hp), by
      rw [costaSquare_sphereInv (.inl hp)]; exact costaSphereValue_A hp⟩
  · rintro ⟨hz, h⟩
    obtain ⟨p, hp, he⟩ := costaSphereValue_surj.1 h
    exact ⟨p, hp, by rw [costaSphereInv, he, costaSquareInv_apply hz]⟩

theorem costaSphereInv_image_B : costaSphereInv '' costaRectangleB = costaTriangleB := by
  ext z; constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨costaSphereInv_mem (.inr hp), by
      rw [costaSquare_sphereInv (.inr hp)]; exact (costaSphereValue_B hp).1⟩
  · rintro ⟨hz, h⟩
    obtain ⟨p, hp, he⟩ := costaSphereValue_surj.2 h (costaSquare_re_neg hz h.le)
    exact ⟨p, hp, by rw [costaSphereInv, he, costaSquareInv_apply hz]⟩

/-- The differential of the inverse map. -/
theorem hasFDerivAt_sphereInv {p : ℝ × ℝ} (hp : p ∈ costaRectangleA ∪ costaRectangleB) :
    HasFDerivAt costaSphereInv
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (((1 / (1 - p.1^2) : ℝ) : ℂ) * costaSphereScale (costaSphereInv p)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (I * costaSphereScale (costaSphereInv p))) p := by
  have h1 : DifferentiableAt ℝ costaSphereValue p := by
    have hne : 1 - p.1 ≠ 0 := by linarith [(rectangle_fst hp).2]
    have h2 : DifferentiableAt ℝ (fun p : ℝ × ℝ => costaA.re ^ 2 * ((1 + p.1) / (1 - p.1))) p := by
      fun_prop (disch := exact hne)
    have h3 : DifferentiableAt ℝ (fun p : ℝ × ℝ => ((2 * p.2 : ℝ) : ℂ) * I) p := by fun_prop
    have h4 := (ofRealCLM.differentiableAt.comp p h2).mul h3.cexp
    refine h4.congr_of_eventuallyEq (.of_forall fun q => ?_)
    simp [costaSphereValue]
  have h2 : DifferentiableAt ℝ costaSphereInv p :=
    ((hasDerivAt_costaSquareInv (costaSphereValue_mem hp)).differentiableAt.restrictScalars ℝ).comp p h1
  have h3 := h2.hasFDerivAt
  convert h3 using 1
  have h4 : HasFDerivAt costaSphereInv (fderiv ℝ costaSphereInv p) (p.1, p.2) := h3
  have k1 : HasDerivAt (fun t : ℝ => (t, p.2)) ((1:ℝ), (0:ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have k2 : HasDerivAt (fun x : ℝ => (p.1, x)) ((0:ℝ), (1:ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have j1 : HasDerivAt (costaSphereInv ∘ fun t : ℝ => (t, p.2))
      (fderiv ℝ costaSphereInv p (1, 0)) p.1 := h4.comp_hasDerivAt p.1 k1
  have j2 : HasDerivAt (costaSphereInv ∘ fun x : ℝ => (p.1, x))
      (fderiv ℝ costaSphereInv p (0, 1)) p.2 := h4.comp_hasDerivAt p.2 k2
  have e1 : fderiv ℝ costaSphereInv p (1, 0) = _ := j1.unique (hasDerivAt_sphereInv_fst hp)
  have e2 : fderiv ℝ costaSphereInv p (0, 1) = _ := j2.unique (hasDerivAt_sphereInv_snd hp)
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v.1 • ((1:ℝ), (0:ℝ)) + v.2 • ((0:ℝ), (1:ℝ)) := by ext <;> simp
  conv_rhs => rw [hv, map_add, map_smul, map_smul, e1, e2]
  simp

theorem sphere_det (c : ℝ) (m : ℂ) :
    ((equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((c : ℂ) * m) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (I * m))).det = c * ‖m‖^2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply]
  simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

theorem sphere_change_data {R : Set (ℝ × ℝ)} (hs : R ⊆ costaRectangleA ∪ costaRectangleB) :
    ∃ D : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ,
      (∀ p ∈ R, HasFDerivWithinAt (fun p => equivRealProdCLM (costaSphereInv p)) (D p) R p) ∧
      (∀ p ∈ R, |(D p).det| = costaSphereJac p) ∧
      InjOn (fun p => equivRealProdCLM (costaSphereInv p)) R := by
  refine ⟨fun p => (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (((1 / (1 - p.1^2) : ℝ) : ℂ) * costaSphereScale (costaSphereInv p)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (I * costaSphereScale (costaSphereInv p))),
    fun p hp => ((equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).hasFDerivAt.comp p
      (hasFDerivAt_sphereInv (hs hp))).hasFDerivWithinAt, fun p hp => ?_, fun p hp q hq h =>
    costaSphereInv_injOn (hs hp) (hs hq) (equivRealProdCLM.injective h)⟩
  have h0 := one_sub_sq_pos (rectangle_fst (hs hp))
  rw [sphere_det, show 1 / (1 - p.1^2) * ‖costaSphereScale (costaSphereInv p)‖^2 = costaSphereJac p by
    rw [costaSphereJac]; ring, abs_of_nonneg (by unfold costaSphereJac; positivity)]

theorem sphere_image_real (R : Set (ℝ × ℝ)) :
    (fun p => equivRealProdCLM (costaSphereInv p)) '' R =
      Complex.measurableEquivRealProd.symm ⁻¹' (costaSphereInv '' R) := by
  ext q; constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, he⟩; exact ⟨p, hp, by
      change equivRealProdCLM (costaSphereInv p) = q
      rw [he]; rfl⟩

/-- **Change of variables.** -/
theorem integral_sphere {R : Set (ℝ × ℝ)} (hR : MeasurableSet R)
    (hs : R ⊆ costaRectangleA ∪ costaRectangleB) (g : ℂ → ℝ) :
    ∫ z in costaSphereInv '' R, g z = ∫ p in R, costaSphereJac p * g (costaSphereInv p) := by
  obtain ⟨D, hD, hdet, hinj⟩ := sphere_change_data hs
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume hR hD hinj
    (fun q => g (Complex.measurableEquivRealProd.symm q))
  rw [sphere_image_real, Complex.volume_preserving_equiv_real_prod.symm.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding] at h
  rw [h]
  refine setIntegral_congr_fun hR fun p hp => ?_
  simp only [smul_eq_mul, hdet p hp]
  rfl

theorem integrableOn_sphere {R : Set (ℝ × ℝ)} (hR : MeasurableSet R)
    (hs : R ⊆ costaRectangleA ∪ costaRectangleB) (g : ℂ → ℝ) :
    IntegrableOn g (costaSphereInv '' R) ↔
      IntegrableOn (fun p => costaSphereJac p * g (costaSphereInv p)) R := by
  obtain ⟨D, hD, hdet, hinj⟩ := sphere_change_data hs
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hR hD hinj
    (fun q => g (Complex.measurableEquivRealProd.symm q))
  rw [sphere_image_real] at h
  refine ((Complex.volume_preserving_equiv_real_prod.symm.integrableOn_comp_preimage
    Complex.measurableEquivRealProd.symm.measurableEmbedding).symm.trans h).trans ?_
  refine integrableOn_congr_fun (fun p hp => ?_) hR
  simp only [smul_eq_mul, hdet p hp]
  rfl

/-- The gradient in the sphere coordinates. -/
theorem costaGradient_mul_jac {p : ℝ × ℝ} (hp : p ∈ costaRectangleA ∪ costaRectangleB)
    (L : ℂ →L[ℝ] ℝ) :
    costaSphereJac p * (L 1^2 + L I^2) =
      (1 - p.1^2) * (L (((1 / (1 - p.1^2) : ℝ) : ℂ) * costaSphereScale (costaSphereInv p)))^2 +
        (L (I * costaSphereScale (costaSphereInv p)))^2 / (1 - p.1^2) := by
  have h0 := (one_sub_sq_pos (rectangle_fst hp)).ne'
  have hL (y : ℂ) : L y = y.re * L 1 + y.im * L I := by
    conv_lhs => rw [show y = y.re • (1:ℂ) + y.im • I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hL (_ * _), hL (I * _), costaSphereJac, ← normSq_eq_norm_sq, normSq_apply, re_ofReal_mul,
    im_ofReal_mul, I_mul_re, I_mul_im]
  field_simp
  ring

end SteklovLean.Costa
