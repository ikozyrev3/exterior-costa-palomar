module

public import SteklovLean.Costa.InputFree.TriangleForm
public import SteklovLean.Costa.InputFree.TriangleGreen

@[expose] public section

/-!
# The test function and the vanishing of the angular derivative

The test function is a translation Jacobi field `ψ` which vanishes on the diagonal; its form is `-1`.
If `u` solves the Jacobi equation with the mixed boundary conditions, the form of `u - cψ` is `-c²`,
and by the estimates on the rectangles it is not negative for a suitable `c`.
-/

noncomputable section
namespace SteklovLean.Costa
open Complex Set Metric Filter Topology MeasureTheory InputFree InnerProductSpace Laplacian

theorem plane_laplacian_second {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    Δ f z = fderiv ℝ (fun w => fderiv ℝ f w 1) z 1 + fderiv ℝ (fun w => fderiv ℝ f w I) z I := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e (v : ℂ) : fderiv ℝ (fun w => fderiv ℝ f w v) z v = fderiv ℝ (fderiv ℝ f) z v v := by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]; simp
  rw [e, e, laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_two_apply]

/-- Green's formula on the triangle, `u` Neumann on the legs and `g` zero on the diagonal. -/
theorem triangle_green {g u : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (hu : ContDiff ℝ 2 u)
    (hd : ∀ x ∈ Ioo (0:ℝ) (1/2), g ⟨x, x⟩ = 0)
    (hb : ∀ x ∈ Ioo (0:ℝ) (1/2), fderiv ℝ u ⟨x, 0⟩ I = 0)
    (hr : ∀ y ∈ Ioo (0:ℝ) (1/2), fderiv ℝ u ⟨1/2, y⟩ 1 = 0) :
    ∫ z in costaTriangle, (fderiv ℝ g z 1 * fderiv ℝ u z 1 + fderiv ℝ g z I * fderiv ℝ u z I +
      g z * Δ u z) = 0 := by
  have hu1 (v : ℂ) : ContDiff ℝ 1 (fun w => fderiv ℝ u w v) :=
    (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hu2 (v : ℂ) : Continuous (fun w => fderiv ℝ (fun w => fderiv ℝ u w v) w v) :=
    ((hu1 v).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hg1 (v : ℂ) : Continuous (fun w => fderiv ℝ g w v) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  let c (p : ℝ × ℝ) : ℂ := ⟨p.1, p.2⟩
  have hc : Continuous c := by
    have : c = fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I := by
      funext p; apply Complex.ext <;> simp [c]
    rw [this]; fun_prop
  let D (v : ℂ) (z : ℂ) : ℝ :=
    fderiv ℝ g z v * fderiv ℝ u z v + g z * fderiv ℝ (fun w => fderiv ℝ u w v) z v
  have hDc (v : ℂ) : Continuous (D v) :=
    ((hg1 v).mul (hu1 v).continuous).add (hg.continuous.mul (hu2 v))
  have hline (v z : ℂ) (γ : ℝ → ℂ) (t : ℝ) (h : HasDerivAt γ v t) (hz : γ t = z) :
      HasDerivAt (fun s => g (γ s) * fderiv ℝ u (γ s) v) (D v z) t := by
    subst hz
    have h1 := (hg.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t h
    have h2 := ((hu1 v).differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t h
    exact (h1.mul h2).congr_deriv (by simp only [D, Function.comp_apply])
  have h := triangle_divergence (P := fun p => g (c p) * fderiv ℝ u (c p) 1)
    (Q := fun p => g (c p) * fderiv ℝ u (c p) I) (Px := fun p => D 1 (c p)) (Qy := fun p => D I (c p))
    ((hg.continuous.mul (hu1 1).continuous).comp hc).continuousOn
    ((hg.continuous.mul (hu1 I).continuous).comp hc).continuousOn
    (fun p _ => hline 1 (c p) (fun x => c (x, p.2)) p.1 (by
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + p.2 * I) 1 p.1 :=
        (hasDerivAt_id p.1).ofReal_comp.add_const _
      refine h1.congr_of_eventuallyEq (.of_forall fun x => ?_)
      apply Complex.ext <;> simp [c]) rfl)
    (fun p _ => hline I (c p) (fun y => c (p.1, y)) p.2 (by
      have h1 : HasDerivAt (fun y : ℝ => (p.1 : ℂ) + y * I) (1 * I) p.2 :=
        ((hasDerivAt_id p.2).ofReal_comp.mul_const I).const_add _
      rw [one_mul] at h1
      refine h1.congr_of_eventuallyEq (.of_forall fun x => ?_)
      apply Complex.ext <;> simp [c]) rfl)
    ((integrableOn_costaTriangle _).mp (integrableOn_triangle_of_continuous (hDc 1)))
    ((integrableOn_costaTriangle _).mp (integrableOn_triangle_of_continuous (hDc I)))
    (fun x hx => by simp only [c]; rw [hb x hx, mul_zero])
    (fun y hy => by simp only [c]; rw [hr y hy, mul_zero])
    (fun x hx => by simp only [c]; rw [hd x hx]; simp)
  rw [← h, integral_costaTriangle]
  refine setIntegral_congr_fun measurableSet_costaTriangleReal fun p _ => ?_
  simp only [D, c]
  rw [plane_laplacian_second hu.contDiffAt]
  ring

section Test
variable {ψ : ℂ → ℝ}
  (hψ2 : ∀ z ∈ costaTriangle, ψ z^2 =
    2 * costaA.re^2 * (‖costaSquare z‖ - (costaSquare z).im) / (costaA.re^2 + ‖costaSquare z‖)^2)
include hψ2

/-- The test function in the sphere coordinates. -/
theorem test_sphere (hpos : ∀ z ∈ costaTriangle, 0 < ψ z) {p : ℝ × ℝ}
    (hp : p ∈ costaRectangleA ∪ costaRectangleB) :
    ψ (costaSphereInv p) = √(1 - p.1^2) * Real.sin (p.2 - Real.pi/4) := by
  have ht := rectangle_fst hp
  have hx := rectangle_snd hp
  have h0 := one_sub_sq_pos ht
  have hsin : 0 < Real.sin (p.2 - Real.pi/4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])
  refine (sq_eq_sq₀ (hpos _ (costaSphereInv_mem hp)).le (by positivity)).mp ?_
  rw [hψ2 _ (costaSphereInv_mem hp), costaSquare_sphereInv hp, (costaSphereValue_re_im p).2,
    mul_pow, Real.sq_sqrt h0.le]
  have hn : ‖costaSphereValue p‖ = costaA.re ^ 2 * ((1 + p.1) / (1 - p.1)) := by
    rw [costaSphereValue, norm_mul, norm_real, Real.norm_of_nonneg (sphere_factor_pos ht).le,
      show (2 * p.2 * I : ℂ) = ((2 * p.2 : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I,
      mul_one]
  have hs : Real.sin (p.2 - Real.pi/4)^2 = (1 - Real.sin (2 * p.2)) / 2 := by
    rw [Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, Real.sin_two_mul]
    have h2 : √2^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sin_sq_add_cos_sq p.2]
  rw [hn, hs]
  have ha := costaA_re_pos.ne'
  have h3 : 1 - p.1 ≠ 0 := by linarith [ht.2]
  have h5 : costaA.re^2 + costaA.re^2 * ((1 + p.1) / (1 - p.1)) = 2 * costaA.re^2 / (1 - p.1) := by
    field_simp; ring
  rw [h5]
  field_simp
  ring

/-- The form of the test function on a rectangle, up to the factor of the angles. -/
theorem test_form {V : ℂ → ℝ}
    (hVJ : ∀ p ∈ costaRectangleA ∪ costaRectangleB, costaSphereJac p * V (costaSphereInv p) = 2)
    (hψ : ContDiff ℝ 1 ψ) (hpos : ∀ z ∈ costaTriangle, 0 < ψ z) {c d : ℝ} (hcd : c ≤ d)
    (hs : Ioo (-1:ℝ) 1 ×ˢ Ioo c d ⊆ costaRectangleA ∪ costaRectangleB) :
    ∫ z in costaSphereInv '' (Ioo (-1:ℝ) 1 ×ˢ Ioo c d), (costaGradSq ψ z - V z * ψ z^2) =
      Real.cos (2*c) - Real.cos (2*d) := by
  have hR : MeasurableSet (Ioo (-1:ℝ) 1 ×ˢ Ioo c d) := measurableSet_Ioo.prod measurableSet_Ioo
  have hd := hψ.differentiable one_ne_zero
  have hopen : IsOpen (costaRectangleA ∪ costaRectangleB) :=
    (isOpen_Ioo.prod isOpen_Ioo).union (isOpen_Ioo.prod isOpen_Ioo)
  let s (x : ℝ) : ℝ := Real.sin (x - Real.pi/4)
  let k (x : ℝ) : ℝ := Real.cos (x - Real.pi/4)
  have hpt : ∀ p ∈ Ioo (-1:ℝ) 1 ×ˢ Ioo c d,
      costaSphereJac p * (costaGradSq ψ (costaSphereInv p) - V (costaSphereInv p) * ψ (costaSphereInv p)^2) =
        (3 * p.1^2 - 2) * s p.2^2 + 1 * k p.2^2 := fun p hp => by
    have hp' := hs hp
    have h0 := one_sub_sq_pos (rectangle_fst hp')
    have hsq := Real.sq_sqrt h0.le
    have hne : √(1 - p.1^2) ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
    have hT : spherePullT ψ p = -p.1 / √(1 - p.1^2) * s p.2 := by
      refine (hasDerivAt_pullT hd hp').unique ?_
      have h1 : HasDerivAt (fun t : ℝ => √(1 - t^2)) (-(2 * p.1) / (2 * √(1 - p.1^2))) p.1 := by
        have := ((hasDerivAt_pow 2 p.1).const_sub 1).sqrt h0.ne'
        simpa using this
      have h2 := h1.mul_const (s p.2)
      refine (h2.congr_deriv (by field_simp)).congr_of_eventuallyEq ?_
      have hc : ContinuousAt (fun t : ℝ => (t, p.2)) p.1 := by fun_prop
      filter_upwards [hc (hopen.mem_nhds hp')] with t ht
      exact test_sphere hψ2 hpos ht
    have hA : spherePullA ψ p = √(1 - p.1^2) * k p.2 := by
      refine (hasDerivAt_pullA hd hp').unique ?_
      have h2 := (((hasDerivAt_id p.2).sub_const (Real.pi/4)).sin).const_mul (√(1 - p.1^2))
      refine (h2.congr_deriv (by simp [k])).congr_of_eventuallyEq ?_
      have hc : ContinuousAt (fun x : ℝ => (p.1, x)) p.2 := by fun_prop
      filter_upwards [hc (hopen.mem_nhds hp')] with t ht
      exact test_sphere hψ2 hpos ht
    have hg := costaGradient_mul_jac hp' (fderiv ℝ ψ (costaSphereInv p))
    change _ = (1 - p.1^2) * spherePullT ψ p^2 + spherePullA ψ p^2 / (1 - p.1^2) at hg
    rw [mul_sub, ← mul_assoc, hVJ p hp', costaGradSq, hg, hT, hA, test_sphere hψ2 hpos hp']
    simp only [mul_pow, div_pow, hsq]
    change _ - 2 * (_ * s p.2^2) = _
    field_simp
    ring
  rw [integral_sphere hR hs, setIntegral_congr_fun hR hpt]
  have c1 : Continuous fun p : ℝ × ℝ => (3 * p.1^2 - 2) * s p.2^2 := by simp only [s]; fun_prop
  have c2 : Continuous fun p : ℝ × ℝ => 1 * k p.2^2 := by simp only [k]; fun_prop
  have hsub : Ioo (-1:ℝ) 1 ×ˢ Ioo c d ⊆ Icc (-1:ℝ) 1 ×ˢ Icc c d :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hK : IsCompact (Icc (-1:ℝ) 1 ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  rw [integral_add ((c1.continuousOn.integrableOn_compact hK).mono_set hsub)
    ((c2.continuousOn.integrableOn_compact hK).mono_set hsub), Measure.volume_eq_prod,
    setIntegral_prod_mul (fun t : ℝ => 3 * t^2 - 2) (fun x => s x^2),
    setIntegral_prod_mul (fun _ : ℝ => (1:ℝ)) (fun x => k x^2)]
  have e1 : ∫ t in Ioo (-1:ℝ) 1, (3 * t^2 - 2) = -2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => t^3 - 2*t)]
    · norm_num
    · intro t _
      have := (hasDerivAt_pow 3 t).sub ((hasDerivAt_id t).const_mul 2)
      refine this.congr_deriv (by norm_num)
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  have e2 : ∫ _ in Ioo (-1:ℝ) 1, (1:ℝ) = 2 := by simp; norm_num
  have cs : Continuous fun x => s x^2 := by simp only [s]; fun_prop
  have ck : Continuous fun x => k x^2 := by simp only [k]; fun_prop
  have e3 : (∫ x in Ioo c d, k x^2) - ∫ x in Ioo c d, s x^2 = (Real.cos (2*c) - Real.cos (2*d)) / 2 := by
    rw [← integral_sub ((ck.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
      ((cs.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcd,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => -Real.cos (2*x) / 2)]
    · ring
    · intro x _
      have h1 := ((((hasDerivAt_id x).const_mul 2).cos).neg).div_const 2
      refine h1.congr_deriv ?_
      have h2 : k x^2 - s x^2 = Real.cos (2 * (x - Real.pi/4)) := by
        simp only [k, s]; rw [Real.cos_two_mul']
      rw [h2, show 2 * (x - Real.pi/4) = 2*x - Real.pi/2 by ring, Real.cos_sub_pi_div_two]
      simp
    · exact Continuous.intervalIntegrable (ck.sub cs) _ _
  rw [e1, e2]
  linarith

end Test

/-- The limit of a function vanishing on the diagonal along the lines `t = const`. -/
theorem pull_tendsto_diagonal {f : ℂ → ℝ} (hf : Continuous f)
    (hd : ∀ x ∈ Ioo (0:ℝ) (1/2), f ⟨x, x⟩ = 0) {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) :
    Tendsto (fun x => f (costaSphereInv (t, x))) (𝓝[>] (Real.pi/4)) (𝓝 0) := by
  have hπ := Real.pi_pos
  have hev : ∀ᶠ x in 𝓝[>] (Real.pi/4), (t, x) ∈ costaRectangleB :=
    mem_of_superset (Ioo_mem_nhdsGT (show Real.pi/4 < Real.pi/2 by linarith)) fun x hx => ⟨ht, hx⟩
  rw [tendsto_iff_ultrafilter]
  intro U hU
  have hU' : ∀ᶠ x in (U : Filter ℝ), (t, x) ∈ costaRectangleB := hU hev
  obtain ⟨z, hz, hzl⟩ := isCompact_costaTriangleClosed.ultrafilter_le_nhds
    (U.map fun x => costaSphereInv (t, x)) (le_principal_iff.mpr (by
      have hm : ∀ᶠ x in (U : Filter ℝ), costaSphereInv (t, x) ∈ costaTriangleClosed :=
        hU'.mono fun x hx => costaTriangle_subset_closed (costaSphereInv_mem (.inr hx))
      exact hm))
  have hzl : Tendsto (fun x => costaSphereInv (t, x)) U (𝓝 z) := hzl
  have hS : Tendsto (fun x => costaSquare (costaSphereInv (t, x))) U (𝓝 (costaSphereValue (t, Real.pi/4))) := by
    have h1 : Tendsto (fun x => costaSphereValue (t, x)) U (𝓝 (costaSphereValue (t, Real.pi/4))) :=
      ((hasDerivAt_sphereValue_snd (t, Real.pi/4)).continuousAt.tendsto).mono_left
        (hU.trans nhdsWithin_le_nhds)
    refine h1.congr' ?_
    filter_upwards [hU'] with x hx using (costaSquare_sphereInv (.inr hx)).symm
  have h0 : z ≠ 0 := by
    rintro rfl
    have hs := (analyticAt_costaScaledWpPrime.continuousAt.tendsto.comp hzl).pow 2
    have hp := (hzl.pow 6).mul hS
    have he : (fun x => (costaSphereInv (t, x)) ^ 6 * costaSquare (costaSphereInv (t, x))) =ᶠ[U]
        fun x => (costaScaledWpPrime (costaSphereInv (t, x))) ^ 2 := by
      filter_upwards [hU'] with x hx
      have hn : costaSphereInv (t, x) ≠ 0 := fun k => (costaSphereInv_mem (.inr hx)).1.ne' (by rw [k]; rfl)
      rw [costaScaledWpPrime_eq hn, costaSquare]; ring
    have := tendsto_nhds_unique (hp.congr' he) hs
    rw [costaScaledWpPrime_zero] at this
    norm_num at this
  have hSz : costaSquare z = costaSphereValue (t, Real.pi/4) := tendsto_nhds_unique
    ((analyticOnNhd_costaSquare z (costaTriangleClosed_regular hz h0)).continuousAt.tendsto.comp hzl) hS
  have him : 0 < (costaSquare z).im := by
    rw [hSz, (costaSphereValue_re_im _).2]
    refine mul_pos (sphere_factor_pos ht) ?_
    simp only
    rw [show 2 * (Real.pi/4) = Real.pi/2 by ring, Real.sin_pi_div_two]; norm_num
  have hre : (costaSquare z).re = 0 := by
    rw [hSz, (costaSphereValue_re_im _).1]
    simp only
    rw [show 2 * (Real.pi/4) = Real.pi/2 by ring, Real.cos_pi_div_two, mul_zero]
  have hreal (h : (wp z).im = 0) : False := by
    have h1 := him
    rw [costaSquare_im (costaTriangleClosed_regular hz h0)] at h1
    simp [h] at h1
  have h1 : z.im ≠ 0 := fun h => hreal (wp_im_bottom h)
  have h2 : z.re ≠ 1/2 := fun h => hreal (wp_im_right h)
  have h3 : z.im = z.re := by
    by_contra h3
    have hzT : z ∈ costaTriangle := ⟨lt_of_le_of_ne hz.1 (Ne.symm h1), lt_of_le_of_ne hz.2.1 h3,
      lt_of_le_of_ne hz.2.2 h2⟩
    exact (costaSquare_re_neg hzT him.le).ne hre
  have h4 : f z = 0 := by
    have := hd z.re ⟨by rw [← h3]; exact lt_of_le_of_ne hz.1 (Ne.symm h1), lt_of_le_of_ne hz.2.2 h2⟩
    rwa [show (⟨z.re, z.re⟩ : ℂ) = z by apply Complex.ext <;> simp [h3]] at this
  rw [← h4]
  exact (hf.tendsto z).comp hzl

/-- Zero integral of a square of a continuous function. -/
theorem zero_of_integral_sq {R : Set (ℝ × ℝ)} (hR : IsOpen R) {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F R)
    (hi : IntegrableOn (fun p => F p^2) R) (h : ∫ p in R, F p^2 ≤ 0) : ∀ p ∈ R, F p = 0 := by
  have h0 := le_antisymm h (integral_nonneg fun _ => sq_nonneg _)
  have h1 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp h0
  have h2 := MeasureTheory.Measure.eqOn_open_of_ae_eq h1 hR (hF.pow 2) continuousOn_const
  exact fun p hp => pow_eq_zero_iff two_ne_zero |>.mp (h2 hp)

/-- **The angular derivative of a Jacobi field with the mixed boundary conditions is zero, and the
field is zero on the second rectangle.** -/
theorem kernel_angle {V u ψ : ℂ → ℝ} (hV : Continuous V)
    (hVJ : ∀ p ∈ costaRectangleA ∪ costaRectangleB, costaSphereJac p * V (costaSphereInv p) = 2)
    (hu : ContDiff ℝ 2 u) (hψ : ContDiff ℝ 2 ψ)
    (hJ : ∀ z ∈ costaTriangle, Δ u z + V z * u z = 0)
    (hud : ∀ x ∈ Ioo (0:ℝ) (1/2), u ⟨x, x⟩ = 0) (hψd : ∀ x ∈ Ioo (0:ℝ) (1/2), ψ ⟨x, x⟩ = 0)
    (hb : ∀ x ∈ Ioo (0:ℝ) (1/2), fderiv ℝ u ⟨x, 0⟩ I = 0)
    (hr : ∀ y ∈ Ioo (0:ℝ) (1/2), fderiv ℝ u ⟨1/2, y⟩ 1 = 0)
    (hψ2 : ∀ z ∈ costaTriangle, ψ z^2 =
      2 * costaA.re^2 * (‖costaSquare z‖ - (costaSquare z).im) / (costaA.re^2 + ‖costaSquare z‖)^2)
    (hpos : ∀ z ∈ costaTriangle, 0 < ψ z) :
    (∀ p ∈ costaRectangleA, spherePullA u p = 0) ∧ ∀ p ∈ costaRectangleB, u (costaSphereInv p) = 0 := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hπ := Real.pi_pos
  have hAs : costaRectangleA ⊆ costaRectangleA ∪ costaRectangleB := subset_union_left
  have hBs : costaRectangleB ⊆ costaRectangleA ∪ costaRectangleB := subset_union_right
  have hAo : IsOpen costaRectangleA := isOpen_Ioo.prod isOpen_Ioo
  have hBo : IsOpen costaRectangleB := isOpen_Ioo.prod isOpen_Ioo
  have hTm : MeasurableSet costaTriangle := isOpen_costaTriangle.measurableSet
  have hfd {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (v : ℂ) : Continuous (fun w => fderiv ℝ f w v) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- the constant
  have hIψ : 0 < ∫ p in costaRectangleA, ψ (costaSphereInv p) := by
    obtain ⟨C, hC⟩ := pull_bounded hψ.continuous
    have hi : IntegrableOn (fun p => ψ (costaSphereInv p)) costaRectangleA := by
      have h1 := (form_eq hV hVJ hAo.measurableSet hAs hψ1).1
      refine (h1.add (integrableOn_const (C := (1:ℝ)) ?_)).mono'
        ((hψ.continuous.comp_continuousOn (continuousOn_sphereInv.mono hAs)).aestronglyMeasurable
          hAo.measurableSet) (.of_forall fun p => ?_)
      · rw [costaRectangleA, Measure.volume_eq_prod, Measure.prod_prod]
        simp only [Real.volume_Ioo]
        exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
      · simp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith [sq_nonneg (ψ (costaSphereInv p) - 1), sq_nonneg (ψ (costaSphereInv p) + 1)]
    rw [setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' hAo.measurableSet).mpr
      (.of_forall fun p hp => (hpos _ (costaSphereInv_mem (hAs hp))).le)) hi]
    have hsup : costaRectangleA ⊆ Function.support (fun p => ψ (costaSphereInv p)) ∩ costaRectangleA :=
      fun p hp => ⟨(hpos _ (costaSphereInv_mem (hAs hp))).ne', hp⟩
    refine (hAo.measure_pos volume ⟨(0, 3*Real.pi/4), ⟨by norm_num, ?_⟩⟩).trans_le (measure_mono hsup)
    constructor <;> simp only <;> linarith
  let c : ℝ := (∫ p in costaRectangleA, u (costaSphereInv p)) / ∫ p in costaRectangleA, ψ (costaSphereInv p)
  let f (z : ℂ) : ℝ := u z - c * ψ z
  have hf : ContDiff ℝ 1 f := hu1.sub (contDiff_const.mul hψ1)
  have hfder (z v : ℂ) : fderiv ℝ f z v = fderiv ℝ u z v - c * fderiv ℝ ψ z v := by
    have h := ((hu1.differentiable one_ne_zero z).hasFDerivAt.sub
      ((hψ1.differentiable one_ne_zero z).hasFDerivAt.const_mul c)).fderiv
    change fderiv ℝ f z = _ at h
    rw [h]; simp
  -- integrability of the pulled back functions
  have hint {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) :
      IntegrableOn (fun p => g (costaSphereInv p)) costaRectangleA := by
    obtain ⟨C, hC⟩ := pull_bounded hg.continuous
    refine IntegrableOn.of_bound ?_
      ((hg.continuous.comp_continuousOn (continuousOn_sphereInv.mono hAs)).aestronglyMeasurable
        hAo.measurableSet) C ((ae_restrict_iff' hAo.measurableSet).mpr (.of_forall fun p hp => hC p (hAs hp)))
    rw [costaRectangleA, Measure.volume_eq_prod, Measure.prod_prod]
    simp only [Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hmean : ∫ p in costaRectangleA, f (costaSphereInv p) = 0 := by
    simp only [f]
    rw [integral_sub (hint hu1) ((hint hψ1).const_mul c), integral_const_mul]
    simp only [c]
    rw [div_mul_cancel₀ _ hIψ.ne', sub_self]
  -- the two Green identities
  have g1 := triangle_green hu1 hu hud hb hr
  have g2 := triangle_green hψ1 hu hψd hb hr
  have k1 : ∫ z in costaTriangle, (costaGradSq u z - V z * u z^2) = 0 := by
    rw [← g1]
    refine setIntegral_congr_fun hTm fun z hz => ?_
    have := hJ z hz
    simp only [costaGradSq]
    linear_combination (-u z) * this
  have k2 : ∫ z in costaTriangle, (fderiv ℝ ψ z 1 * fderiv ℝ u z 1 + fderiv ℝ ψ z I * fderiv ℝ u z I -
      V z * u z * ψ z) = 0 := by
    rw [← g2]
    refine setIntegral_congr_fun hTm fun z hz => ?_
    have := hJ z hz
    linear_combination (-ψ z) * this
  have hq {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) :
      IntegrableOn (fun z => costaGradSq g z - V z * g z^2) costaTriangle :=
    integrableOn_triangle_of_continuous
      ((continuous_costaGradSq hg).sub (hV.mul (hg.continuous.pow 2)))
  have k3 : ∫ z in costaTriangle, (costaGradSq ψ z - V z * ψ z^2) = -1 := by
    rw [integral_triangle_split (hq hψ1), ← costaSphereInv_image_A, ← costaSphereInv_image_B]
    have a1 := test_form hψ2 hVJ hψ1 hpos (show Real.pi/2 ≤ Real.pi by linarith) hAs
    have a2 := test_form hψ2 hVJ hψ1 hpos (show Real.pi/4 ≤ Real.pi/2 by linarith) hBs
    rw [costaRectangleA, costaRectangleB, a1, a2, show 2 * (Real.pi/2) = Real.pi by ring,
      show 2 * (Real.pi/4) = Real.pi/2 by ring, Real.cos_pi, Real.cos_two_pi, Real.cos_pi_div_two]
    norm_num
  have hform : ∫ z in costaTriangle, (costaGradSq f z - V z * f z^2) = -c^2 := by
    have i2 : IntegrableOn (fun z => fderiv ℝ ψ z 1 * fderiv ℝ u z 1 + fderiv ℝ ψ z I * fderiv ℝ u z I -
        V z * u z * ψ z) costaTriangle := integrableOn_triangle_of_continuous
      ((((hfd hψ1 1).mul (hfd hu1 1)).add ((hfd hψ1 I).mul (hfd hu1 I))).sub
        ((hV.mul hu1.continuous).mul hψ1.continuous))
    have he : (fun z => costaGradSq f z - V z * f z^2) = fun z =>
        ((costaGradSq u z - V z * u z^2) - (2*c) * (fderiv ℝ ψ z 1 * fderiv ℝ u z 1 +
          fderiv ℝ ψ z I * fderiv ℝ u z I - V z * u z * ψ z)) + c^2 * (costaGradSq ψ z - V z * ψ z^2) := by
      funext z
      simp only [costaGradSq, hfder, f]
      ring
    have i3 : IntegrableOn (fun z => (costaGradSq u z - V z * u z^2) - (2*c) * (fderiv ℝ ψ z 1 * fderiv ℝ u z 1 +
          fderiv ℝ ψ z I * fderiv ℝ u z I - V z * u z * ψ z)) costaTriangle :=
      (hq hu1).sub (i2.const_mul (2*c))
    rw [he, integral_add i3 ((hq hψ1).const_mul (c^2)), integral_sub (hq hu1) (i2.const_mul (2*c)),
      integral_const_mul, integral_const_mul, k1, k2, k3]
    ring
  have hfd0 : ∀ x ∈ Ioo (0:ℝ) (1/2), f ⟨x, x⟩ = 0 := fun x hx => by
    simp only [f]; rw [hud x hx, hψd x hx]; ring
  have eA := form_A hV hVJ hf hmean
  have eB := form_B hV hVJ hf fun t ht => pull_tendsto_diagonal hf.continuous hfd0 ht
  rw [integral_triangle_split (hq hf)] at hform
  have hκ := costaKappa_pos
  have nA : 0 ≤ ∫ p in costaRectangleA, spherePullA f p^2 := integral_nonneg fun _ => sq_nonneg _
  have nB : 0 ≤ ∫ p in costaRectangleB, spherePullA f p^2 := integral_nonneg fun _ => sq_nonneg _
  have mA := mul_nonneg hκ.le nA
  have mB := mul_nonneg hκ.le nB
  have hc : c = 0 := pow_eq_zero_iff two_ne_zero |>.mp
    (le_antisymm (by linarith [eB.1]) (sq_nonneg c))
  have hfu : f = u := by funext z; simp only [f]; rw [hc]; ring
  rw [hfu] at eA eB hform nA nB mA mB
  rw [hc] at hform
  have zA : ∫ p in costaRectangleA, spherePullA u p^2 ≤ 0 := by
    by_contra h
    have := mul_pos hκ (not_le.mp h)
    linarith [eB.1]
  have zB : ∫ p in costaRectangleB, spherePullA u p^2 = 0 := by
    refine le_antisymm ?_ nB
    by_contra h
    have := mul_pos hκ (not_le.mp h)
    linarith [eB.1]
  refine ⟨zero_of_integral_sq hAo ((continuousOn_pullA hu1).mono hAs)
    (form_integrable_A hAo.measurableSet hAs hu1).1 zA, zero_of_integral_sq hBo
    (hu.continuous.comp_continuousOn (continuousOn_sphereInv.mono hBs))
    (form_eq hV hVJ hBo.measurableSet hBs hu1).1 (eB.2.trans_eq (by rw [zB, mul_zero]))⟩

end SteklovLean.Costa
