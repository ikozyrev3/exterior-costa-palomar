module

public import SteklovLean.Costa.ArticleConformalPullback
public import SteklovLean.Costa.InputFree.TriangleTest

@[expose] public section

/-!
# Unique continuation in the height

In the logarithmic coordinate `ζ = s + iα` with `℘'² = a² e^{2ζ}` a Jacobi field without angular
derivative solves a linear equation in `s`. It vanishes near the height where the triangle crosses
the curve on which `℘'²` is a negative number, hence everywhere.
-/

noncomputable section
namespace SteklovLean.Costa
open Complex Set Metric Filter Topology InnerProductSpace Laplacian

/-- `a² e^{2ζ}`. -/
def costaLogValue (ζ : ℂ) : ℂ := (costaA.re^2 : ℝ) * exp (2 * ζ)

def costaLogInv (ζ : ℂ) : ℂ := costaSquareInv (costaLogValue ζ)

/-- The height `(e^{2s}-1)/(e^{2s}+1)`. -/
def costaLogHeight (s : ℝ) : ℝ := (Real.exp (2*s) - 1) / (Real.exp (2*s) + 1)

theorem costaLogHeight_mem (s : ℝ) : costaLogHeight s ∈ Ioo (-1:ℝ) 1 := by
  have h := Real.exp_pos (2*s)
  constructor
  · rw [costaLogHeight, lt_div_iff₀ (by linarith)]; linarith
  · rw [costaLogHeight, div_lt_one (by linarith)]; linarith

theorem costaLogValue_eq (ζ : ℂ) : costaLogValue ζ = costaSphereValue (costaLogHeight ζ.re, ζ.im) := by
  have h := Real.exp_pos (2*ζ.re)
  have h1 : (1 + costaLogHeight ζ.re) / (1 - costaLogHeight ζ.re) = Real.exp (2*ζ.re) := by
    rw [costaLogHeight]; field_simp; ring
  rw [costaSphereValue, h1, costaLogValue, show 2 * ζ = ((2 * ζ.re : ℝ) : ℂ) + 2 * ζ.im * I by
    apply Complex.ext <;> simp, exp_add, ← ofReal_exp]
  push_cast; ring

theorem costaLogInv_eq (ζ : ℂ) : costaLogInv ζ = costaSphereInv (costaLogHeight ζ.re, ζ.im) := by
  rw [costaLogInv, costaLogValue_eq, costaSphereInv]

theorem hasDerivAt_logInv {ζ : ℂ} (h : costaLogValue ζ ∈ costaSquare '' costaTriangle) :
    HasDerivAt costaLogInv (costaSphereScale (costaLogInv ζ)) ζ := by
  have h1 : HasDerivAt costaLogValue (costaLogValue ζ * 2) ζ := by
    have := (((hasDerivAt_id ζ).const_mul 2).cexp).const_mul ((costaA.re^2 : ℝ) : ℂ)
    refine this.congr_deriv ?_
    simp only [costaLogValue, id]; ring
  refine ((hasDerivAt_costaSquareInv h).comp ζ h1).congr_deriv ?_
  have hd := costaSquare_deriv_ne_zero (costaSquareInv_mem h)
  have h4 := left_ne_zero_of_mul hd
  have h2 := right_ne_zero_of_mul hd
  have h3 := right_ne_zero_of_mul h4
  have h5 := costaSquare_inv h
  rw [costaSphereScale, costaLogInv]
  conv_lhs => rw [show costaLogValue ζ * 2 = costaSquare (costaSquareInv (costaLogValue ζ)) * 2 by rw [h5]]
  rw [costaSquare]
  field_simp

theorem continuous_costaLogValue : Continuous costaLogValue := by unfold costaLogValue; fun_prop

theorem analyticAt_logInv {ζ : ℂ} (h : costaLogValue ζ ∈ costaSquare '' costaTriangle) :
    AnalyticAt ℂ costaLogInv ζ := by
  have ho : IsOpen (costaLogValue ⁻¹' (costaSquare '' costaTriangle)) :=
    isOpen_costaSquare_image.preimage continuous_costaLogValue
  have hd : DifferentiableOn ℂ costaLogInv (costaLogValue ⁻¹' (costaSquare '' costaTriangle)) :=
    fun w hw => (hasDerivAt_logInv hw).differentiableAt.differentiableWithinAt
  exact hd.analyticAt (ho.mem_nhds h)

/-- Uniqueness for the linear equation `γ'' = -Wγ` with a bounded coefficient. -/
theorem linear_ode_zero {γ γ' W : ℝ → ℝ} {s₀ : ℝ} (hW : ∀ s, |W s| ≤ 2)
    (h1 : ∀ s, HasDerivAt γ (γ' s) s) (h2 : ∀ s, HasDerivAt γ' (-(W s * γ s)) s)
    (h0 : γ s₀ = 0) (h0' : γ' s₀ = 0) : ∀ s, γ s = 0 := by
  let v (s : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (q.2, -(W s * q.1))
  have hv : ∀ s, LipschitzOnWith 2 (v s) univ := fun s => by
    refine (LipschitzWith.of_dist_le_mul fun q r => ?_).lipschitzOnWith
    have hq1 : |q.1 - r.1| ≤ dist q r := by
      rw [Prod.dist_eq]; exact le_max_left _ _
    have hq2 : |q.2 - r.2| ≤ dist q r := by
      rw [Prod.dist_eq]; exact le_max_right _ _
    have hn : 0 ≤ dist q r := dist_nonneg
    rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · change |q.2 - r.2| ≤ 2 * dist q r
      linarith
    · change |-(W s * q.1) - -(W s * r.1)| ≤ 2 * dist q r
      rw [show -(W s * q.1) - -(W s * r.1) = -(W s * (q.1 - r.1)) by ring, abs_neg, abs_mul]
      exact mul_le_mul (hW s) hq1 (abs_nonneg _) (by norm_num)
  have h := ODE_solution_unique_univ (v := v) (s := fun _ => univ) (K := 2) (t₀ := s₀)
    (f := fun s => (γ s, γ' s)) (g := fun _ => ((0:ℝ), (0:ℝ))) hv
    (fun s => ⟨(h1 s).prodMk (h2 s), trivial⟩)
    (fun s => ⟨by
      refine (hasDerivAt_const s ((0:ℝ), (0:ℝ))).congr_deriv ?_
      exact Prod.ext (by simp [v]) (by simp [v]), trivial⟩) (by simp [h0, h0'])
  exact fun s => congrArg Prod.fst (congrFun h s)

/-- **Unique continuation.** -/
theorem kernel_continuation {V u : ℂ → ℝ}
    (hVJ : ∀ p ∈ costaRectangleA ∪ costaRectangleB, costaSphereJac p * V (costaSphereInv p) = 2)
    (hu : ContDiff ℝ 2 u) (hJ : ∀ z ∈ costaTriangle, Δ u z + V z * u z = 0)
    (hA : ∀ p ∈ costaRectangleA, spherePullA u p = 0)
    (hB : ∀ p ∈ costaRectangleB, u (costaSphereInv p) = 0) : ∀ z ∈ costaTriangle, u z = 0 := by
  have hπ := Real.pi_pos
  have hu1 := hu.differentiable two_ne_zero
  let f : ℂ → ℝ := u ∘ costaLogInv
  have hrect {ζ : ℂ} (h : ζ.im ∈ Ioo (Real.pi/2) Real.pi) :
      (costaLogHeight ζ.re, ζ.im) ∈ costaRectangleA := ⟨costaLogHeight_mem _, h⟩
  have hval {ζ : ℂ} (h : ζ.im ∈ Ioo (Real.pi/2) Real.pi) :
      costaLogValue ζ ∈ costaSquare '' costaTriangle := by
    rw [costaLogValue_eq]; exact costaSphereValue_mem (.inl (hrect h))
  have hf2 {ζ : ℂ} (h : costaLogValue ζ ∈ costaSquare '' costaTriangle) : ContDiffAt ℝ 2 f ζ :=
    hu.contDiffAt.comp ζ (analyticAt_logInv h).harmonicAt.1
  -- the angular derivative
  have hI {ζ : ℂ} (h : ζ.im ∈ Ioo (Real.pi/2) Real.pi) : fderiv ℝ f ζ I = 0 := by
    have h1 := (hasDerivAt_logInv (hval h)).hasFDerivAt.restrictScalars ℝ
    have h2 := ((hu1 (costaLogInv ζ)).hasFDerivAt.comp ζ h1).fderiv
    have h3 := hA _ (hrect h)
    rw [spherePullA, ← costaLogInv_eq] at h3
    change fderiv ℝ f ζ = _ at h2
    rw [h2]
    exact h3
  have hopen : IsOpen {ζ : ℂ | ζ.im ∈ Ioo (Real.pi/2) Real.pi} := isOpen_Ioo.preimage continuous_im
  -- the equation
  have hline (α s : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ) + α * I) 1 s :=
    (hasDerivAt_id s).ofReal_comp.add_const _
  have hvert (α s : ℝ) : HasDerivAt (fun α : ℝ => (s : ℂ) + α * I) I α := by
    have := ((hasDerivAt_id α).ofReal_comp.mul_const I).const_add (s : ℂ)
    simpa using this
  have him (s α : ℝ) : ((s : ℂ) + α * I).im = α := by simp
  have hre (s α : ℝ) : ((s : ℂ) + α * I).re = s := by simp
  have hcont {ζ : ℂ} (h : costaLogValue ζ ∈ costaSquare '' costaTriangle) : ContinuousAt f ζ :=
    (hf2 h).continuousAt
  have hode {α : ℝ} (hα : α ∈ Ioo (Real.pi/2) Real.pi) {s₀ : ℝ}
      (h0 : f (s₀ + α * I) = 0) (h0' : fderiv ℝ f (s₀ + α * I) 1 = 0) :
      ∀ s : ℝ, f (s + α * I) = 0 := by
    have hm (s : ℝ) : ((s : ℂ) + α * I).im ∈ Ioo (Real.pi/2) Real.pi := by rw [him]; exact hα
    refine linear_ode_zero (γ' := fun s : ℝ => fderiv ℝ f (s + α * I) 1)
      (W := fun s => 2 * (1 - costaLogHeight s^2)) (fun s => ?_) (fun s => ?_) (fun s => ?_) h0 h0'
    · have h := costaLogHeight_mem s
      have h1 := one_sub_sq_pos h
      rw [abs_of_pos (by linarith)]
      nlinarith [sq_nonneg (costaLogHeight s)]
    · exact HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s : ℂ) + α * I) (l := f) s
        ((hf2 (hval (hm s))).differentiableAt two_ne_zero).hasFDerivAt (hline α s)
    · have hz := hm s
      have h2 := hf2 (hval hz)
      have hd : DifferentiableAt ℝ (fun w => fderiv ℝ f w 1) ((s : ℂ) + α * I) :=
        ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
          (differentiableAt_const _)
      refine (hd.hasFDerivAt.comp_hasDerivAt s (hline α s)).congr_deriv ?_
      have hL := plane_laplacian_second h2
      have hz0 : fderiv ℝ (fun w => fderiv ℝ f w I) ((s : ℂ) + α * I) I = 0 := by
        have : (fun w => fderiv ℝ f w I) =ᶠ[𝓝 ((s : ℂ) + α * I)] fun _ => 0 := by
          filter_upwards [hopen.mem_nhds hz] with w hw using hI hw
        rw [this.fderiv_eq]; simp
      rw [hz0, add_zero] at hL
      rw [← hL, costaArticle_holomorphic_laplacian (analyticAt_logInv (hval hz)) hu.contDiffAt,
        (hasDerivAt_logInv (hval hz)).deriv]
      have hp := hrect hz
      have hJ' := hJ (costaLogInv ((s : ℂ) + α * I)) (costaSquareInv_mem (hval hz))
      have hV := hVJ _ (.inl hp)
      rw [← costaLogInv_eq, costaSphereJac, ← costaLogInv_eq] at hV
      simp only [hre] at hV
      have h1 := (one_sub_sq_pos (costaLogHeight_mem s)).ne'
      have hV' : ‖costaSphereScale (costaLogInv ((s : ℂ) + α * I))‖^2 * V (costaLogInv ((s : ℂ) + α * I)) =
          2 * (1 - costaLogHeight s^2) := by
        field_simp at hV; linarith
      rw [← hV']
      change _ = -(_ * u (costaLogInv ((s : ℂ) + α * I)))
      linear_combination ‖costaSphereScale (costaLogInv ((s : ℂ) + α * I))‖^2 * hJ'
  -- the crossing point
  have ha := pow_pos costaA_re_pos 2
  have hcross {z₀ : ℂ} (hz₀ : z₀ ∈ costaTriangle) (hS₀ : (costaSquare z₀).im = 0) :
      ∃ s₀ : ℝ, costaLogValue (s₀ + (Real.pi/2 : ℝ) * I) = costaSquare z₀ := by
    have hneg := costaSquare_re_neg hz₀ hS₀.ge
    refine ⟨Real.log (-(costaSquare z₀).re / costaA.re^2) / 2, ?_⟩
    have h1 : 2 * (((Real.log (-(costaSquare z₀).re / costaA.re^2) / 2 : ℝ) : ℂ) + (Real.pi/2 : ℝ) * I) =
        ((Real.log (-(costaSquare z₀).re / costaA.re^2) : ℝ) : ℂ) + Real.pi * I := by
      push_cast; ring
    rw [costaLogValue, h1, exp_add, exp_pi_mul_I, ← ofReal_exp,
      Real.exp_log (div_pos (neg_pos.mpr hneg) ha)]
    have h2 : costaSquare z₀ = ((costaSquare z₀).re : ℂ) := by
      apply Complex.ext <;> simp [hS₀]
    conv_rhs => rw [h2]
    have h3 : ((costaA.re : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr costaA_re_pos.ne'
    push_cast
    field_simp
  have hzero {s : ℝ} (hs : costaLogValue ((s : ℂ) + (Real.pi/2 : ℝ) * I) ∈ costaSquare '' costaTriangle) :
      f ((s : ℂ) + (Real.pi/2 : ℝ) * I) = 0 := by
    have hc := (hcont hs).tendsto.comp (hvert (Real.pi/2) s).continuousAt.tendsto
    refine tendsto_nhds_unique (hc.mono_left (nhdsWithin_le_nhds (s := Iio (Real.pi/2)))) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show Real.pi/4 < Real.pi/2 by linarith)] with x hx
    change 0 = u (costaLogInv ((s : ℂ) + x * I))
    rw [costaLogInv_eq, him, hre]
    exact (hB _ ⟨costaLogHeight_mem s, hx⟩).symm
  obtain ⟨z₀, hz₀, hS₀⟩ := exists_costaSquare_real
  obtain ⟨s₀, hv₀⟩ := hcross hz₀ hS₀
  -- the field vanishes on a neighbourhood of the crossing point above the cut
  have hopen' : IsOpen (costaLogValue ⁻¹' (costaSquare '' costaTriangle)) :=
    isOpen_costaSquare_image.preimage continuous_costaLogValue
  have hmem₀ : (s₀ : ℂ) + (Real.pi/2 : ℝ) * I ∈ costaLogValue ⁻¹' (costaSquare '' costaTriangle) := by
    rw [mem_preimage, hv₀]; exact ⟨z₀, hz₀, rfl⟩
  have hnear : ∀ᶠ s : ℝ in 𝓝 s₀, costaLogValue ((s : ℂ) + (Real.pi/2 : ℝ) * I) ∈ costaSquare '' costaTriangle :=
    (hline (Real.pi/2) s₀).continuousAt.eventually (hopen'.mem_nhds hmem₀)
  have hcut : ∀ᶠ s : ℝ in 𝓝 s₀, ∀ α ∈ Ioo (Real.pi/2) Real.pi, f ((s : ℂ) + α * I) = 0 := by
    filter_upwards [hnear] with s hs α hα
    have hc := (hcont hs).tendsto.comp (hvert (Real.pi/2) s).continuousAt.tendsto
    have hd : ∀ x ∈ Ioo (Real.pi/2) Real.pi, HasDerivAt (fun x : ℝ => f ((s : ℂ) + x * I)) 0 x :=
      fun x hx => by
        have hx' : ((s : ℂ) + x * I).im ∈ Ioo (Real.pi/2) Real.pi := by rw [him]; exact hx
        have := ((hf2 (hval hx')).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt x (hvert x s)
        rwa [hI hx'] at this
    have hcc : ContinuousOn (fun x : ℝ => f ((s : ℂ) + x * I)) (Icc (Real.pi/2) α) := fun x hx => by
      rcases hx.1.eq_or_lt with h | h
      · rw [← h]; exact ContinuousAt.continuousWithinAt hc
      · exact (hd x ⟨h, hx.2.trans_lt hα.2⟩).continuousAt.continuousWithinAt
    obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => f ((s : ℂ) + x * I)) (fun _ => 0)
      hα.1 hcc fun x hx => hd x ⟨hx.1, hx.2.trans hα.2⟩
    have h1 := (div_eq_zero_iff.mp he.symm).resolve_right (sub_pos.mpr hα.1).ne'
    rw [hzero hs, sub_zero] at h1
    exact h1
  have hall (s α : ℝ) (hα : α ∈ Ioo (Real.pi/2) Real.pi) : f ((s : ℂ) + α * I) = 0 := by
    have h0 : (fun s : ℝ => f ((s : ℂ) + α * I)) =ᶠ[𝓝 s₀] fun _ => 0 := hcut.mono fun s hs => hs α hα
    have hm : ((s₀ : ℂ) + α * I).im ∈ Ioo (Real.pi/2) Real.pi := by rw [him]; exact hα
    refine hode hα h0.eq_of_nhds ?_ s
    have h1 := ((hf2 (hval hm)).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt s₀ (hline α s₀)
    exact h1.unique ((hasDerivAt_const s₀ (0:ℝ)).congr_of_eventuallyEq h0)
  intro z hz
  rcases lt_trichotomy (costaSquare z).im 0 with h | h | h
  · obtain ⟨p, hp, he⟩ := costaSphereInv_image_A.ge ⟨hz, h⟩
    have h1 : 0 < (1 + p.1) / (1 - p.1) := div_pos (by linarith [hp.1.1]) (by linarith [hp.1.2])
    have h2 := hall (Real.log ((1 + p.1) / (1 - p.1)) / 2) p.2 hp.2
    change u (costaLogInv _) = 0 at h2
    have h3 : costaLogHeight (Real.log ((1 + p.1) / (1 - p.1)) / 2) = p.1 := by
      rw [costaLogHeight, mul_div_cancel₀ _ two_ne_zero, Real.exp_log h1]
      have : 1 - p.1 ≠ 0 := by linarith [hp.1.2]
      field_simp; ring
    rw [costaLogInv_eq, him, hre, h3] at h2
    rw [← he]; exact h2
  · obtain ⟨s, hs⟩ := hcross hz h
    have h1 := hzero (s := s) (by rw [hs]; exact ⟨z, hz, rfl⟩)
    change u (costaLogInv _) = 0 at h1
    rwa [costaLogInv, hs, costaSquareInv_apply hz] at h1
  · obtain ⟨p, hp, he⟩ := costaSphereInv_image_B.ge ⟨hz, h⟩
    rw [← he]; exact hB p hp

end SteklovLean.Costa
