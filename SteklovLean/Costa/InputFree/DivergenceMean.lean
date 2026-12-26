module

public import SteklovLean.Costa.SchauderMean

@[expose] public section

/-!
# The mean value estimate for a source in divergence form

For a function `w` of class `C¹` with
`Δw = div F` in the weak sense, the difference between `w x` and its radial average is bounded by
the supremum of `F`. No regularity of `F` is used, so an odd reflection of `F` may jump.
In two dimensions the second derivatives of `u` are determined by the gradient of `β·∇u` and `Δu`.
-/

noncomputable section
namespace SteklovLean.Costa.InputFree
open Set Metric MeasureTheory
open scoped ContDiff

/-- The weak equation `Δw = div F`, tested with functions supported in the ball. -/
def WeakDivergence (w : ℂ → ℝ) (F : ℂ → ℂ →L[ℝ] ℝ) (x : ℂ) (r : ℝ) : Prop :=
  ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ closedBall x r →
    ∫ z, (fderiv ℝ w z 1 * fderiv ℝ φ z 1 + fderiv ℝ w z Complex.I * fderiv ℝ φ z Complex.I) =
      ∫ z, (F z 1 * fderiv ℝ φ z 1 + F z Complex.I * fderiv ℝ φ z Complex.I)

theorem clm_plane (L : ℂ →L[ℝ] ℝ) (y : ℂ) : L y = y.re * L 1 + y.im * L Complex.I := by
  conv_lhs => rw [show y = y.re • (1:ℂ) + y.im • Complex.I by
    apply Complex.ext <;> simp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem radialMean_deriv_weak {w : ℂ → ℝ} {F : ℂ → ℂ →L[ℝ] ℝ} {x : ℂ}
    (hF : WeakDivergence w F x 1) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∫ y, radialPhi y * fderiv ℝ w (x + t • y) y = ∫ y, radialPhi y * F (x + t • y) y := by
  let φ : ℂ → ℝ := fun z => radialTheta (-(t⁻¹ • x) + t⁻¹ • z)
  have hφ : ContDiff ℝ ∞ φ := radialTheta_smooth.comp (scaled_contDiff _ _)
  have harg (y : ℂ) : -(t⁻¹ • x) + t⁻¹ • (x + t • y) = y := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]; abel
  have hs : tsupport φ ⊆ closedBall x 1 := by
    refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    by_contra hn
    refine hz (radialTheta_zero fun h => hn ?_)
    rw [mem_closedBall_zero_iff, show -(t⁻¹ • x) + t⁻¹ • z = t⁻¹ • (z - x) by
      rw [smul_sub]; abel, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht).le,
      inv_mul_le_iff₀ ht] at h
    rw [mem_closedBall, dist_eq_norm]; linarith
  have hd (y v : ℂ) : fderiv ℝ φ (x + t • y) v =
      -(t⁻¹ * (radialPhi y * (y.re * v.re + y.im * v.im))) := by
    have h := fderiv_scaled (f := radialTheta) (x := -(t⁻¹ • x)) (z := x + t • y) (t := t⁻¹)
      (radialTheta_smooth.differentiable (by simp) _)
    change fderiv ℝ φ (x + t • y) = _ at h
    rw [h, harg, _root_.smul_apply, radialTheta_fderiv, smul_eq_mul]; ring
  have key (L : ℂ → ℂ →L[ℝ] ℝ) :
      ∫ y, radialPhi y * L (x + t • y) y = -(t * (|(t ^ 2)⁻¹| *
        ∫ z, (L z 1 * fderiv ℝ φ z 1 + L z Complex.I * fderiv ℝ φ z Complex.I))) := by
    have h1 := Measure.integral_comp_smul (volume : Measure ℂ)
      (fun z => L (x + z) 1 * fderiv ℝ φ (x + z) 1 +
        L (x + z) Complex.I * fderiv ℝ φ (x + z) Complex.I) t
    rw [Complex.finrank_real_complex, smul_eq_mul, integral_add_left_eq_self
      (fun z => L z 1 * fderiv ℝ φ z 1 + L z Complex.I * fderiv ℝ φ z Complex.I) x] at h1
    rw [← h1, ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [hd, clm_plane (L (x + t • y)) y]
    simp
    field_simp
    ring
  rw [key, key, hF φ hφ hs]

/-- **The mean value estimate.** -/
theorem radialMean_sub_le_weak {w : ℂ → ℝ} (hw : ContDiff ℝ 1 w) {F : ℂ → ℂ →L[ℝ] ℝ} {x : ℂ}
    (hF : WeakDivergence w F x 1) {G : ℝ} (hG : ∀ y ∈ closedBall x 1, ‖F y‖ ≤ G) :
    |radialMean w x 1 - (∫ y, radialPhi y) * w x| ≤ G * ∫ y, |radialPhi y| := by
  have hd := radialMean_hasDerivAt hw x
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (radialMean w x) _ (zero_lt_one' ℝ)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t _ => hd t
  have h0 : radialMean w x 0 = (∫ y, radialPhi y) * w x := by
    rw [radialMean, ← integral_mul_const]; simp
  rw [sub_zero, div_one, h0, radialMean_deriv_weak hF ht.1 ht.2.le] at he
  rw [← he, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    ((radialPhi_smooth.continuous.abs.integrable_of_hasCompactSupport
      radialPhi_compact.abs).const_mul G) (.of_forall fun y => ?_)
  by_cases hy : y ∈ closedBall (0:ℂ) 1
  · have hy1 := mem_closedBall_zero_iff.mp hy
    have hm : x + t • y ∈ closedBall x 1 := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1.le]
      nlinarith [ht.1, ht.2, norm_nonneg y]
    have h1 := (F (x + t • y)).le_opNorm y
    have h2 := hG _ hm
    rw [norm_mul, Real.norm_eq_abs (radialPhi y), mul_comm G]
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) (abs_nonneg _)
    nlinarith [norm_nonneg (F (x + t • y)), norm_nonneg y]
  · simp [radialPhi_zero hy]

/-- In two dimensions `D²u` is determined by `∇(β·∇u)` and `Δu`. -/
theorem hessian_from_oblique {b₁ b₂ p q r m n f : ℝ} (hm : b₁ * p + b₂ * q = m)
    (hn : b₁ * q + b₂ * r = n) (hf : p + r = f) :
    (b₁^2 + b₂^2) * p = b₁ * m - b₂ * n + b₂^2 * f ∧
    (b₁^2 + b₂^2) * q = b₂ * m + b₁ * n - b₁ * b₂ * f ∧
    (b₁^2 + b₂^2) * r = b₂ * n - b₁ * m + b₁^2 * f := by
  subst hm hn hf
  refine ⟨?_, ?_, ?_⟩ <;> ring

end SteklovLean.Costa.InputFree
