module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

@[expose] public section

/-!
# The Poincaré–Legendre inequality on an interval

If
`|f x - f y|² ≤ (x - y) ∫_y^x g`, then `∬ |f x - f y|² ≤ (b-a) ∫ (τ-a)(b-τ) g(τ)`.
On `(-1,1)` the weight is `2(1-τ²)`, which is the Legendre operator; the constant is sharp.
All integrals have values in `[0,∞]`, so no integrability is assumed.
-/

noncomputable section
namespace SteklovLean.Costa.InputFree
open MeasureTheory Set
open scoped ENNReal

theorem lintegral_Ioo_ofReal {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hφ : Continuous φ)
    (h0 : ∀ x ∈ Ioo a b, 0 ≤ φ x) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (φ x) = ENNReal.ofReal (∫ x in a..b, φ x) := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  exact (ofReal_integral_eq_lintegral_ofReal
    ((hφ.integrableOn_Icc (a := a) (b := b)).mono_set Ioo_subset_Icc_self)
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall h0))).symm

/-- The kernel of the double integral. -/
theorem line_kernel {a b τ : ℝ} (hτ : τ ∈ Ioo a b) :
    ∫⁻ x in Ioo τ b, ∫⁻ y in Ioo a τ, ENNReal.ofReal (x - y) =
      ENNReal.ofReal ((b - a) * (τ - a) * (b - τ) / 2) := by
  have h1 : ∀ x ∈ Ioo τ b, ∫⁻ y in Ioo a τ, ENNReal.ofReal (x - y) =
      ENNReal.ofReal ((τ - a) * x - (τ^2 - a^2)/2) := fun x hx => by
    rw [lintegral_Ioo_ofReal hτ.1.le (by fun_prop) fun y hy => by linarith [hx.1, hy.2]]
    congr 1
    rw [intervalIntegral.integral_sub (by simp) (by simp), intervalIntegral.integral_const,
      integral_id, smul_eq_mul]
  rw [setLIntegral_congr_fun measurableSet_Ioo h1,
    lintegral_Ioo_ofReal hτ.2.le (by fun_prop) fun x hx => by
      nlinarith [mul_pos (sub_pos.mpr hτ.1) (sub_pos.mpr hx.1), hτ.1]]
  congr 1
  rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x : ℝ => (τ - a) * x).intervalIntegrable _ _) (by simp),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **The Poincaré–Legendre inequality** in double integral form. -/
theorem line_double {a b : ℝ} {f : ℝ → ℝ} {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (h : ∀ y x, a < y → y < x → x < b →
      ENNReal.ofReal ((f x - f y)^2) ≤ ENNReal.ofReal (x - y) * ∫⁻ τ in Ioo y x, g τ) :
    ∫⁻ x in Ioo a b, ∫⁻ y in Ioo a x, ENNReal.ofReal ((f x - f y)^2) ≤
      ∫⁻ τ in Ioo a b, ENNReal.ofReal ((b - a) * (τ - a) * (b - τ) / 2) * g τ := by
  let S : Set (ℝ × ℝ × ℝ) := Ioo a b ×ˢ Ioo a b ×ˢ Ioo a b ∩
    ({p | p.2.1 < p.2.2} ∩ {p | p.2.2 < p.1})
  let K : ℝ → ℝ → ℝ → ℝ≥0∞ := fun x y τ =>
    S.indicator (fun p => ENNReal.ofReal (p.1 - p.2.1) * g p.2.2) (x, y, τ)
  have hS : MeasurableSet S :=
    (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)).inter
      ((measurableSet_lt (f := fun p : ℝ × ℝ × ℝ => p.2.1) (g := fun p => p.2.2)
        (by fun_prop) (by fun_prop)).inter
        (measurableSet_lt (f := fun p : ℝ × ℝ × ℝ => p.2.2) (g := fun p => p.1)
          (by fun_prop) (by fun_prop)))
  have hK : Measurable fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2 :=
    Measurable.indicator (by fun_prop) hS
  have hin {x y τ : ℝ} (h : (x, y, τ) ∈ S) : K x y τ = ENNReal.ofReal (x - y) * g τ :=
    indicator_of_mem h _
  have hout {x y τ : ℝ} (h : (x, y, τ) ∉ S) : K x y τ = 0 := indicator_of_notMem h _
  have e1 : ∫⁻ x in Ioo a b, ∫⁻ y in Ioo a x, ENNReal.ofReal ((f x - f y)^2) ≤
      ∫⁻ x, ∫⁻ y, ∫⁻ τ, K x y τ := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ Ioo a b
    · rw [indicator_of_mem hx, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_mono fun y => ?_
      by_cases hy : y ∈ Ioo a x
      · rw [indicator_of_mem hy]
        refine (h y x hy.1 hy.2 hx.2).trans (le_of_eq ?_)
        rw [← lintegral_const_mul _ hg, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun τ => ?_
        by_cases ht : τ ∈ Ioo y x
        · rw [indicator_of_mem ht]
          exact (hin ⟨⟨hx, ⟨hy.1, hy.2.trans hx.2⟩,
            ⟨hy.1.trans ht.1, ht.2.trans hx.2⟩⟩, ht.1, ht.2⟩).symm
        · rw [indicator_of_notMem ht]
          exact (hout fun hn => ht ⟨hn.2.1, hn.2.2⟩).symm
      · rw [indicator_of_notMem hy]; exact zero_le
    · rw [indicator_of_notMem hx]; exact zero_le
  have e2 : ∫⁻ x, ∫⁻ y, ∫⁻ τ, K x y τ = ∫⁻ τ, ∫⁻ x, ∫⁻ y, K x y τ := by
    have h1 (x : ℝ) : ∫⁻ y, ∫⁻ τ, K x y τ = ∫⁻ τ, ∫⁻ y, K x y τ :=
      lintegral_lintegral_swap (hK.comp (by fun_prop : Measurable fun q : ℝ × ℝ => (x, q.1, q.2))).aemeasurable
    simp only [h1]
    refine lintegral_lintegral_swap ?_
    exact (Measurable.lintegral_prod_right'
      (f := fun q : (ℝ × ℝ) × ℝ => K q.1.1 q.2 q.1.2) (hK.comp (by fun_prop :
        Measurable fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2, q.1.2)))).aemeasurable
  refine e1.trans (e2.trans_le ?_)
  rw [← lintegral_indicator measurableSet_Ioo]
  refine lintegral_mono fun τ => ?_
  by_cases ht : τ ∈ Ioo a b
  · rw [indicator_of_mem ht, ← line_kernel ht, ← lintegral_mul_const _ (by
      exact Measurable.lintegral_prod_right' (f := fun q : ℝ × ℝ => ENNReal.ofReal (q.1 - q.2))
        (by fun_prop)), ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ Ioo τ b
    · rw [indicator_of_mem hx, ← lintegral_mul_const _ (by fun_prop),
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_mono fun y => ?_
      by_cases hy : y ∈ Ioo a τ
      · rw [indicator_of_mem hy]
        exact indicator_le_self _ _ _
      · rw [indicator_of_notMem hy]
        exact (hout fun hn => hy ⟨hn.1.2.1.1, hn.2.1⟩).le
    · rw [indicator_of_notMem hx]
      refine (lintegral_eq_zero_iff (hK.comp (by fun_prop :
        Measurable fun y : ℝ => (x, y, τ)))).mpr (Filter.Eventually.of_forall fun y => ?_) |>.le
      exact hout fun hn => hx ⟨hn.2.2, hn.1.1.2⟩
  · rw [indicator_of_notMem ht]
    refine (lintegral_eq_zero_iff (Measurable.lintegral_prod_right'
      (f := fun q : ℝ × ℝ => K q.1 q.2 τ) (hK.comp (by fun_prop :
        Measurable fun q : ℝ × ℝ => (q.1, q.2, τ))))).mpr (Filter.Eventually.of_forall fun x => ?_) |>.le
    refine (lintegral_eq_zero_iff (hK.comp (by fun_prop :
      Measurable fun y : ℝ => (x, y, τ)))).mpr (Filter.Eventually.of_forall fun y => ?_)
    exact hout fun hn => ht hn.1.2.2

/-- Cauchy–Schwarz: the hypothesis of `line_double` for a continuously differentiable function. -/
theorem sq_sub_le_line {f f' : ℝ → ℝ} {y x : ℝ} (hyx : y < x)
    (hd : ∀ τ ∈ Icc y x, HasDerivAt f (f' τ) τ) (hc : ContinuousOn f' (Icc y x)) :
    ENNReal.ofReal ((f x - f y)^2) ≤
      ENNReal.ofReal (x - y) * ∫⁻ τ in Ioo y x, ENNReal.ofReal (f' τ ^ 2) := by
  have hu : uIcc y x = Icc y x := uIcc_of_le hyx.le
  have hi : IntervalIntegrable f' volume y x := (hu ▸ hc).intervalIntegrable
  have hi2 : IntervalIntegrable (fun τ => f' τ ^ 2) volume y x :=
    (hu ▸ hc.pow 2 : ContinuousOn (fun τ => f' τ ^ 2) (uIcc y x)).intervalIntegrable
  have h1 : ∫ τ in y..x, f' τ = f x - f y :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (hu ▸ hd) hi
  have h2 : (f x - f y)^2 ≤ (x - y) * ∫ τ in y..x, f' τ ^ 2 := by
    set c := (f x - f y) / (x - y) with hcdef
    have hxy : 0 < x - y := sub_pos.mpr hyx
    have h3 : 0 ≤ ∫ τ in y..x, (f' τ - c)^2 :=
      intervalIntegral.integral_nonneg hyx.le fun _ _ => sq_nonneg _
    have h4 : ∫ τ in y..x, (f' τ - c)^2 =
        (∫ τ in y..x, f' τ ^ 2) - 2 * c * (f x - f y) + c^2 * (x - y) := by
      have : (fun τ => (f' τ - c)^2) = fun τ => (f' τ ^ 2 - 2 * c * f' τ) + c^2 := by
        funext τ; ring
      rw [this, intervalIntegral.integral_add (hi2.sub (hi.const_mul _)) (by simp),
        intervalIntegral.integral_sub hi2 (hi.const_mul _), intervalIntegral.integral_const_mul,
        h1, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have h5 : c * (x - y) = f x - f y := div_mul_cancel₀ _ hxy.ne'
    rw [h4] at h3
    nlinarith [mul_nonneg hxy.le h3]
  have h6 : ∫⁻ τ in Ioo y x, ENNReal.ofReal (f' τ ^ 2) =
      ENNReal.ofReal (∫ τ in y..x, f' τ ^ 2) := by
    rw [intervalIntegral.integral_of_le hyx.le, integral_Ioc_eq_integral_Ioo]
    exact (ofReal_integral_eq_lintegral_ofReal
      (((hc.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm
  rw [h6, ← ENNReal.ofReal_mul (sub_pos.mpr hyx).le]
  exact ENNReal.ofReal_le_ofReal h2

/-- `x ↦ 4x³ - 4e²x` is injective on the open quadrant `Re x > 0`, `Im x < 0`. -/
theorem cubic_injOn_quadrant (e : ℝ) :
    InjOn (fun x : ℂ => 4 * x^3 - 4 * (e:ℂ)^2 * x) {x | 0 < x.re ∧ x.im < 0} := by
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ h
  by_contra hne
  have h1 : x^2 + x*y + y^2 = (e:ℂ)^2 := by
    refine mul_left_cancel₀ (sub_ne_zero.mpr hne) ?_
    have h2 : 4 * x^3 - 4 * (e:ℂ)^2 * x = 4 * y^3 - 4 * (e:ℂ)^2 * y := h
    linear_combination h2 / 4
  have h3 := congrArg Complex.im h1
  simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    mul_zero, zero_mul, add_zero] at h3
  nlinarith [mul_pos hx (neg_pos.mpr hx'), mul_pos hy (neg_pos.mpr hy'),
    mul_pos hx (neg_pos.mpr hy'), mul_pos hy (neg_pos.mpr hx')]

end SteklovLean.Costa.InputFree
