module

public import Mathlib.MeasureTheory.Function.L2Space
public import SteklovLean.Costa.InputFree.LineInequality

@[expose] public section

/-!
# The Legendre inequality on a rectangle

On an interval the variance of a function is bounded by the integral of its squared derivative
with the weight `(b-a)(τ-a)(b-τ)/2`. In the coordinates `(t, α)` of the sphere this gives the
bound for the second variation on a lune.
-/

noncomputable section
namespace SteklovLean.Costa.InputFree
open MeasureTheory Set
open scoped ENNReal

theorem integrableOn_Ioo_of_bounded {f : ℝ → ℝ} {a b C : ℝ} (hf : ContinuousOn f (Ioo a b))
    (hC : ∀ x ∈ Ioo a b, |f x| ≤ C) : IntegrableOn f (Ioo a b) :=
  IntegrableOn.of_bound (by simp) (hf.aestronglyMeasurable measurableSet_Ioo) C
    ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall hC))

/-- **The variance on an interval.** -/
theorem line_variance {a b C : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hc : ContinuousOn f' (Ioo a b))
    (hC : ∀ x ∈ Ioo a b, |f x| ≤ C)
    (hi : IntegrableOn (fun τ => (b-a)*(τ-a)*(b-τ)/2 * f' τ^2) (Ioo a b)) :
    (b-a) * (∫ x in Ioo a b, f x^2) - (∫ x in Ioo a b, f x)^2 ≤
      ∫ τ in Ioo a b, (b-a)*(τ-a)*(b-τ)/2 * f' τ^2 := by
  have hfc : ContinuousOn f (Ioo a b) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  let μ := (volume : Measure ℝ).restrict (Ioo a b)
  have hf1 : Integrable f μ := integrableOn_Ioo_of_bounded hfc hC
  have hf2 : Integrable (fun x => f x^2) μ :=
    integrableOn_Ioo_of_bounded (C := C^2) (hfc.pow 2) fun x hx => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC x hx) 2
  have hμ : μ.real univ = b - a := by
    simp [μ, Measure.real, hab.le]
  have hprod : Integrable (fun p : ℝ × ℝ => (f p.1 - f p.2)^2) (μ.prod μ) := by
    have h1 : Integrable (fun p : ℝ × ℝ => f p.1^2) (μ.prod μ) := hf2.comp_fst μ
    have h2 : Integrable (fun p : ℝ × ℝ => f p.2^2) (μ.prod μ) := hf2.comp_snd μ
    have h3 := hf1.mul_prod hf1
    refine ((h1.add h2).sub (h3.const_mul 2)).congr (.of_forall fun p => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hval : ∫ p, (f p.1 - f p.2)^2 ∂(μ.prod μ) =
      2 * ((b-a) * (∫ x, f x^2 ∂μ) - (∫ x, f x ∂μ)^2) := by
    rw [integral_prod _ hprod]
    have h1 (x : ℝ) : ∫ y, (f x - f y)^2 ∂μ =
        (b-a) * f x^2 - 2 * f x * (∫ y, f y ∂μ) + ∫ y, f y^2 ∂μ := by
      have : (fun y => (f x - f y)^2) = fun y => (f x^2 - 2 * f x * f y) + f y^2 := by
        funext y; ring
      have i1 : Integrable (fun y => f x^2 - 2 * f x * f y) μ :=
        (integrable_const _).sub (hf1.const_mul _)
      have i2 : Integrable (fun y => 2 * f x * f y) μ := hf1.const_mul _
      rw [this, integral_add i1 hf2, integral_sub (integrable_const _) i2, integral_const, hμ,
        integral_const_mul, smul_eq_mul]
    simp only [h1]
    have i1 : Integrable (fun x => (b-a) * f x^2) μ := hf2.const_mul _
    have i2 : Integrable (fun x => 2 * f x * ∫ y, f y ∂μ) μ := (hf1.const_mul 2).mul_const _
    have i3 : Integrable (fun x => (b-a) * f x^2 - 2 * f x * ∫ y, f y ∂μ) μ := i1.sub i2
    rw [integral_add i3 (integrable_const _), integral_sub i1 i2, integral_const, hμ,
      integral_const_mul, integral_mul_const, integral_const_mul, smul_eq_mul]
    ring
  -- the double integral over the triangle
  let g : ℝ → ℝ≥0∞ := (Ioo a b).indicator fun τ => ENNReal.ofReal (f' τ^2)
  have hg : Measurable g := by
    have h1 : AEMeasurable (fun τ => ENNReal.ofReal (f' τ^2)) μ :=
      ((hc.pow 2).aemeasurable measurableSet_Ioo).ennreal_ofReal
    refine measurable_of_restrict_of_restrict_compl (s := Ioo a b) measurableSet_Ioo ?_ ?_
    · have : (Ioo a b).domRestrict g = fun x : Ioo a b => ENNReal.ofReal (f' x^2) := by
        funext x; simp [g, x.2]
      rw [this]
      exact (ENNReal.continuous_ofReal.comp ((hc.pow 2).domRestrict)).measurable
    · have : (Ioo a b)ᶜ.domRestrict g = fun _ => 0 := by
        funext x; exact indicator_of_notMem (show (x : ℝ) ∉ Ioo a b from x.2) (fun τ => ENNReal.ofReal (f' τ^2))
      rw [this]; exact measurable_const
  have htri := line_double (a := a) (b := b) (f := f) hg fun y x hy hyx hx => by
    refine (sq_sub_le_line hyx (fun τ hτ => hd τ ⟨hy.trans_le hτ.1, hτ.2.trans_lt hx⟩)
      (hc.mono fun τ hτ => ⟨hy.trans_le hτ.1, hτ.2.trans_lt hx⟩)).trans (le_of_eq ?_)
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioo fun τ hτ => ?_
    simp only [g]
    rw [indicator_of_mem (show τ ∈ Ioo a b from ⟨hy.trans hτ.1, hτ.2.trans hx⟩)]
  have hR : ∫⁻ τ in Ioo a b, ENNReal.ofReal ((b - a) * (τ - a) * (b - τ) / 2) * g τ =
      ENNReal.ofReal (∫ τ in Ioo a b, (b-a)*(τ-a)*(b-τ)/2 * f' τ^2) := by
    have hw : ∀ τ ∈ Ioo a b, 0 ≤ (b-a)*(τ-a)*(b-τ)/2 := fun τ hτ => by
      have := mul_nonneg (mul_nonneg (sub_pos.mpr hab).le (sub_pos.mpr hτ.1).le) (sub_pos.mpr hτ.2).le
      linarith
    rw [ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioo).mpr
      (.of_forall fun τ hτ => mul_nonneg (hw τ hτ) (sq_nonneg _)))]
    refine setLIntegral_congr_fun measurableSet_Ioo fun τ hτ => ?_
    simp only [g, indicator_of_mem hτ]
    rw [ENNReal.ofReal_mul (hw τ hτ)]
  rw [hR] at htri
  -- half of the square is the triangle
  let D : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal ((f p.1 - f p.2)^2)
  let T : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hT : MeasurableSet T := measurableSet_lt measurable_snd measurable_fst
  have hT' : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
  have hDm : AEMeasurable D (μ.prod μ) := hprod.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have h1 : ∫⁻ p in T, D p ∂(μ.prod μ) = ∫⁻ x in Ioo a b, ∫⁻ y in Ioo a x, D (x, y) := by
    rw [← lintegral_indicator hT, lintegral_prod _ (hDm.indicator hT)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have : (fun y => T.indicator D (x, y)) = (Iio x).indicator fun y => D (x, y) := by
      funext y; by_cases h : y < x <;> simp [T, indicator, h]
    simp only [this]
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    congr 2
    ext y; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hx.2⟩⟩
  have h2 : ∫⁻ p in {p : ℝ × ℝ | p.1 < p.2}, D p ∂(μ.prod μ) = ∫⁻ p in T, D p ∂(μ.prod μ) := by
    rw [← lintegral_indicator hT, ← lintegral_indicator hT', ← lintegral_prod_swap]
    refine lintegral_congr fun p => ?_
    have hs : D p.swap = D p := by simp only [D, Prod.fst_swap, Prod.snd_swap]; congr 1; ring
    by_cases h : p.1 < p.2 <;> simp [T, indicator, hs]
  have h3 : ∫⁻ p, D p ∂(μ.prod μ) ≤ 2 * ∫⁻ p in T, D p ∂(μ.prod μ) := by
    have hz : ∀ p, D p ≤ T.indicator D p + {p : ℝ × ℝ | p.1 < p.2}.indicator D p := by
      intro p
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · simp [T, indicator, h]
      · have : D p = 0 := by simp [D, h]
        rw [this]; exact zero_le
      · simp [T, indicator, h]
    refine (lintegral_mono hz).trans ?_
    rw [lintegral_add_left' (hDm.indicator hT), lintegral_indicator hT, lintegral_indicator hT', h2,
      two_mul]
  have h4 : ENNReal.ofReal (∫ p, (f p.1 - f p.2)^2 ∂(μ.prod μ)) ≤
      ENNReal.ofReal (2 * ∫ τ in Ioo a b, (b-a)*(τ-a)*(b-τ)/2 * f' τ^2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hprod (.of_forall fun p => sq_nonneg _),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    refine h3.trans ?_
    rw [h1]
    gcongr
  have hnn : 0 ≤ ∫ τ in Ioo a b, (b-a)*(τ-a)*(b-τ)/2 * f' τ^2 :=
    setIntegral_nonneg measurableSet_Ioo fun τ hτ => mul_nonneg (by
      have := mul_nonneg (mul_nonneg (sub_pos.mpr hab).le (sub_pos.mpr hτ.1).le)
        (sub_pos.mpr hτ.2).le
      linarith) (sq_nonneg _)
  have h5 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h4
  rw [hval] at h5
  linarith

/-- The estimate of a function which tends to zero at the left end. -/
theorem line_dirichlet {a b : ℝ} {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hc : ContinuousOn f' (Ioo a b))
    (h0 : Filter.Tendsto f (nhdsWithin a (Ioi a)) (nhds 0))
    (hi : IntegrableOn (fun τ => f' τ^2) (Ioo a b)) {x : ℝ} (hx : x ∈ Ioo a b) :
    f x^2 ≤ (x - a) * ∫ τ in Ioo a b, f' τ^2 := by
  have hE : 0 ≤ ∫ τ in Ioo a b, f' τ^2 := integral_nonneg fun _ => sq_nonneg _
  have h1 : ∀ y ∈ Ioo a x, (f x - f y)^2 ≤ (x - a) * ∫ τ in Ioo a b, f' τ^2 := fun y hy => by
    have hs : Icc y x ⊆ Ioo a b := fun τ hτ => ⟨hy.1.trans_le hτ.1, hτ.2.trans_lt hx.2⟩
    have h := sq_sub_le_line hy.2 (fun τ hτ => hd τ (hs hτ)) (hc.mono hs)
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.mono_set (Ioo_subset_Icc_self.trans hs))
      (.of_forall fun _ => sq_nonneg _), ← ENNReal.ofReal_mul (sub_pos.mpr hy.2).le] at h
    have h2 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_pos.mpr hy.2).le
      (integral_nonneg fun _ => sq_nonneg _))).mp h
    refine h2.trans (mul_le_mul (by linarith [hy.1]) ?_ (integral_nonneg fun _ => sq_nonneg _)
      (by linarith [hx.1]))
    exact setIntegral_mono_set hi (.of_forall fun _ => sq_nonneg _)
      (Ioo_subset_Icc_self.trans hs).eventuallyLE
  have h3 : Filter.Tendsto (fun y => (f x - f y)^2) (nhdsWithin a (Ioi a)) (nhds ((f x - 0)^2)) :=
    (h0.const_sub (f x)).pow 2
  rw [sub_zero] at h3
  exact le_of_tendsto h3 (Filter.mem_of_superset (Ioo_mem_nhdsGT hx.1) h1)

section Rectangle
variable {c d C : ℝ} {F Ft Fa : ℝ × ℝ → ℝ}

/-- **The inequality on the rectangle for functions of mean zero.** -/
theorem rectangle_mean_zero (hcd : c < d)
    (hdt : ∀ t ∈ Ioo (-1:ℝ) 1, ∀ x ∈ Ioo c d, HasDerivAt (fun s => F (s, x)) (Ft (t, x)) t)
    (hda : ∀ t ∈ Ioo (-1:ℝ) 1, ∀ x ∈ Ioo c d, HasDerivAt (fun s => F (t, s)) (Fa (t, x)) x)
    (hF : ContinuousOn F (Ioo (-1) 1 ×ˢ Ioo c d))
    (hFt : ContinuousOn Ft (Ioo (-1) 1 ×ˢ Ioo c d)) (hFa : ContinuousOn Fa (Ioo (-1) 1 ×ˢ Ioo c d))
    (hC : ∀ p ∈ Ioo (-1:ℝ) 1 ×ˢ Ioo c d, |F p| ≤ C)
    (hit : IntegrableOn (fun p => (1 - p.1^2) * Ft p^2) (Ioo (-1) 1 ×ˢ Ioo c d))
    (hia : IntegrableOn (fun p => Fa p^2) (Ioo (-1) 1 ×ˢ Ioo c d))
    (h0 : ∫ p in Ioo (-1) 1 ×ˢ Ioo c d, F p = 0) :
    2 * ∫ p in Ioo (-1) 1 ×ˢ Ioo c d, F p^2 ≤
      (∫ p in Ioo (-1) 1 ×ˢ Ioo c d, (1 - p.1^2) * Ft p^2) +
        (d-c)^2/4 * ∫ p in Ioo (-1) 1 ×ˢ Ioo c d, Fa p^2 := by
  let ν := (volume : Measure ℝ).restrict (Ioo c d)
  let m₁ := (volume : Measure ℝ).restrict (Ioo (-1) 1)
  have hP : (volume : Measure (ℝ × ℝ)).restrict (Ioo (-1) 1 ×ˢ Ioo c d) = m₁.prod ν := by
    rw [Measure.prod_restrict]; rfl
  have hm : MeasurableSet (Ioo (-1:ℝ) 1 ×ˢ Ioo c d) := measurableSet_Ioo.prod measurableSet_Ioo
  have hL : 0 < d - c := sub_pos.mpr hcd
  have hν : ν.real univ = d - c := by simp [ν, Measure.real, hcd.le]
  have hμ : (m₁).real univ = 2 := by simp [m₁, Measure.real]; norm_num
  have hC0 : 0 ≤ C := (abs_nonneg _).trans
    (hC (0, (c+d)/2) ⟨by norm_num, by constructor <;> simp only <;> linarith⟩)
  have hae : ∀ᵐ p ∂(m₁.prod ν), |F p| ≤ C := by
    rw [← hP]; exact (ae_restrict_iff' hm).mpr (.of_forall hC)
  have hFm : AEStronglyMeasurable F (m₁.prod ν) := by
    rw [← hP]; exact hF.aestronglyMeasurable hm
  have hF1 : Integrable F (m₁.prod ν) := .of_bound hFm C hae
  have hF2 : Integrable (fun p => F p^2) (m₁.prod ν) := .of_bound (hFm.pow 2) (C^2)
    (hae.mono fun p hp => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hp 2)
  rw [IntegrableOn, hP] at hit hia
  rw [hP] at h0 ⊢
  let M (x : ℝ) : ℝ := ∫ t, F (t, x) ∂m₁
  let N (t : ℝ) : ℝ := ∫ x, F (t, x) ∂ν
  have hN1 : Integrable N m₁ := hF1.integral_prod_left
  have hM1 : Integrable M ν := hF1.integral_prod_right
  have hIt : ∀ᵐ t ∂m₁, t ∈ Ioo (-1:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hIx : ∀ᵐ x ∂ν, x ∈ Ioo c d := ae_restrict_mem measurableSet_Ioo
  have hMC : ∀ᵐ x ∂ν, |M x| ≤ 2 * C := hIx.mono fun x hx => by
    have h := norm_integral_le_of_norm_le_const (μ := m₁) (f := fun t => F (t, x)) (C := C)
      (hIt.mono fun t ht => hC (t, x) ⟨ht, hx⟩)
    rw [hμ] at h
    linarith [show ‖∫ t, F (t, x) ∂m₁‖ = |M x| from rfl]
  have hNC : ∀ᵐ t ∂m₁, |N t| ≤ (d-c) * C := hIt.mono fun t ht => by
    have h := norm_integral_le_of_norm_le_const (μ := ν) (f := fun x => F (t, x)) (C := C)
      (hIx.mono fun x hx => hC (t, x) ⟨ht, hx⟩)
    rw [hν] at h
    linarith [show ‖∫ x, F (t, x) ∂ν‖ = |N t| from rfl]
  have hM2 : Integrable (fun x => M x^2) ν := .of_bound (hM1.aestronglyMeasurable.pow 2)
    ((2*C)^2) (hMC.mono fun p hp => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hp 2)
  have hN2 : Integrable (fun t => N t^2) m₁ := .of_bound (hN1.aestronglyMeasurable.pow 2)
    (((d-c)*C)^2) (hNC.mono fun p hp => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hp 2)
  -- the inequality in `t`
  have s1 : 2 * (∫ p, F p^2 ∂(m₁.prod ν)) - ∫ x, M x^2 ∂ν ≤
      ∫ p, (1 - p.1^2) * Ft p^2 ∂(m₁.prod ν) := by
    rw [integral_prod_symm _ hF2, integral_prod_symm _ hit, ← integral_const_mul,
      ← integral_sub (hF2.integral_prod_right.const_mul 2) hM2]
    refine integral_mono_ae ((hF2.integral_prod_right.const_mul 2).sub hM2)
      hit.integral_prod_right ?_
    filter_upwards [hIx, hit.prod_left_ae] with x hx hx2
    have hs : ContinuousOn (fun t => ((t, x) : ℝ × ℝ)) (Ioo (-1) 1) := by fun_prop
    have h := line_variance (a := -1) (b := 1) (C := C) (by norm_num)
      (fun t ht => hdt t ht x hx) (hFt.comp hs fun t ht => ⟨ht, hx⟩)
      (fun t ht => hC (t, x) ⟨ht, hx⟩)
      (by refine Integrable.congr hx2 (.of_forall fun t => ?_); simp only; ring)
    have he : (fun τ : ℝ => (1 - -1) * (τ - -1) * (1 - τ) / 2 * Ft (τ, x)^2) =
        fun τ => (1 - τ^2) * Ft (τ, x)^2 := by funext τ; ring
    rw [he] at h
    norm_num at h
    exact sub_le_iff_le_add.mpr h
  -- the inequality in `α`
  have s2 : (d-c) * (∫ p, F p^2 ∂(m₁.prod ν)) - ∫ t, N t^2 ∂m₁ ≤
      (d-c)^3/8 * ∫ p, Fa p^2 ∂(m₁.prod ν) := by
    rw [integral_prod _ hF2, integral_prod _ hia, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hF2.integral_prod_left.const_mul _) hN2]
    refine integral_mono_ae ((hF2.integral_prod_left.const_mul _).sub hN2)
      (hia.integral_prod_left.const_mul _) ?_
    filter_upwards [hIt, hia.prod_right_ae] with t ht ht2
    have hs : ContinuousOn (fun x => ((t, x) : ℝ × ℝ)) (Ioo c d) := by fun_prop
    have hc := hFa.comp hs fun x hx => ⟨ht, hx⟩
    have hw : ∀ x ∈ Ioo c d, |(d-c)*(x-c)*(d-x)/2| ≤ (d-c)^3/8 := fun x hx => by
      have h1 := mul_nonneg (mul_nonneg hL.le (sub_pos.mpr hx.1).le) (sub_pos.mpr hx.2).le
      rw [abs_of_nonneg (by linarith)]
      nlinarith [mul_nonneg hL.le (sq_nonneg (2*x-c-d))]
    have hi : IntegrableOn (fun x => (d-c)*(x-c)*(d-x)/2 * Fa (t, x)^2) (Ioo c d) :=
      Integrable.bdd_mul ht2 (by fun_prop)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall hw))
    have h := line_variance (C := C) hcd (fun x hx => hda t ht x hx) hc
      (fun x hx => hC (t, x) ⟨ht, hx⟩) hi
    refine h.trans ?_
    rw [← integral_const_mul]
    exact setIntegral_mono_on hi (ht2.const_mul _) measurableSet_Ioo fun x hx =>
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hw x hx)) (sq_nonneg _)
  -- the variance identity
  have s3 : ∫ x, M x^2 ∂ν ≤ 2 * (∫ p, F p^2 ∂(m₁.prod ν)) - 2/(d-c) * ∫ t, N t^2 ∂m₁ := by
    have hm0 : ∫ x, M x ∂ν = 0 := by rw [← integral_prod_symm _ hF1]; exact h0
    have hFM : Integrable (fun p : ℝ × ℝ => F p * M p.2) (m₁.prod ν) :=
      hF1.mul_bdd (c := 2*C) (hM1.aestronglyMeasurable.comp_snd)
        (Measure.quasiMeasurePreserving_snd.ae hMC)
    have hFN : Integrable (fun p : ℝ × ℝ => F p * N p.1) (m₁.prod ν) :=
      hF1.mul_bdd (c := (d-c)*C) (hN1.aestronglyMeasurable.comp_fst)
        (Measure.quasiMeasurePreserving_fst.ae hNC)
    have hMN : Integrable (fun p : ℝ × ℝ => N p.1 * M p.2) (m₁.prod ν) := hN1.mul_prod hM1
    have hMM : Integrable (fun p : ℝ × ℝ => M p.2^2) (m₁.prod ν) := hM2.comp_snd m₁
    have hNN : Integrable (fun p : ℝ × ℝ => N p.1^2) (m₁.prod ν) := hN2.comp_fst ν
    have v1 : ∫ p, F p * M p.2 ∂(m₁.prod ν) = ∫ x, M x^2 ∂ν := by
      rw [integral_prod_symm _ hFM]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [integral_mul_const]; exact (sq _).symm
    have v2 : ∫ p, F p * N p.1 ∂(m₁.prod ν) = ∫ t, N t^2 ∂m₁ := by
      rw [integral_prod _ hFN]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [integral_mul_const]; exact (sq _).symm
    have v3 : ∫ p, N p.1 * M p.2 ∂(m₁.prod ν) = 0 := by rw [integral_prod_mul, hm0, mul_zero]
    have v4 : ∫ p, M p.2^2 ∂(m₁.prod ν) = 2 * ∫ x, M x^2 ∂ν := by
      rw [integral_prod _ hMM]
      change ∫ _, (∫ x, M x^2 ∂ν) ∂m₁ = _
      rw [integral_const, hμ, smul_eq_mul]
    have v5 : ∫ p, N p.1^2 ∂(m₁.prod ν) = (d-c) * ∫ t, N t^2 ∂m₁ := by
      rw [integral_prod_symm _ hNN]
      change ∫ _, (∫ t, N t^2 ∂m₁) ∂ν = _
      rw [integral_const, hν, smul_eq_mul]
    have hn : 0 ≤ ∫ p, (F p - M p.2/2 - N p.1/(d-c))^2 ∂(m₁.prod ν) :=
      integral_nonneg fun _ => sq_nonneg _
    have he : (fun p : ℝ × ℝ => (F p - M p.2/2 - N p.1/(d-c))^2) = fun p =>
        ((((F p^2 + 1/4 * M p.2^2) + (1/(d-c)^2) * N p.1^2) - F p * M p.2) -
          (2/(d-c)) * (F p * N p.1)) + (1/(d-c)) * (N p.1 * M p.2) := by
      funext p; field_simp; ring
    have i1 := hF2.add (hMM.const_mul (1/4))
    have i2 := i1.add (hNN.const_mul (1/(d-c)^2))
    have i3 := i2.sub hFM
    have i4 := i3.sub (hFN.const_mul (2/(d-c)))
    simp only [Pi.add_def, Pi.sub_def] at i1 i2 i3 i4
    rw [he, integral_add i4 (hMN.const_mul _), integral_sub i3 (hFN.const_mul _),
      integral_sub i2 hFM, integral_add i1 (hNN.const_mul _), integral_add hF2 (hMM.const_mul _)] at hn
    simp only [integral_const_mul] at hn
    rw [v1, v2, v3, v4, v5] at hn
    have e1 : 1/(d-c)^2 * ((d-c) * ∫ t, N t^2 ∂m₁) = 1/(d-c) * ∫ t, N t^2 ∂m₁ := by field_simp
    have e2 : 2/(d-c) * ∫ t, N t^2 ∂m₁ = 2 * (1/(d-c) * ∫ t, N t^2 ∂m₁) := by ring
    rw [e1, e2] at hn
    rw [e2]
    linarith
  have s4 := mul_le_mul_of_nonneg_left s2 (show 0 ≤ 2/(d-c) by positivity)
  have e3 : 2/(d-c) * ((d-c) * (∫ p, F p^2 ∂(m₁.prod ν)) - ∫ t, N t^2 ∂m₁) =
      2 * (∫ p, F p^2 ∂(m₁.prod ν)) - 2/(d-c) * ∫ t, N t^2 ∂m₁ := by field_simp
  have e4 : 2/(d-c) * ((d-c)^3/8 * ∫ p, Fa p^2 ∂(m₁.prod ν)) =
      (d-c)^2/4 * ∫ p, Fa p^2 ∂(m₁.prod ν) := by field_simp; ring
  rw [e3, e4] at s4
  linarith

/-- **The inequality on the rectangle for functions vanishing on the side `α = c`.** -/
theorem rectangle_dirichlet (hcd : c < d)
    (hda : ∀ t ∈ Ioo (-1:ℝ) 1, ∀ x ∈ Ioo c d, HasDerivAt (fun s => F (t, s)) (Fa (t, x)) x)
    (hF : ContinuousOn F (Ioo (-1) 1 ×ˢ Ioo c d)) (hFa : ContinuousOn Fa (Ioo (-1) 1 ×ˢ Ioo c d))
    (hC : ∀ p ∈ Ioo (-1:ℝ) 1 ×ˢ Ioo c d, |F p| ≤ C)
    (hia : IntegrableOn (fun p => Fa p^2) (Ioo (-1) 1 ×ˢ Ioo c d))
    (h0 : ∀ t ∈ Ioo (-1:ℝ) 1, Filter.Tendsto (fun x => F (t, x)) (nhdsWithin c (Ioi c)) (nhds 0)) :
    ∫ p in Ioo (-1) 1 ×ˢ Ioo c d, F p^2 ≤
      (d-c)^2/2 * ∫ p in Ioo (-1) 1 ×ˢ Ioo c d, Fa p^2 := by
  let ν := (volume : Measure ℝ).restrict (Ioo c d)
  let m₁ := (volume : Measure ℝ).restrict (Ioo (-1) 1)
  have hP : (volume : Measure (ℝ × ℝ)).restrict (Ioo (-1) 1 ×ˢ Ioo c d) = m₁.prod ν := by
    rw [Measure.prod_restrict]; rfl
  have hm : MeasurableSet (Ioo (-1:ℝ) 1 ×ˢ Ioo c d) := measurableSet_Ioo.prod measurableSet_Ioo
  have hF2 : Integrable (fun p => F p^2) (m₁.prod ν) := by
    refine .of_bound (by rw [← hP]; exact (hF.pow 2).aestronglyMeasurable hm) (C^2) ?_
    rw [← hP]
    exact (ae_restrict_iff' hm).mpr (.of_forall fun p hp => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC p hp) 2)
  rw [IntegrableOn, hP] at hia
  rw [hP, integral_prod _ hF2, integral_prod _ hia, ← integral_const_mul]
  refine integral_mono_ae hF2.integral_prod_left (hia.integral_prod_left.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hia.prod_right_ae, hF2.prod_right_ae]
    with t ht ht2 ht3
  have hs : ContinuousOn (fun x => ((t, x) : ℝ × ℝ)) (Ioo c d) := by fun_prop
  have h1 : ∀ x ∈ Ioo c d, F (t, x)^2 ≤ (x-c) * ∫ y in Ioo c d, Fa (t, y)^2 := fun x hx =>
    line_dirichlet (fun x hx => hda t ht x hx) (hFa.comp hs fun x hx => ⟨ht, hx⟩) (h0 t ht) ht2 hx
  have hl : IntegrableOn (fun x : ℝ => x - c) (Ioo c d) :=
    ((continuous_id.sub continuous_const).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  refine (setIntegral_mono_on ht3 (hl.mul_const _) measurableSet_Ioo h1).trans (le_of_eq ?_)
  rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcd.le,
    intervalIntegral.integral_sub (by simp) (by simp), integral_id, intervalIntegral.integral_const,
    smul_eq_mul]
  congr 1; ring

end Rectangle

end SteklovLean.Costa.InputFree
