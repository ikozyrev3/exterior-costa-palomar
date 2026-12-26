module

public import Mathlib.Analysis.Real.Pi.Bounds
public import SteklovLean.Costa.InputFree.RectangleInequality
public import SteklovLean.Costa.InputFree.SphereChange

@[expose] public section

/-!
# The quadratic form of the Jacobi operator on the two rectangles

`V` is any potential whose product with the Jacobian of `costaSphereInv` is `2`.
-/

noncomputable section
namespace SteklovLean.Costa
open Complex Set Metric Filter Topology MeasureTheory InputFree

/-- The square of the gradient. -/
def costaGradSq (f : ℂ → ℝ) (z : ℂ) : ℝ := (fderiv ℝ f z 1)^2 + (fderiv ℝ f z I)^2

/-- The derivatives of `f ∘ costaSphereInv` in the two coordinates. -/
def spherePullT (f : ℂ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ f (costaSphereInv p) (((1 / (1 - p.1^2) : ℝ) : ℂ) * costaSphereScale (costaSphereInv p))
def spherePullA (f : ℂ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ f (costaSphereInv p) (I * costaSphereScale (costaSphereInv p))

theorem hasDerivAt_pullT {f : ℂ → ℝ} (hf : Differentiable ℝ f) {p : ℝ × ℝ}
    (hp : p ∈ costaRectangleA ∪ costaRectangleB) :
    HasDerivAt (fun t : ℝ => f (costaSphereInv (t, p.2))) (spherePullT f p) p.1 :=
  HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => costaSphereInv (t, p.2)) p.1
    (hf (costaSphereInv p)).hasFDerivAt (hasDerivAt_sphereInv_fst hp)

theorem hasDerivAt_pullA {f : ℂ → ℝ} (hf : Differentiable ℝ f) {p : ℝ × ℝ}
    (hp : p ∈ costaRectangleA ∪ costaRectangleB) :
    HasDerivAt (fun x : ℝ => f (costaSphereInv (p.1, x))) (spherePullA f p) p.2 :=
  HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => costaSphereInv (p.1, x)) p.2
    (hf (costaSphereInv p)).hasFDerivAt (hasDerivAt_sphereInv_snd hp)

theorem continuousOn_sphereInv : ContinuousOn costaSphereInv (costaRectangleA ∪ costaRectangleB) :=
  fun _ hp => (hasFDerivAt_sphereInv hp).continuousAt.continuousWithinAt

theorem continuousOn_sphereScale :
    ContinuousOn (fun p => costaSphereScale (costaSphereInv p)) (costaRectangleA ∪ costaRectangleB) := by
  have h : ContinuousOn costaSphereScale costaTriangle := fun z hz => by
    have hr := costaTriangle_regular hz
    exact ((hasDerivAt_wpPrime_regular hr).continuousAt.div
      (((show ContinuousAt wp z from (squarePeriods.analyticOnNhd_weierstrassP z hr).continuousAt).pow 2 |>.const_mul 6).sub continuousAt_const)
      (right_ne_zero_of_mul (costaSquare_deriv_ne_zero hz))).continuousWithinAt
  exact h.comp continuousOn_sphereInv fun p hp => costaSphereInv_mem hp

theorem continuousOn_pullA {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) :
    ContinuousOn (spherePullA f) (costaRectangleA ∪ costaRectangleB) :=
  (((hf.continuous_fderiv one_ne_zero).continuousOn (s := univ)).comp continuousOn_sphereInv
    (mapsTo_univ _ _)).clm_apply (continuousOn_const.mul continuousOn_sphereScale)

theorem continuousOn_pullT {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) :
    ContinuousOn (spherePullT f) (costaRectangleA ∪ costaRectangleB) := by
  refine (((hf.continuous_fderiv one_ne_zero).continuousOn (s := univ)).comp continuousOn_sphereInv
    (mapsTo_univ _ _)).clm_apply (ContinuousOn.mul ?_ continuousOn_sphereScale)
  refine continuous_ofReal.comp_continuousOn (ContinuousOn.div continuousOn_const (by fun_prop) ?_)
  exact fun p hp => (one_sub_sq_pos (rectangle_fst hp)).ne'

theorem costaTriangle_subset_closed : costaTriangle ⊆ costaTriangleClosed :=
  fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩

theorem integrableOn_triangle_of_continuous {h : ℂ → ℝ} (hc : Continuous h) :
    IntegrableOn h costaTriangle :=
  (hc.continuousOn.integrableOn_compact isCompact_costaTriangleClosed).mono_set
    costaTriangle_subset_closed

theorem sphere_image_subset {R : Set (ℝ × ℝ)} (hs : R ⊆ costaRectangleA ∪ costaRectangleB) :
    costaSphereInv '' R ⊆ costaTriangle := by
  rintro _ ⟨p, hp, rfl⟩; exact costaSphereInv_mem (hs hp)

theorem continuous_costaGradSq {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (costaGradSq f) := by
  have := hf.continuous_fderiv one_ne_zero
  unfold costaGradSq
  fun_prop

section Form
variable {V : ℂ → ℝ} (hV : Continuous V)
  (hVJ : ∀ p ∈ costaRectangleA ∪ costaRectangleB, costaSphereJac p * V (costaSphereInv p) = 2)
  {R : Set (ℝ × ℝ)} (hR : MeasurableSet R) (hs : R ⊆ costaRectangleA ∪ costaRectangleB)
  {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f)
include hR hs hf

theorem form_integrable :
    IntegrableOn (fun p => (1 - p.1^2) * spherePullT f p^2) R ∧
    IntegrableOn (fun p => spherePullA f p^2 / (1 - p.1^2)) R := by
  have h := (integrableOn_sphere hR hs (costaGradSq f)).mp
    ((integrableOn_triangle_of_continuous (continuous_costaGradSq hf)).mono_set (sphere_image_subset hs))
  have hc1 : ContinuousOn (fun p : ℝ × ℝ => 1 - p.1^2) R := by fun_prop
  have hT := (continuousOn_pullT hf).mono hs
  have hA := (continuousOn_pullA hf).mono hs
  have hpos : ∀ p ∈ R, 0 < 1 - p.1^2 := fun p hp => one_sub_sq_pos (rectangle_fst (hs hp))
  constructor
  · refine Integrable.mono' h ((hc1.mul (hT.pow 2)).aestronglyMeasurable hR)
      ((ae_restrict_iff' hR).mpr (.of_forall fun p hp => ?_))
    have h0 := hpos p hp
    have h1 : 0 ≤ spherePullA f p^2 / (1 - p.1^2) := by positivity
    have h2 : 0 ≤ (1 - p.1^2) * spherePullT f p^2 := by positivity
    rw [Real.norm_of_nonneg h2, costaGradSq, costaGradient_mul_jac (hs hp)]
    exact le_add_of_nonneg_right h1
  · refine Integrable.mono' h (((hA.pow 2).div hc1 fun p hp => (hpos p hp).ne').aestronglyMeasurable hR)
      ((ae_restrict_iff' hR).mpr (.of_forall fun p hp => ?_))
    have h0 := hpos p hp
    have h1 : 0 ≤ spherePullA f p^2 / (1 - p.1^2) := by positivity
    have h2 : 0 ≤ (1 - p.1^2) * spherePullT f p^2 := by positivity
    rw [Real.norm_of_nonneg h1, costaGradSq, costaGradient_mul_jac (hs hp)]
    exact le_add_of_nonneg_left h2

theorem form_integrable_A :
    IntegrableOn (fun p => spherePullA f p^2) R ∧
      ∫ p in R, spherePullA f p^2 ≤ ∫ p in R, spherePullA f p^2 / (1 - p.1^2) := by
  have h := (form_integrable hR hs hf).2
  have hle : ∀ p ∈ R, spherePullA f p^2 ≤ spherePullA f p^2 / (1 - p.1^2) := fun p hp => by
    rw [le_div_iff₀ (one_sub_sq_pos (rectangle_fst (hs hp)))]
    nlinarith [mul_nonneg (sq_nonneg (spherePullA f p)) (sq_nonneg p.1)]
  have hi : IntegrableOn (fun p => spherePullA f p^2) R :=
    Integrable.mono' h ((((continuousOn_pullA hf).mono hs).pow 2).aestronglyMeasurable hR)
      ((ae_restrict_iff' hR).mpr (.of_forall fun p hp => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle p hp))
  exact ⟨hi, setIntegral_mono_on hi h hR hle⟩

include hV hVJ in
theorem form_eq :
    IntegrableOn (fun p => f (costaSphereInv p)^2) R ∧
    ∫ z in costaSphereInv '' R, (costaGradSq f z - V z * f z^2) =
      (∫ p in R, (1 - p.1^2) * spherePullT f p^2) + (∫ p in R, spherePullA f p^2 / (1 - p.1^2)) -
        2 * ∫ p in R, f (costaSphereInv p)^2 := by
  obtain ⟨h1, h2⟩ := form_integrable hR hs hf
  have h3 := (integrableOn_sphere hR hs (fun z => V z * f z^2)).mp
    ((integrableOn_triangle_of_continuous (hV.mul (hf.continuous.pow 2))).mono_set (sphere_image_subset hs))
  have h4 : IntegrableOn (fun p => 2 * f (costaSphereInv p)^2) R :=
    (integrableOn_congr_fun (fun p hp => by
      rw [← mul_assoc, hVJ p (hs hp)]) hR).mp h3
  have h5 : IntegrableOn (fun p => f (costaSphereInv p)^2) R := by
    refine (h4.const_mul (1/2)).congr (.of_forall fun p => ?_)
    simp only; ring
  refine ⟨h5, ?_⟩
  have h12 : IntegrableOn (fun p => (1 - p.1^2) * spherePullT f p^2 +
      spherePullA f p^2 / (1 - p.1^2)) R := h1.add h2
  rw [integral_sphere hR hs, ← integral_const_mul, ← integral_add h1 h2, ← integral_sub h12 h4]
  refine setIntegral_congr_fun hR fun p hp => ?_
  simp only [mul_sub]
  rw [← mul_assoc, hVJ p (hs hp), costaGradSq, costaGradient_mul_jac (hs hp)]
  rfl

end Form

theorem pull_bounded {f : ℂ → ℝ} (hf : Continuous f) :
    ∃ C, ∀ p ∈ costaRectangleA ∪ costaRectangleB, |f (costaSphereInv p)| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_costaTriangleClosed.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, fun p hp => hC _ (costaTriangle_subset_closed (costaSphereInv_mem hp))⟩

/-- The constant `1 - π²/16`. -/
def costaKappa : ℝ := 1 - Real.pi^2/16

theorem costaKappa_pos : 0 < costaKappa := by
  have h1 := Real.pi_pos
  have h2 := (show Real.pi < 4 by linarith [Real.pi_lt_d2])
  unfold costaKappa
  nlinarith

section Estimates
variable {V : ℂ → ℝ} (hV : Continuous V)
  (hVJ : ∀ p ∈ costaRectangleA ∪ costaRectangleB, costaSphereJac p * V (costaSphereInv p) = 2)
  {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f)
include hV hVJ hf

/-- **The estimate on the first rectangle.** -/
theorem form_A (h0 : ∫ p in costaRectangleA, f (costaSphereInv p) = 0) :
    costaKappa * ∫ p in costaRectangleA, spherePullA f p^2 ≤
      ∫ z in costaTriangleA, (costaGradSq f z - V z * f z^2) := by
  have hm : MeasurableSet costaRectangleA := measurableSet_Ioo.prod measurableSet_Ioo
  have hs : costaRectangleA ⊆ costaRectangleA ∪ costaRectangleB := subset_union_left
  obtain ⟨C, hC⟩ := pull_bounded hf.continuous
  have hd := hf.differentiable one_ne_zero
  have hA := form_integrable_A hm hs hf
  have h := rectangle_mean_zero (C := C) (F := fun p => f (costaSphereInv p)) (Ft := spherePullT f)
    (Fa := spherePullA f) (show Real.pi/2 < Real.pi by linarith [Real.pi_pos])
    (fun t ht x hx => hasDerivAt_pullT hd (p := (t, x)) (.inl ⟨ht, hx⟩))
    (fun t ht x hx => hasDerivAt_pullA hd (p := (t, x)) (.inl ⟨ht, hx⟩))
    (hf.continuous.comp_continuousOn (continuousOn_sphereInv.mono hs))
    ((continuousOn_pullT hf).mono hs) ((continuousOn_pullA hf).mono hs)
    (fun p hp => hC p (hs hp)) (form_integrable hm hs hf).1 hA.1 h0
  rw [← costaSphereInv_image_A, (form_eq hV hVJ hm hs hf).2, costaKappa]
  have e : (Real.pi - Real.pi/2)^2/4 = Real.pi^2/16 := by ring
  rw [e] at h
  change 2 * ∫ p in costaRectangleA, _ ≤ (∫ p in costaRectangleA, _) +
    _ * ∫ p in costaRectangleA, _ at h
  linarith [hA.2]

/-- **The estimate on the second rectangle.** -/
theorem form_B (h0 : ∀ t ∈ Ioo (-1:ℝ) 1,
      Tendsto (fun x => f (costaSphereInv (t, x))) (𝓝[>] (Real.pi/4)) (𝓝 0)) :
    costaKappa * (∫ p in costaRectangleB, spherePullA f p^2) ≤
        ∫ z in costaTriangleB, (costaGradSq f z - V z * f z^2) ∧
      ∫ p in costaRectangleB, f (costaSphereInv p)^2 ≤
        Real.pi^2/32 * ∫ p in costaRectangleB, spherePullA f p^2 := by
  have hm : MeasurableSet costaRectangleB := measurableSet_Ioo.prod measurableSet_Ioo
  have hs : costaRectangleB ⊆ costaRectangleA ∪ costaRectangleB := subset_union_right
  obtain ⟨C, hC⟩ := pull_bounded hf.continuous
  have hd := hf.differentiable one_ne_zero
  have hA := form_integrable_A hm hs hf
  have h := rectangle_dirichlet (C := C) (F := fun p => f (costaSphereInv p))
    (Fa := spherePullA f) (show Real.pi/4 < Real.pi/2 by linarith [Real.pi_pos])
    (fun t ht x hx => hasDerivAt_pullA hd (p := (t, x)) (.inr ⟨ht, hx⟩))
    (hf.continuous.comp_continuousOn (continuousOn_sphereInv.mono hs))
    ((continuousOn_pullA hf).mono hs)
    (fun p hp => hC p (hs hp)) hA.1 h0
  have e : (Real.pi/2 - Real.pi/4)^2/2 = Real.pi^2/32 := by ring
  rw [e] at h
  change ∫ p in costaRectangleB, _ ≤ _ * ∫ p in costaRectangleB, _ at h
  refine ⟨?_, h⟩
  rw [← costaSphereInv_image_B, (form_eq hV hVJ hm hs hf).2, costaKappa]
  have hT : 0 ≤ ∫ p in costaRectangleB, (1 - p.1^2) * spherePullT f p^2 :=
    setIntegral_nonneg hm fun p hp =>
      mul_nonneg (one_sub_sq_pos (rectangle_fst (hs hp))).le (sq_nonneg _)
  linarith [hA.2]

end Estimates

/-- The curve in the triangle on which `℘'²` is real has measure zero. -/
theorem integral_triangle_split {h : ℂ → ℝ} (hi : IntegrableOn h costaTriangle) :
    ∫ z in costaTriangle, h z = (∫ z in costaTriangleA, h z) + ∫ z in costaTriangleB, h z := by
  let N : Set ℂ := {z ∈ costaTriangle | (costaSquare z).im = 0}
  have hcont : ContinuousOn (fun z => (costaSquare z).im) costaTriangle :=
    continuous_im.comp_continuousOn (analyticOnNhd_costaSquare.continuousOn.mono
      fun _ h => costaTriangle_regular h)
  have hoA : IsOpen costaTriangleA := hcont.isOpen_inter_preimage isOpen_costaTriangle isOpen_Iio
  have hoB : IsOpen costaTriangleB := hcont.isOpen_inter_preimage isOpen_costaTriangle isOpen_Ioi
  have hline : volume {σ : ℂ | σ.im = 0} = 0 := by
    have hv := Complex.volume_preserving_equiv_real_prod.symm.measure_preimage_equiv {σ : ℂ | σ.im = 0}
    rw [← hv, show Complex.measurableEquivRealProd.symm ⁻¹' {σ : ℂ | σ.im = 0} =
      (univ : Set ℝ) ×ˢ ({0} : Set ℝ) by ext p; simp [Complex.measurableEquivRealProd],
      Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hN : volume N = 0 := by
    have hsub : N ⊆ costaSquareInv '' (costaSquare '' costaTriangle ∩ {σ | σ.im = 0}) :=
      fun z hz => ⟨costaSquare z, ⟨⟨z, hz.1, rfl⟩, hz.2⟩, costaSquareInv_apply hz.1⟩
    refine measure_mono_null hsub (MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      volume ?_ (measure_mono_null inter_subset_right hline))
    exact fun σ hσ => ((hasDerivAt_costaSquareInv hσ.1).differentiableAt.restrictScalars ℝ).differentiableWithinAt
  have hd : Disjoint costaTriangleA costaTriangleB :=
    disjoint_left.mpr fun z h1 h2 => lt_asymm h1.2 h2.2
  rw [← setIntegral_union hd hoB.measurableSet (hi.mono_set fun _ h => h.1) (hi.mono_set fun _ h => h.1)]
  refine setIntegral_congr_set ?_
  refine (ae_eq_set.mpr ⟨?_, ?_⟩)
  · refine measure_mono_null (fun z hz => ?_) hN
    refine ⟨hz.1, ?_⟩
    rcases lt_trichotomy (costaSquare z).im 0 with h | h | h
    · exact (hz.2 (.inl ⟨hz.1, h⟩)).elim
    · exact h
    · exact (hz.2 (.inr ⟨hz.1, h⟩)).elim
  · refine measure_mono_null (fun z hz => ?_) (measure_empty (μ := volume))
    rcases hz.1 with h | h <;> exact hz.2 h.1

end SteklovLean.Costa
