module

public import SteklovLean.Costa.CostaIndexGlobalCutoff
public import SteklovLean.Costa.CostaSecondVariationPairing

@[expose] public section

/-! # Exact second-variation change under a Costa cutoff

This module records the product-rule identity for the actual Costa
second-variation density and form. It is the analytic bridge between the
negative test space on the punctured Costa surface and the small-capacity
cutoff estimates at its saddle. The gradient, curvature potential, carrier,
and area measure are the actual geometric ones.
-/

noncomputable section

namespace SteklovLean.Costa

open Bundle Manifold MeasureTheory
open scoped ContDiff

local notation "J" => 𝓘(ℝ, ℂ)

local instance costaIndexCutoffRiemannianBundle :
    RiemannianBundle (fun q : costaRegularTorusOpen => TangentSpace J q) :=
  costaIntrinsicRiemannianBundle

local instance costaIndexCutoffContinuousRiemannianBundle :
    IsContinuousRiemannianBundle ℂ (fun q : costaRegularTorusOpen => TangentSpace J q) := by
  exact costaIntrinsicContinuousRiemannianBundle

/-- The metric gradient product rule for scalar fields on the actual Costa
regular carrier. -/
theorem costaIndex_grad_mul
    (f g : costaRegularTorusOpen → ℝ)
    (hf : ContMDiff J 𝓘(ℝ, ℝ) 1 f)
    (hg : ContMDiff J 𝓘(ℝ, ℝ) 1 g)
    (q : costaRegularTorusOpen) :
    SteklovLean.ContGrad.grad J (fun x => f x * g x) q =
      f q • SteklovLean.ContGrad.grad J g q +
        g q • SteklovLean.ContGrad.grad J f q := by
  apply ext_inner_right ℝ
  intro w
  have hfg : (fun x => f x * g x) = f * g := rfl
  have hderiv := mvfderiv_mul (hf.mdifferentiable (by norm_num) q)
    (hg.mdifferentiable (by norm_num) q)
  have hderivAt := congrArg (fun D => D w) hderiv
  rw [← SteklovLean.ContGrad.mvfderiv_eq_inner_grad J (fun x => f x * g x) q w,
    hfg, hderivAt]
  simp only [add_apply, smul_apply,
    smul_eq_mul, SteklovLean.ContGrad.mvfderiv_eq_inner_grad,
    inner_add_left, real_inner_smul_left]

set_option maxHeartbeats 800000
/-- Pointwise, multiplying a Costa test by a smooth scalar changes the
actual Jacobi density by the two cutoff-gradient terms and the rescaled
original density. -/
theorem costaIndex_secondVariationDensity_mul_identity
    (η u : costaRegularTorusOpen → ℝ)
    (hη : ContMDiff J 𝓘(ℝ, ℝ) 1 η)
    (hu : ContMDiff J 𝓘(ℝ, ℝ) 1 u)
    (q : costaRegularTorusOpen) :
    costaSecondVariationDensity (fun x => u x * η x) q -
        costaSecondVariationDensity u q =
      (η q ^ 2 - 1) * costaSecondVariationDensity u q +
        u q ^ 2 * ‖SteklovLean.ContGrad.grad J η q‖ ^ 2 +
        2 * η q * u q *
          inner ℝ (SteklovLean.ContGrad.grad J u q)
            (SteklovLean.ContGrad.grad J η q) := by
  let gu := SteklovLean.ContGrad.grad J u q
  let gη := SteklovLean.ContGrad.grad J η q
  have hprod : (fun x => η x * u x) = (fun x => u x * η x) := by
    funext x
    ring
  have hgrad := costaIndex_grad_mul η u hη hu q
  rw [hprod] at hgrad
  have hnorm : ‖η q • gu + u q • gη‖ ^ 2 =
      η q ^ 2 * ‖gu‖ ^ 2 + u q ^ 2 * ‖gη‖ ^ 2 +
        2 * η q * u q * inner ℝ gu gη := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [mul_pow, sq_abs]
    ring
  have hgradnorm :
      ‖SteklovLean.ContGrad.grad J (fun x => u x * η x) q‖ ^ 2 =
        η q ^ 2 * ‖SteklovLean.ContGrad.grad J u q‖ ^ 2 +
          u q ^ 2 * ‖SteklovLean.ContGrad.grad J η q‖ ^ 2 +
          2 * η q * u q * inner ℝ
            (SteklovLean.ContGrad.grad J u q)
            (SteklovLean.ContGrad.grad J η q) := by
    simpa [gu, gη] using hnorm ▸ congrArg
      (fun X : TangentSpace J q => ‖X‖ ^ 2) hgrad
  have hdirU := costaDirichletDensity_eq_gradient_norm_sq u q
  have hdirMul := costaDirichletDensity_eq_gradient_norm_sq
    (fun x => u x * η x) q
  unfold costaSecondVariationDensity
  rw [hdirU, hdirMul, hgradnorm]
  ring

/-- The complete cutoff perturbation density on the right-hand side of the
pointwise identity is integrable whenever the original test is compactly
supported. This follows by identifying it with the difference of the two
actual geometric Jacobi densities. -/
theorem integrable_costaIndex_secondVariationCutoffPerturbation
    (η u : costaRegularTorusOpen → ℝ)
    (hη : ContMDiff J 𝓘(ℝ, ℝ) 1 η)
    (hu : ContMDiff J 𝓘(ℝ, ℝ) 1 u)
    (huc : HasCompactSupport u) :
    Integrable
      (fun q => (η q ^ 2 - 1) * costaSecondVariationDensity u q +
        u q ^ 2 * ‖SteklovLean.ContGrad.grad J η q‖ ^ 2 +
        2 * η q * u q *
          inner ℝ (SteklovLean.ContGrad.grad J u q)
            (SteklovLean.ContGrad.grad J η q)) costaInducedAreaMeasure := by
  have hηu : ContMDiff J 𝓘(ℝ, ℝ) 1 (fun q => u q * η q) := hu.mul hη
  have hηuc : HasCompactSupport (fun q => u q * η q) := huc.mul_right
  have hiu := integrable_costaSecondVariationDensity_of_contMDiff_hasCompactSupport
    u hu huc
  have hiηu := integrable_costaSecondVariationDensity_of_contMDiff_hasCompactSupport
    (fun q => u q * η q) hηu hηuc
  refine (hiηu.sub hiu).congr ?_
  exact Filter.Eventually.of_forall fun q =>
    costaIndex_secondVariationDensity_mul_identity η u hη hu q

/-- Integrated cutoff identity for the genuine Costa second-variation form.
Compact support belongs to the uncut test; the product remains compactly
supported because its support is contained in that of the test. -/
theorem costaIndex_secondVariationForm_mul_identity
    (η u : costaRegularTorusOpen → ℝ)
    (hη : ContMDiff J 𝓘(ℝ, ℝ) 1 η)
    (hu : ContMDiff J 𝓘(ℝ, ℝ) 1 u)
    (huc : HasCompactSupport u) :
    costaSecondVariationForm (fun q => u q * η q) -
        costaSecondVariationForm u =
      ∫ q, (η q ^ 2 - 1) * costaSecondVariationDensity u q +
        u q ^ 2 * ‖SteklovLean.ContGrad.grad J η q‖ ^ 2 +
        2 * η q * u q *
          inner ℝ (SteklovLean.ContGrad.grad J u q)
            (SteklovLean.ContGrad.grad J η q)
          ∂costaInducedAreaMeasure := by
  have hηu : ContMDiff J 𝓘(ℝ, ℝ) 1 (fun q => u q * η q) := hu.mul hη
  have hηuc : HasCompactSupport (fun q => u q * η q) := huc.mul_right
  have hiu := integrable_costaSecondVariationDensity_of_contMDiff_hasCompactSupport
    u hu huc
  have hiηu := integrable_costaSecondVariationDensity_of_contMDiff_hasCompactSupport
    (fun q => u q * η q) hηu hηuc
  have _hPert := integrable_costaIndex_secondVariationCutoffPerturbation
    η u hη hu huc
  calc
    _ = ∫ q, costaSecondVariationDensity (fun x => u x * η x) q -
          costaSecondVariationDensity u q ∂costaInducedAreaMeasure := by
      rw [costaSecondVariationForm, costaSecondVariationForm]
      exact (integral_sub hiηu hiu).symm
    _ = ∫ q, (η q ^ 2 - 1) * costaSecondVariationDensity u q +
          u q ^ 2 * ‖SteklovLean.ContGrad.grad J η q‖ ^ 2 +
          2 * η q * u q *
            inner ℝ (SteklovLean.ContGrad.grad J u q)
              (SteklovLean.ContGrad.grad J η q)
            ∂costaInducedAreaMeasure := by
      exact integral_congr_ae (Filter.Eventually.of_forall fun q =>
        costaIndex_secondVariationDensity_mul_identity η u hη hu q)

/-- The preceding form identity specializes to the globally defined smooth
Costa index cutoff and an actual compactly supported Costa test. -/
theorem costaIndex_globalCutoff_secondVariation_identity
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ < 1)
    (u : costaC1CompactTestSpace) :
    costaSecondVariationForm
        (fun q => (u : costaRegularTorusOpen → ℝ) q *
          costaIndexGlobalSmoothLogCutoff δ q) -
        costaSecondVariationForm (u : costaRegularTorusOpen → ℝ) =
      ∫ q, (costaIndexGlobalSmoothLogCutoff δ q ^ 2 - 1) *
          costaSecondVariationDensity (u : costaRegularTorusOpen → ℝ) q +
        ((u : costaRegularTorusOpen → ℝ) q) ^ 2 *
          ‖SteklovLean.ContGrad.grad J (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2 +
        2 * costaIndexGlobalSmoothLogCutoff δ q *
          (u : costaRegularTorusOpen → ℝ) q *
          inner ℝ
            (SteklovLean.ContGrad.grad J (u : costaRegularTorusOpen → ℝ) q)
            (SteklovLean.ContGrad.grad J (costaIndexGlobalSmoothLogCutoff δ) q)
          ∂costaInducedAreaMeasure := by
  have hη : ContMDiff J 𝓘(ℝ, ℝ) 1 (costaIndexGlobalSmoothLogCutoff δ) :=
    (costaIndexGlobalSmoothLogCutoff_contMDiff δ hδ hδone).of_le (by norm_num)
  exact costaIndex_secondVariationForm_mul_identity
    (costaIndexGlobalSmoothLogCutoff δ) (u : costaRegularTorusOpen → ℝ)
    hη
    u.property.1 u.property.2

end SteklovLean.Costa


