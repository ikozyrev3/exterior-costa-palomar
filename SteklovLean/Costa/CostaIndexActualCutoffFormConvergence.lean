module

public import SteklovLean.Costa.CostaIndexActualCutoffCrossTerm
public import SteklovLean.Costa.CostaIndexCutoffIdentity

@[expose] public section

/-! # Uniform convergence of the complete Costa cutoff form

The exact product-rule identity has three terms. This module combines the
uniform convergence of its zeroth-order term with the actual cutoff-energy
and cross-term estimates, all on the actual regular Costa carrier and its
induced-area measure.
-/

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology

namespace SteklovLean.Costa

local notation "J" => 𝓘(ℝ, ℂ)

local instance costaActualCutoffFormRiemannianBundle :
    RiemannianBundle (fun q : costaRegularTorusOpen => TangentSpace J q) :=
  costaIntrinsicRiemannianBundle

local instance costaActualCutoffFormContinuousRiemannianBundle :
    IsContinuousRiemannianBundle ℂ
      (fun q : costaRegularTorusOpen => TangentSpace J q) := by
  exact costaIntrinsicContinuousRiemannianBundle

variable {n : ℕ} [NeZero n]

def costaActualCutoffFormBasisTest
    (W : Submodule ℝ costaC1CompactTestSpace)
    (b : Module.Basis (Fin n) ℝ W) (i : Fin n) :
    costaRegularTorusOpen → ℝ :=
  (W.subtype (b i) : costaRegularTorusOpen → ℝ)

theorem costaActualCutoffForm_sum_abs_le
    (x : Fin n → ℝ) (hx : x ∈ Metric.sphere (0 : Fin n → ℝ) 1) :
    ∑ i : Fin n, |x i| ≤ n := by
  have hxnorm : ‖x‖ = 1 := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hx
  calc
    ∑ i : Fin n, |x i| = ∑ i : Fin n, ‖x i‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Real.norm_eq_abs]
    _ ≤ ∑ i : Fin n, ‖x‖ := by
      apply Finset.sum_le_sum
      intro i hi
      exact norm_le_pi_norm x i
    _ = n := by simp [hxnorm]

theorem exists_costaActualCutoffForm_uniform_test_bound
    (W : Submodule ℝ costaC1CompactTestSpace)
    (b : Module.Basis (Fin n) ℝ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.sphere (0 : Fin n → ℝ) 1,
      ∀ q : costaRegularTorusOpen,
        |(costaIndexCoordinateTestMap W b x : costaRegularTorusOpen → ℝ) q| ≤ C := by
  let f : Fin n → costaRegularTorusOpen → ℝ := costaActualCutoffFormBasisTest W b
  have hf : ∀ i ∈ Finset.univ, Continuous (f i) ∧ HasCompactSupport (f i) := by
    intro i hi
    exact ⟨(W.subtype (b i)).property.1.continuous,
      (W.subtype (b i)).property.2⟩
  obtain ⟨B, hB, hfb⟩ :=
    exists_uniform_bound_finset_compactlySupported Finset.univ f hf
  refine ⟨n * B, by positivity, ?_⟩
  intro x hx q
  have hl1 := costaActualCutoffForm_sum_abs_le x hx
  have hsum : (costaIndexCoordinateTestMap W b x : costaRegularTorusOpen → ℝ) =
      fun q => ∑ i : Fin n, x i * f i q := by
    funext q
    have h := congrArg
      (fun u : costaC1CompactTestSpace => (u : costaRegularTorusOpen → ℝ) q)
      (costaIndexCoordinateTestMap_apply_eq_sum W b x)
    simpa [f, costaActualCutoffFormBasisTest] using h
  rw [hsum]
  calc
    |∑ i : Fin n, x i * f i q| ≤ ∑ i : Fin n, |x i| * |f i q| := by
      calc
        |∑ i : Fin n, x i * f i q| ≤
            ∑ i : Fin n, |x i * f i q| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin n, |x i| * |f i q| := by simp [abs_mul]
    _ ≤ ∑ i : Fin n, |x i| * B := by
      apply Finset.sum_le_sum
      intro i hi
      have hfi : |f i q| ≤ B := by
        simpa only [Real.norm_eq_abs] using hfb i (Finset.mem_univ i) q
      exact mul_le_mul_of_nonneg_left hfi (abs_nonneg _)
    _ = (∑ i : Fin n, |x i|) * B := by rw [Finset.sum_mul]
    _ ≤ n * B := mul_le_mul_of_nonneg_right hl1 hB

theorem costaActualCutoffForm_weighted_gradient_integral_le
    (u : costaC1CompactTestSpace) (C δ εI : ℝ)
    (hC : 0 ≤ C) (hu : ∀ q, |(u : costaRegularTorusOpen → ℝ) q| ≤ C)
    (hδ : 0 < δ) (hδone : δ < 1) (hδε : δ ≤ εI)
    (hintegrable : ∀ δ, 0 < δ → δ < 1 → δ ≤ εI →
      Integrable (fun q : costaRegularTorusOpen =>
        ‖SteklovLean.ContGrad.grad J
          (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2) costaInducedAreaMeasure) :
    0 ≤ ∫ q : costaRegularTorusOpen,
        ((u : costaRegularTorusOpen → ℝ) q) ^ 2 *
          ‖SteklovLean.ContGrad.grad J
            (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2
        ∂costaInducedAreaMeasure ∧
      (∫ q : costaRegularTorusOpen,
        ((u : costaRegularTorusOpen → ℝ) q) ^ 2 *
          ‖SteklovLean.ContGrad.grad J
            (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2
        ∂costaInducedAreaMeasure) ≤ C ^ 2 *
          ∫ q : costaRegularTorusOpen,
            ‖SteklovLean.ContGrad.grad J
              (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2
            ∂costaInducedAreaMeasure := by
  let E : costaRegularTorusOpen → ℝ := fun q =>
    ‖SteklovLean.ContGrad.grad J
      (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2
  let w : costaRegularTorusOpen → ℝ := fun q =>
    ((u : costaRegularTorusOpen → ℝ) q) ^ 2 * E q
  have hEint : Integrable E costaInducedAreaMeasure := by
    simpa [E] using hintegrable δ hδ hδone hδε
  have hη : ContMDiff J 𝓘(ℝ, ℝ) 1 (costaIndexGlobalSmoothLogCutoff δ) :=
    (costaIndexGlobalSmoothLogCutoff_contMDiff δ hδ hδone).of_le (by norm_num)
  have hdf : Continuous (SteklovLean.Pointwise.dfNorm J
      (costaIndexGlobalSmoothLogCutoff δ)) :=
    SteklovLean.ContGrad.continuous_dfNorm_of_contMDiff J hη
  have hEeq : E = fun q =>
      SteklovLean.Pointwise.dfNorm J
        (costaIndexGlobalSmoothLogCutoff δ) q ^ 2 := by
    funext q
    simp [E, SteklovLean.ContGrad.norm_grad]
  have hEmeas : Measurable E := by
    rw [hEeq]
    exact (hdf.pow 2).measurable
  have hwmeas : Measurable w := by
    exact (u.property.1.continuous.pow 2).measurable.mul hEmeas
  have hscaled : Integrable (fun q => C ^ 2 * E q) costaInducedAreaMeasure :=
    hEint.const_mul (C ^ 2)
  have hwint : Integrable w costaInducedAreaMeasure := by
    apply hscaled.mono' hwmeas.aestronglyMeasurable
    filter_upwards with q
    have hEq : 0 ≤ E q := sq_nonneg _
    have huSq : ((u : costaRegularTorusOpen → ℝ) q) ^ 2 ≤ C ^ 2 := by
      have h := (sq_le_sq₀ (abs_nonneg _) hC).2 (hu q)
      simpa only [sq_abs] using h
    have hmul := mul_le_mul_of_nonneg_right huSq hEq
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hEq)]
    exact hmul
  have hpoint : ∀ q, 0 ≤ w q ∧ w q ≤ C ^ 2 * E q := by
    intro q
    constructor
    · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_right (by
        have h := (sq_le_sq₀ (abs_nonneg _) hC).2 (hu q)
        simpa only [sq_abs] using h) (sq_nonneg _)
  have hle := integral_mono_ae hwint hscaled
    (Filter.Eventually.of_forall fun q => (hpoint q).2)
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards with q
    exact (hpoint q).1
  · simpa [w, E, integral_const_mul] using hle

/-- On every finite-dimensional coordinate unit sphere, the genuine gradient-
square correction in the full Costa cutoff identity converges uniformly to
zero. The tests, gradient, metric, and measure are all those of the actual
Costa carrier. -/
theorem costaNayataniIndexFive_globalCutoff_gradientSquared_uniformly_tendsto_zero
    (W : Submodule ℝ costaC1CompactTestSpace)
    (b : Module.Basis (Fin n) ℝ W) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Ioi 0),
        ∀ x ∈ Metric.sphere (0 : Fin n → ℝ) 1,
          |∫ q : costaRegularTorusOpen,
              ((costaIndexCoordinateTestMap W b x : costaRegularTorusOpen → ℝ) q) ^ 2 *
                ‖SteklovLean.ContGrad.grad J
                  (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2
              ∂costaInducedAreaMeasure| < ε := by
  intro ε hε
  obtain ⟨C, hC, hCbound⟩ :=
    exists_costaActualCutoffForm_uniform_test_bound W b
  obtain ⟨εI, hεI, hintegrable⟩ :=
    exists_small_costaIndexGlobalSmoothLogCutoff_gradient_energy_integrable
  have henergy := tendsto_costaIndexGlobalSmoothLogCutoff_integral_gradient_energy_zero
  have hmajorant : Tendsto
      (fun δ : ℝ => C ^ 2 *
        ∫ q : costaRegularTorusOpen,
          ‖SteklovLean.ContGrad.grad J
            (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2
          ∂costaInducedAreaMeasure)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 0) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => C ^ 2)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 (C ^ 2))).mul henergy
  have hsmall := hmajorant.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)
  have hsmallScale : ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Ioi 0), δ ≤ εI := by
    have hsmall' : ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ), δ < εI := Iio_mem_nhds hεI
    exact (hsmall'.filter_mono nhdsWithin_le_nhds).mono fun _ hδ => hδ.le
  have hsmallOne : ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Ioi 0), δ < 1 := by
    have hsmall' : ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ), δ < 1 :=
      Iio_mem_nhds (a := (1 : ℝ)) (b := 0) (by norm_num)
    exact hsmall'.filter_mono nhdsWithin_le_nhds
  filter_upwards [hsmall, hsmallScale, hsmallOne, self_mem_nhdsWithin]
    with δ hsmallδ hδε hδone hδ
  intro x hx
  have hbound := costaActualCutoffForm_weighted_gradient_integral_le
    (costaIndexCoordinateTestMap W b x) C δ εI hC (hCbound x hx)
    hδ hδone hδε hintegrable
  have hmajorantNonneg : 0 ≤ C ^ 2 *
      ∫ q : costaRegularTorusOpen,
        ‖SteklovLean.ContGrad.grad J
          (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2
        ∂costaInducedAreaMeasure :=
    mul_nonneg (sq_nonneg _) (integral_nonneg_of_ae
      (Filter.Eventually.of_forall fun q => sq_nonneg _))
  have hsmall' : C ^ 2 *
      ∫ q : costaRegularTorusOpen,
        ‖SteklovLean.ContGrad.grad J
          (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2
    ∂costaInducedAreaMeasure < ε := by
    have hdist := Metric.mem_ball.mp hsmallδ
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hmajorantNonneg] using hdist
  rw [abs_of_nonneg hbound.1]
  exact lt_of_le_of_lt hbound.2 hsmall'

theorem costaActualCutoffForm_first_integral_eq_base_difference
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ < 1)
    (u : costaC1CompactTestSpace) :
    (∫ q, (costaIndexGlobalSmoothLogCutoff δ q ^ 2 - 1) *
      costaSecondVariationDensity (u : costaRegularTorusOpen → ℝ) q
      ∂costaInducedAreaMeasure) =
      costaIndexGlobalCutoffBaseForm δ u -
        costaSecondVariationForm (u : costaRegularTorusOpen → ℝ) := by
  let η : costaRegularTorusOpen → ℝ := costaIndexGlobalSmoothLogCutoff δ
  let f : costaRegularTorusOpen → ℝ := costaSecondVariationDensity
    (u : costaRegularTorusOpen → ℝ)
  have hη : ContMDiff J 𝓘(ℝ, ℝ) 1 η := by
    simpa [η] using (costaIndexGlobalSmoothLogCutoff_contMDiff δ hδ hδone).of_le
      (by norm_num)
  have hηrange : ∀ q, 0 ≤ η q ∧ η q ≤ 1 := by
    intro q
    unfold η costaIndexGlobalSmoothLogCutoff costaIndexSmoothLogCutoffProfile
    split_ifs with h
    · norm_num
    · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hηmeas : Measurable (fun q => η q ^ 2) :=
    (hη.continuous.pow 2).measurable
  have hηbound : ∀ q, ‖η q ^ 2‖ ≤ 1 := by
    intro q
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [(hηrange q).1, (hηrange q).2]
  have hfint : Integrable f costaInducedAreaMeasure := by
    simpa [f] using integrable_costaSecondVariationDensity_of_contMDiff_hasCompactSupport
      (u : costaRegularTorusOpen → ℝ) u.property.1 u.property.2
  have hηfint' : Integrable (fun q => η q ^ 2 * f q) costaInducedAreaMeasure := by
    exact hfint.bdd_mul hηmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => hηbound q)
  have hsub : Integrable (fun q => η q ^ 2 * f q - f q) costaInducedAreaMeasure :=
    hηfint'.sub hfint
  have hpoint : (fun q => (η q ^ 2 - 1) * f q) =
      fun q => η q ^ 2 * f q - f q := by
    funext q
    ring
  calc
    _ = ∫ q, η q ^ 2 * f q - f q ∂costaInducedAreaMeasure := by
      apply integral_congr_ae
      filter_upwards with q
      exact congrFun hpoint q
    _ = (∫ q, η q ^ 2 * f q ∂costaInducedAreaMeasure) -
        ∫ q, f q ∂costaInducedAreaMeasure := integral_sub hηfint' hfint
    _ = _ := by
      simp [η, f, costaIndexGlobalCutoffBaseForm, costaSecondVariationForm]

theorem costaActualCutoffForm_weighted_integrable
    (u : costaC1CompactTestSpace) (C δ εI : ℝ)
    (hC : 0 ≤ C) (hu : ∀ q, |(u : costaRegularTorusOpen → ℝ) q| ≤ C)
    (hδ : 0 < δ) (hδone : δ < 1) (hδε : δ ≤ εI)
    (hintegrable : ∀ δ, 0 < δ → δ < 1 → δ ≤ εI →
      Integrable (fun q : costaRegularTorusOpen =>
        ‖SteklovLean.ContGrad.grad J
          (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2) costaInducedAreaMeasure) :
    Integrable (fun q : costaRegularTorusOpen =>
      ((u : costaRegularTorusOpen → ℝ) q) ^ 2 *
        ‖SteklovLean.ContGrad.grad J
          (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2) costaInducedAreaMeasure := by
  let E : costaRegularTorusOpen → ℝ := fun q =>
    ‖SteklovLean.ContGrad.grad J
      (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2
  have hEint : Integrable E costaInducedAreaMeasure := by
    simpa [E] using hintegrable δ hδ hδone hδε
  have hη : ContMDiff J 𝓘(ℝ, ℝ) 1 (costaIndexGlobalSmoothLogCutoff δ) :=
    (costaIndexGlobalSmoothLogCutoff_contMDiff δ hδ hδone).of_le (by norm_num)
  have hdf : Continuous (SteklovLean.Pointwise.dfNorm J
      (costaIndexGlobalSmoothLogCutoff δ)) :=
    SteklovLean.ContGrad.continuous_dfNorm_of_contMDiff J hη
  have hEeq : E = fun q =>
      SteklovLean.Pointwise.dfNorm J
        (costaIndexGlobalSmoothLogCutoff δ) q ^ 2 := by
    funext q
    simp [E, SteklovLean.ContGrad.norm_grad]
  have hEmeas : Measurable E := by
    rw [hEeq]
    exact (hdf.pow 2).measurable
  have hwmeas : Measurable (fun q =>
      ((u : costaRegularTorusOpen → ℝ) q) ^ 2 * E q) :=
    (u.property.1.continuous.pow 2).measurable.mul hEmeas
  have hscaled : Integrable (fun q => C ^ 2 * E q) costaInducedAreaMeasure :=
    hEint.const_mul (C ^ 2)
  apply hscaled.mono' hwmeas.aestronglyMeasurable
  filter_upwards with q
  have hEq : 0 ≤ E q := sq_nonneg _
  have huSq : ((u : costaRegularTorusOpen → ℝ) q) ^ 2 ≤ C ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg _) hC).2 (hu q)
    simpa only [sq_abs] using h
  calc
    ‖((u : costaRegularTorusOpen → ℝ) q) ^ 2 * E q‖ =
        ((u : costaRegularTorusOpen → ℝ) q) ^ 2 * E q := by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hEq)]
    _ ≤ C ^ 2 * E q := mul_le_mul_of_nonneg_right huSq hEq

/-- The full second variation of a test multiplied by the actual global
Costa cutoff converges uniformly to the original second variation on the
coordinate unit sphere of every finite-dimensional compactly supported test
space. This is the complete cutoff identity on the original Costa carrier. -/
theorem costaNayataniIndexFive_globalCutoff_form_uniformly_tendsto
    (W : Submodule ℝ costaC1CompactTestSpace)
    (b : Module.Basis (Fin n) ℝ W) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Ioi 0),
        ∀ x ∈ Metric.sphere (0 : Fin n → ℝ) 1,
          |costaSecondVariationForm
              (fun q => (costaIndexCoordinateTestMap W b x :
                costaRegularTorusOpen → ℝ) q * costaIndexGlobalSmoothLogCutoff δ q) -
            costaSecondVariationForm
              (costaIndexCoordinateTestMap W b x : costaRegularTorusOpen → ℝ)| < ε := by
  intro ε hε
  obtain ⟨C, hC, hCbound⟩ :=
    exists_costaActualCutoffForm_uniform_test_bound W b
  obtain ⟨εI, hεI, hintegrable⟩ :=
    exists_small_costaIndexGlobalSmoothLogCutoff_gradient_energy_integrable
  have hbase := costaIndexGlobalCutoffBaseForm_uniform_tendsto_on_basis_sphere
    W b (ε / 3) (by positivity)
  have hgradient :=
    costaNayataniIndexFive_globalCutoff_gradientSquared_uniformly_tendsto_zero
      W b (ε / 3) (by positivity)
  have hcross := costaNayataniIndexFive_globalCutoff_crossTerm_uniformly_tendsto_zero
    W b (ε / 3) (by positivity)
  have henergy := tendsto_costaIndexGlobalSmoothLogCutoff_integral_gradient_energy_zero
  have hmajorant : Tendsto
      (fun δ : ℝ => C ^ 2 *
        ∫ q : costaRegularTorusOpen,
          ‖SteklovLean.ContGrad.grad J
            (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2
          ∂costaInducedAreaMeasure)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 0) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => C ^ 2)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 (C ^ 2))).mul henergy
  have hsmallMajorant := hmajorant.eventually
    (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < ε / 3))
  have hsmallScale : ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Ioi 0), δ ≤ εI := by
    have hsmall' : ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ), δ < εI := Iio_mem_nhds hεI
    exact (hsmall'.filter_mono nhdsWithin_le_nhds).mono fun _ hδ => hδ.le
  have hsmallOne : ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Ioi 0), δ < 1 := by
    have hsmall' : ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ), δ < 1 :=
      Iio_mem_nhds (a := (1 : ℝ)) (b := 0) (by norm_num)
    exact hsmall'.filter_mono nhdsWithin_le_nhds
  filter_upwards [hbase, hgradient, hcross, hsmallMajorant, hsmallScale,
      hsmallOne, self_mem_nhdsWithin]
    with δ hbaseδ hgradientδ hcrossδ hmajorantδ hδε hδone hδ
  intro x hx
  let u : costaC1CompactTestSpace := costaIndexCoordinateTestMap W b x
  let η : costaRegularTorusOpen → ℝ := costaIndexGlobalSmoothLogCutoff δ
  let A : costaRegularTorusOpen → ℝ := fun q =>
    (η q ^ 2 - 1) * costaSecondVariationDensity (u : costaRegularTorusOpen → ℝ) q
  let B : costaRegularTorusOpen → ℝ := fun q =>
    ((u : costaRegularTorusOpen → ℝ) q) ^ 2 *
      ‖SteklovLean.ContGrad.grad J η q‖ ^ 2
  let Cterm : costaRegularTorusOpen → ℝ := fun q =>
    2 * η q * (u : costaRegularTorusOpen → ℝ) q *
      inner ℝ (SteklovLean.ContGrad.grad J (u : costaRegularTorusOpen → ℝ) q)
        (SteklovLean.ContGrad.grad J η q)
  have hη : ContMDiff J 𝓘(ℝ, ℝ) 1 η := by
    simpa [η] using (costaIndexGlobalSmoothLogCutoff_contMDiff δ hδ hδone).of_le
      (by norm_num)
  have hηrange : ∀ q, 0 ≤ η q ∧ η q ≤ 1 := by
    intro q
    unfold η costaIndexGlobalSmoothLogCutoff costaIndexSmoothLogCutoffProfile
    split_ifs with h
    · norm_num
    · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hAint : Integrable A costaInducedAreaMeasure := by
    let f : costaRegularTorusOpen → ℝ :=
      costaSecondVariationDensity (u : costaRegularTorusOpen → ℝ)
    have hfint : Integrable f costaInducedAreaMeasure := by
      exact integrable_costaSecondVariationDensity_of_contMDiff_hasCompactSupport
        (u : costaRegularTorusOpen → ℝ) u.property.1 u.property.2
    have hφmeas : Measurable (fun q => η q ^ 2 - 1) :=
      ((hη.continuous.pow 2).sub continuous_const).measurable
    have hφbound : ∀ q, ‖η q ^ 2 - 1‖ ≤ 1 := by
      intro q
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [(hηrange q).1, (hηrange q).2]
    have hprod : Integrable (fun q => (η q ^ 2 - 1) * f q)
        costaInducedAreaMeasure := by
      exact hfint.bdd_mul hφmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun q => hφbound q)
    simpa [A, f] using hprod
  have hBint : Integrable B costaInducedAreaMeasure := by
    exact costaActualCutoffForm_weighted_integrable u C δ εI hC (hCbound x hx)
      hδ hδone hδε hintegrable
  have hCtermInt : Integrable Cterm costaInducedAreaMeasure := by
    have hgradU : Continuous (fun q : costaRegularTorusOpen =>
        (TotalSpace.mk' ℂ q (SteklovLean.ContGrad.grad J
          (u : costaRegularTorusOpen → ℝ) q) :
          TotalSpace ℂ (fun q : costaRegularTorusOpen => TangentSpace J q))) :=
      continuous_costaIndexGradientSection _ u.property.1
    have hgradη : Continuous (fun q : costaRegularTorusOpen =>
        (TotalSpace.mk' ℂ q (SteklovLean.ContGrad.grad J η q) :
          TotalSpace ℂ (fun q : costaRegularTorusOpen => TangentSpace J q))) :=
      continuous_costaIndexGradientSection _ hη
    have hinner : Continuous (fun q : costaRegularTorusOpen =>
        inner ℝ (SteklovLean.ContGrad.grad J
          (u : costaRegularTorusOpen → ℝ) q)
          (SteklovLean.ContGrad.grad J η q)) :=
      Continuous.inner_bundle hgradU hgradη
    have hcont : Continuous Cterm := by
      exact (continuous_const.mul hη.continuous).mul u.property.1.continuous |>.mul hinner
    have hsupport : Function.support Cterm ⊆
        tsupport (u : costaRegularTorusOpen → ℝ) := by
      intro q hq
      change q ∈ closure (Function.support (u : costaRegularTorusOpen → ℝ))
      by_contra hnot
      have hnot' : q ∉ tsupport (u : costaRegularTorusOpen → ℝ) := by
        simpa only [tsupport] using hnot
      have huq : (u : costaRegularTorusOpen → ℝ) q = 0 :=
        image_eq_zero_of_notMem_tsupport hnot'
      apply hq
      simp [Cterm, huq]
    have hsupport' : closure (Function.support Cterm) ⊆
        tsupport (u : costaRegularTorusOpen → ℝ) :=
      closure_minimal hsupport (isClosed_tsupport _)
    have hcompact : HasCompactSupport Cterm :=
      u.property.2.of_isClosed_subset isClosed_closure hsupport'
    exact integrable_costaInducedAreaMeasure_of_continuous_hasCompactSupport
      Cterm hcont hcompact
  have hfirst := costaActualCutoffForm_first_integral_eq_base_difference
    δ hδ hδone u
  have hsplit : (∫ q, A q + B q + Cterm q ∂costaInducedAreaMeasure) =
      (∫ q, A q ∂costaInducedAreaMeasure) +
        (∫ q, B q ∂costaInducedAreaMeasure) +
        (∫ q, Cterm q ∂costaInducedAreaMeasure) := by
    calc
      (∫ q, A q + B q + Cterm q ∂costaInducedAreaMeasure) =
          ∫ q, (A q + B q) + Cterm q ∂costaInducedAreaMeasure := rfl
      _ = (∫ q, A q + B q ∂costaInducedAreaMeasure) +
          ∫ q, Cterm q ∂costaInducedAreaMeasure :=
        integral_add (hAint.add hBint) hCtermInt
      _ = _ := by rw [integral_add hAint hBint]
  have hdecomp :
      costaSecondVariationForm (fun q => (u : costaRegularTorusOpen → ℝ) q * η q) -
          costaSecondVariationForm (u : costaRegularTorusOpen → ℝ) =
        (costaIndexGlobalCutoffBaseForm δ u -
          costaSecondVariationForm (u : costaRegularTorusOpen → ℝ)) +
          (∫ q, B q ∂costaInducedAreaMeasure) +
          costaIndexGlobalCutoffCrossTerm δ (u : costaRegularTorusOpen → ℝ) := by
    rw [costaIndex_globalCutoff_secondVariation_identity δ hδ hδone u]
    calc
      (∫ q, (costaIndexGlobalSmoothLogCutoff δ q ^ 2 - 1) *
          costaSecondVariationDensity (u : costaRegularTorusOpen → ℝ) q +
        ((u : costaRegularTorusOpen → ℝ) q) ^ 2 *
          ‖SteklovLean.ContGrad.grad J
            (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2 +
        2 * costaIndexGlobalSmoothLogCutoff δ q *
          (u : costaRegularTorusOpen → ℝ) q *
          inner ℝ (SteklovLean.ContGrad.grad J
            (u : costaRegularTorusOpen → ℝ) q)
            (SteklovLean.ContGrad.grad J
              (costaIndexGlobalSmoothLogCutoff δ) q)
        ∂costaInducedAreaMeasure) =
          ∫ q, A q + B q + Cterm q ∂costaInducedAreaMeasure := by
        apply integral_congr_ae
        filter_upwards with q
        simp [A, B, Cterm, η]
      _ = _ := by
        rw [hsplit, hfirst]
        simp [Cterm, η, costaIndexGlobalCutoffCrossTerm]
  have hbaseAbs :
      |costaIndexGlobalCutoffBaseForm δ u -
        costaSecondVariationForm (u : costaRegularTorusOpen → ℝ)| < ε / 3 := by
    simpa [u] using hbaseδ x hx
  have hgradAbs :
      |∫ q, B q ∂costaInducedAreaMeasure| < ε / 3 := by
    simpa [B, u, η] using hgradientδ x hx
  have hcrossAbs :
      |costaIndexGlobalCutoffCrossTerm δ (u : costaRegularTorusOpen → ℝ)| < ε / 3 := by
    simpa [u] using hcrossδ x hx
  have hweightedNonneg : 0 ≤ ∫ q, B q ∂costaInducedAreaMeasure := by
    apply integral_nonneg_of_ae
    filter_upwards with q
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hweightedUpper : ∫ q, B q ∂costaInducedAreaMeasure < ε / 3 := by
    have h := costaActualCutoffForm_weighted_gradient_integral_le
      u C δ εI hC (hCbound x hx) hδ hδone hδε hintegrable
    have hmajorant' : C ^ 2 *
        ∫ q : costaRegularTorusOpen,
          ‖SteklovLean.ContGrad.grad J η q‖ ^ 2
        ∂costaInducedAreaMeasure < ε / 3 := by
      have hEpos : 0 ≤ ∫ q : costaRegularTorusOpen,
          ‖SteklovLean.ContGrad.grad J η q‖ ^ 2
          ∂costaInducedAreaMeasure :=
        integral_nonneg_of_ae (Filter.Eventually.of_forall fun q => sq_nonneg _)
      have hmajorantPos : 0 ≤ C ^ 2 *
          ∫ q : costaRegularTorusOpen,
            ‖SteklovLean.ContGrad.grad J η q‖ ^ 2
            ∂costaInducedAreaMeasure := mul_nonneg (sq_nonneg _) hEpos
      have hmajorantPosCutoff : 0 ≤ C ^ 2 *
          ∫ q : costaRegularTorusOpen,
            ‖SteklovLean.ContGrad.grad J
              (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2
            ∂costaInducedAreaMeasure := by
        simpa [η] using hmajorantPos
      have hdist := Metric.mem_ball.mp hmajorantδ
      have hsmallCutoff : C ^ 2 *
          ∫ q : costaRegularTorusOpen,
            ‖SteklovLean.ContGrad.grad J
              (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2
            ∂costaInducedAreaMeasure < ε / 3 := by
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hmajorantPosCutoff] using hdist
      simpa [η] using hsmallCutoff
    exact lt_of_le_of_lt (by simpa [B] using h.2) hmajorant'
  calc
    _ = |(costaIndexGlobalCutoffBaseForm δ u -
          costaSecondVariationForm (u : costaRegularTorusOpen → ℝ)) +
          (∫ q, B q ∂costaInducedAreaMeasure) +
          costaIndexGlobalCutoffCrossTerm δ (u : costaRegularTorusOpen → ℝ)| :=
        congrArg abs hdecomp
    _ ≤ |costaIndexGlobalCutoffBaseForm δ u -
          costaSecondVariationForm (u : costaRegularTorusOpen → ℝ)| +
          |∫ q, B q ∂costaInducedAreaMeasure| +
          |costaIndexGlobalCutoffCrossTerm δ (u : costaRegularTorusOpen → ℝ)| := by
        let a := costaIndexGlobalCutoffBaseForm δ u -
          costaSecondVariationForm (u : costaRegularTorusOpen → ℝ)
        let b := ∫ q, B q ∂costaInducedAreaMeasure
        let c := costaIndexGlobalCutoffCrossTerm δ (u : costaRegularTorusOpen → ℝ)
        calc
          |a + b + c| = ‖(a + b) + c‖ := by
            simp [Real.norm_eq_abs, add_assoc]
          _ ≤ ‖a + b‖ + ‖c‖ := norm_add_le _ _
          _ ≤ (‖a‖ + ‖b‖) + ‖c‖ := by
            exact add_le_add_left (norm_add_le a b) ‖c‖
          _ = |a| + |b| + |c| := by simp [Real.norm_eq_abs, add_assoc]
          _ = _ := rfl
    _ < ε := by
      rw [abs_of_nonneg hweightedNonneg]
      linarith


/-- The cutoff map sends coordinate vectors to genuine C¹ compactly
supported tests on the actual Costa carrier. -/
def costaIndexGlobalCutoffCoordinateMap
    (W : Submodule ℝ costaC1CompactTestSpace)
    (b : Module.Basis (Fin n) ℝ W) (δ : ℝ)
    (hδ : 0 < δ) (hδone : δ < 1) :
    (Fin n → ℝ) →ₗ[ℝ] costaC1CompactTestSpace where
  toFun x := by
    let u : costaC1CompactTestSpace := costaIndexCoordinateTestMap W b x
    let η : costaRegularTorusOpen → ℝ := costaIndexGlobalSmoothLogCutoff δ
    have hη : ContMDiff J 𝓘(ℝ, ℝ) 1 η := by
      simpa [η] using (costaIndexGlobalSmoothLogCutoff_contMDiff δ hδ hδone).of_le
        (by norm_num)
    exact ⟨fun q => (u : costaRegularTorusOpen → ℝ) q * η q,
      ⟨u.property.1.mul hη, u.property.2.mul_right⟩⟩
  map_add' x y := by
    apply Subtype.ext
    funext q
    simp [costaIndexCoordinateTestMap, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    apply Subtype.ext
    funext q
    simp [costaIndexCoordinateTestMap, smul_eq_mul, mul_assoc]


end SteklovLean.Costa


