module

public import SteklovLean.Costa.CostaIndexActualCutoffWeightedEnergy
public import SteklovLean.Costa.CostaIndexUniformPotentialConvergence
public import SteklovLean.Costa.SmoothCutoffCrossTerm
public import SteklovLean.SumStep

@[expose] public section

/-! # The actual Costa cutoff cross term on the index space

This module proves uniform vanishing of the gradient cross term on the
coordinate unit sphere of any finite-dimensional compactly supported Costa
test space. All gradients and integrals use the actual intrinsic Costa metric
and its canonical induced-area measure.
-/

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology

namespace SteklovLean.Costa

local notation "J" => 𝓘(ℝ, ℂ)

local instance costaActualCrossTermRiemannianBundle :
    RiemannianBundle (fun q : costaRegularTorusOpen => TangentSpace J q) :=
  costaIntrinsicRiemannianBundle

local instance costaActualCrossTermContinuousRiemannianBundle :
    IsContinuousRiemannianBundle ℂ
      (fun q : costaRegularTorusOpen => TangentSpace J q) := by
  exact costaIntrinsicContinuousRiemannianBundle

/-- The actual intrinsic gradient is a continuous section for a C¹ scalar
field on the regular Costa carrier. -/
theorem continuous_costaIndexGradientSection (u : costaRegularTorusOpen → ℝ)
    (hu : ContMDiff J 𝓘(ℝ, ℝ) 1 u) :
    Continuous (fun q : costaRegularTorusOpen =>
      (TotalSpace.mk' ℂ q (SteklovLean.ContGrad.grad J u q) :
        TotalSpace ℂ (fun q : costaRegularTorusOpen => TangentSpace J q))) := by
  rcases SteklovLean.ContGrad.hasContGrad_of_contMDiff J hu with
    ⟨_, X, hX, hXrep⟩
  have hXgrad : ∀ q, X q = SteklovLean.ContGrad.grad J u q := by
    intro q
    apply ext_inner_right ℝ
    intro w
    calc
      inner ℝ (X q) w = _ := (hXrep q w).symm
      _ = inner ℝ (SteklovLean.ContGrad.grad J u q) w :=
        SteklovLean.ContGrad.mvfderiv_eq_inner_grad J u q w
  have heq : (fun q : costaRegularTorusOpen =>
      (TotalSpace.mk' ℂ q (SteklovLean.ContGrad.grad J u q) :
        TotalSpace ℂ (fun q : costaRegularTorusOpen => TangentSpace J q))) =
      fun q => (TotalSpace.mk' ℂ q (X q) :
        TotalSpace ℂ (fun q : costaRegularTorusOpen => TangentSpace J q)) := by
    funext q
    congr 1
    exact (hXgrad q).symm
  rw [heq]
  exact hX

variable {n : ℕ} [NeZero n]

def costaIndexCrossBasisTest
    (W : Submodule ℝ costaC1CompactTestSpace)
    (b : Module.Basis (Fin n) ℝ W) (i : Fin n) :
    costaRegularTorusOpen → ℝ :=
  (W.subtype (b i) : costaRegularTorusOpen → ℝ)

def costaIndexCrossBasisDerivative
    (W : Submodule ℝ costaC1CompactTestSpace)
    (b : Module.Basis (Fin n) ℝ W) (i : Fin n) :
    costaRegularTorusOpen → ℝ :=
  SteklovLean.Pointwise.dfNorm J (costaIndexCrossBasisTest W b i)

/-- Uniform bound on the coefficient ℓ¹ norm for a vector on the Pi-norm
unit sphere used by the finite-dimensional Costa index argument. -/
theorem costaIndexCross_sum_abs_le
    (x : Fin n → ℝ) (hx : x ∈ Metric.sphere (0 : Fin n → ℝ) 1) :
    ∑ i : Fin n, |x i| ≤ n := by
  have hxnorm : ‖x‖ = 1 := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hx
  calc
    ∑ i : Fin n, |x i| = ∑ i : Fin n, ‖x i‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Real.norm_eq_abs]
    _ ≤ (Fintype.card (Fin n) : ℝ) * ‖x‖ := by
      calc
        _ ≤ ∑ i : Fin n, ‖x‖ := by
          apply Finset.sum_le_sum
          intro i hi
          exact norm_le_pi_norm x i
        _ = (Fintype.card (Fin n) : ℝ) * ‖x‖ := by simp
    _ = n := by simp [hxnorm]

/-- A common pointwise bound for every coordinate-unit test in the given
finite-dimensional space. -/
theorem exists_costaIndexCross_uniform_test_bound
    (W : Submodule ℝ costaC1CompactTestSpace)
    (b : Module.Basis (Fin n) ℝ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.sphere (0 : Fin n → ℝ) 1,
      ∀ q : costaRegularTorusOpen,
        |(costaIndexCoordinateTestMap W b x : costaRegularTorusOpen → ℝ) q| ≤ C := by
  let f : Fin n → costaRegularTorusOpen → ℝ := costaIndexCrossBasisTest W b
  have hf : ∀ i ∈ Finset.univ, Continuous (f i) ∧ HasCompactSupport (f i) := by
    intro i hi
    exact ⟨(W.subtype (b i)).property.1.continuous,
      (W.subtype (b i)).property.2⟩
  obtain ⟨B, hB, hfb⟩ :=
    exists_uniform_bound_finset_compactlySupported Finset.univ f hf
  refine ⟨n * B, by positivity, ?_⟩
  intro x hx q
  have hl1 := costaIndexCross_sum_abs_le x hx
  have hsum : (costaIndexCoordinateTestMap W b x : costaRegularTorusOpen → ℝ) =
      fun q => ∑ i : Fin n, x i * f i q := by
    funext q
    have h := congrArg
      (fun u : costaC1CompactTestSpace => (u : costaRegularTorusOpen → ℝ) q)
      (costaIndexCoordinateTestMap_apply_eq_sum W b x)
    simpa [f, costaIndexCrossBasisTest] using h
  rw [hsum]
  calc
    |∑ i : Fin n, x i * f i q| = ‖∑ i : Fin n, x i * f i q‖ := by
      rw [Real.norm_eq_abs]
    _ ≤ ∑ i : Fin n, ‖x i * f i q‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, |x i| * |f i q| := by
      simp [Real.norm_eq_abs]
    _ ≤ ∑ i : Fin n, |x i| * B := by
      apply Finset.sum_le_sum
      intro i hi
      have hfi : |f i q| ≤ B := by
        simpa only [Real.norm_eq_abs] using hfb i (Finset.mem_univ i) q
      exact mul_le_mul_of_nonneg_left
        hfi (abs_nonneg _)
    _ = (∑ i : Fin n, |x i|) * B := by rw [Finset.sum_mul]
    _ ≤ n * B := mul_le_mul_of_nonneg_right hl1 hB

theorem costaIndexCross_basisDerivative_memLp
    (W : Submodule ℝ costaC1CompactTestSpace)
    (b : Module.Basis (Fin n) ℝ W) (i : Fin n) :
    MemLp (costaIndexCrossBasisDerivative W b i) 2 costaInducedAreaMeasure := by
  letI : IsFiniteMeasureOnCompacts costaInducedAreaMeasure :=
    isFiniteMeasureOnCompacts_costaInducedAreaMeasure
  have hu : ContMDiff J 𝓘(ℝ, ℝ) 1 (costaIndexCrossBasisTest W b i) :=
    (W.subtype (b i)).property.1
  have hcont : Continuous (costaIndexCrossBasisDerivative W b i) :=
    SteklovLean.ContGrad.continuous_dfNorm_of_contMDiff J hu
  have hcompact : HasCompactSupport (costaIndexCrossBasisDerivative W b i) :=
    SteklovLean.ContGrad.hasCompactSupport_dfNorm J
      (W.subtype (b i)).property.2
  exact memLp_two_of_continuous_compactlySupported
    costaInducedAreaMeasure _ hcont hcompact

theorem costaIndexCross_basisDerivative_l2_bound
    (W : Submodule ℝ costaC1CompactTestSpace)
    (b : Module.Basis (Fin n) ℝ W) :
    ∃ G : ℝ, 0 ≤ G ∧
      ∀ x ∈ Metric.sphere (0 : Fin n → ℝ) 1,
        MemLp (SteklovLean.Pointwise.dfNorm J
          (costaIndexCoordinateTestMap W b x : costaRegularTorusOpen → ℝ))
          2 costaInducedAreaMeasure ∧
        (eLpNorm (SteklovLean.Pointwise.dfNorm J
          (costaIndexCoordinateTestMap W b x : costaRegularTorusOpen → ℝ))
          2 costaInducedAreaMeasure).toReal ≤ G := by
  let f : Fin n → costaRegularTorusOpen → ℝ := costaIndexCrossBasisDerivative W b
  have hf : ∀ i ∈ Finset.univ, MemLp (f i) 2 costaInducedAreaMeasure := by
    intro i hi
    exact costaIndexCross_basisDerivative_memLp W b i
  let B : ℝ := ∑ i : Fin n,
    (eLpNorm (f i) 2 costaInducedAreaMeasure).toReal
  let G : ℝ := n * B
  have hB : 0 ≤ B := by
    dsimp [B]
    exact Finset.sum_nonneg (fun i hi => ENNReal.toReal_nonneg)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hGbasis (i : Fin n) :
      (eLpNorm (f i) 2 costaInducedAreaMeasure).toReal ≤ B := by
    dsimp [B]
    have hsum := Finset.single_le_sum
      (s := Finset.univ)
      (f := fun j : Fin n => (eLpNorm (f j) 2 costaInducedAreaMeasure).toReal)
      (fun j hj => ENNReal.toReal_nonneg)
      (Finset.mem_univ i)
    exact hsum
  refine ⟨G, hG, ?_⟩
  intro x hx
  let u : costaC1CompactTestSpace := costaIndexCoordinateTestMap W b x
  let F : costaRegularTorusOpen → ℝ := fun q =>
    ∑ i : Fin n, |x i| * f i q
  have hsum : (u : costaRegularTorusOpen → ℝ) =
      fun q => ∑ i : Fin n, x i * costaIndexCrossBasisTest W b i q := by
    funext q
    have h := congrArg
      (fun v : costaC1CompactTestSpace => (v : costaRegularTorusOpen → ℝ) q)
      (costaIndexCoordinateTestMap_apply_eq_sum W b x)
    simpa [u, costaIndexCrossBasisTest] using h
  have hdfle : ∀ q, SteklovLean.Pointwise.dfNorm J
      (u : costaRegularTorusOpen → ℝ) q ≤ F q := by
    intro q
    rw [hsum]
    have hsumdf := SteklovLean.SumStep.dfNorm_finset_sum_le J
      (fun i => by
        have hbi : MDifferentiable J 𝓘(ℝ, ℝ)
            (costaIndexCrossBasisTest W b i) :=
          (W.subtype (b i)).property.1.mdifferentiable (by norm_num)
        have hconst : MDifferentiable J 𝓘(ℝ, ℝ) (fun _ : costaRegularTorusOpen => x i) :=
          mdifferentiable_const
        simpa [costaIndexCrossBasisTest, mul_comm] using hconst.mul hbi)
      Finset.univ q
    have hrewrite : (∑ i : Fin n,
        fun q => x i * costaIndexCrossBasisTest W b i q) =
        fun q => ∑ i : Fin n,
          x i * costaIndexCrossBasisTest W b i q := by
      funext q
      simp
    rw [← hrewrite]
    calc
      _ ≤ ∑ i : Fin n,
          SteklovLean.Pointwise.dfNorm J
            (fun q => x i * costaIndexCrossBasisTest W b i q) q := by
        exact hsumdf
      _ = F q := by
        dsimp [F, f, costaIndexCrossBasisDerivative]
        apply Finset.sum_congr rfl
        intro i hi
        change SteklovLean.Pointwise.dfNorm J
          (fun q => x i * (W.subtype (b i) : costaRegularTorusOpen → ℝ) q) q = _
        rw [SteklovLean.MS.dfNorm_smul J (x i)
          ((W.subtype (b i)).property.1.mdifferentiable (by norm_num) q)]
        rfl
  have hFmem : MemLp F 2 costaInducedAreaMeasure := by
    have h := memLp_finset_linearCombination_eLpNorm_two_le
      costaInducedAreaMeasure Finset.univ (fun i => |x i|) f hf
    simpa [F, Finset.sum_smul] using h.1
  have hdfmeas : AEStronglyMeasurable
      (SteklovLean.Pointwise.dfNorm J (u : costaRegularTorusOpen → ℝ))
      costaInducedAreaMeasure := by
    have hcont : Continuous
        (SteklovLean.Pointwise.dfNorm J (u : costaRegularTorusOpen → ℝ)) :=
      SteklovLean.ContGrad.continuous_dfNorm_of_contMDiff J u.property.1
    exact hcont.aestronglyMeasurable
  have hdfnormle : ∀ q, ‖SteklovLean.Pointwise.dfNorm J
      (u : costaRegularTorusOpen → ℝ) q‖ ≤ F q := by
    intro q
    rw [Real.norm_eq_abs, abs_of_nonneg
      (SteklovLean.Pointwise.dfNorm_nonneg J _ q)]
    exact hdfle q
  have hdfmem : MemLp
      (SteklovLean.Pointwise.dfNorm J (u : costaRegularTorusOpen → ℝ))
      2 costaInducedAreaMeasure :=
    hFmem.mono' hdfmeas (Filter.Eventually.of_forall hdfnormle)
  have hFnorm := (memLp_finset_linearCombination_eLpNorm_two_le
      costaInducedAreaMeasure Finset.univ (fun i => |x i|) f hf).2
  have hl1 := costaIndexCross_sum_abs_le x hx
  have hFnormBound : (eLpNorm F 2 costaInducedAreaMeasure).toReal ≤ G := by
    calc
      (eLpNorm F 2 costaInducedAreaMeasure).toReal ≤
          ∑ i : Fin n, |x i| * (eLpNorm (f i) 2 costaInducedAreaMeasure).toReal := by
        simpa [F, Finset.sum_smul] using hFnorm
      _ ≤ ∑ i : Fin n, |x i| * B := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (hGbasis i) (abs_nonneg _)
      _ = (∑ i : Fin n, |x i|) * B := by rw [Finset.sum_mul]
      _ ≤ G := by
        dsimp [G, B]
        calc
          (∑ i : Fin n, |x i|) *
              (∑ i : Fin n, (eLpNorm (f i) 2 costaInducedAreaMeasure).toReal) ≤
              n * (∑ i : Fin n, (eLpNorm (f i) 2 costaInducedAreaMeasure).toReal) :=
            mul_le_mul_of_nonneg_right hl1 hB
          _ = n * ∑ i : Fin n,
              (eLpNorm (f i) 2 costaInducedAreaMeasure).toReal := rfl
  have hdfnormBound :
      (eLpNorm (SteklovLean.Pointwise.dfNorm J
        (u : costaRegularTorusOpen → ℝ)) 2 costaInducedAreaMeasure).toReal ≤ G := by
    have hmono := eLpNorm_mono_ae_real (μ := costaInducedAreaMeasure) (p := 2)
      hdfmem.aestronglyMeasurable (Filter.Eventually.of_forall hdfnormle)
    exact (ENNReal.toReal_mono hFmem.eLpNorm_ne_top hmono).trans hFnormBound
  simpa [u] using And.intro hdfmem hdfnormBound

/-- The true integrated cross term from the cutoff product rule. -/
def costaIndexGlobalCutoffCrossTerm
    (δ : ℝ) (u : costaRegularTorusOpen → ℝ) : ℝ :=
  ∫ q, 2 * costaIndexGlobalSmoothLogCutoff δ q * u q *
    inner ℝ (SteklovLean.ContGrad.grad J u q)
      (SteklovLean.ContGrad.grad J (costaIndexGlobalSmoothLogCutoff δ) q)
    ∂costaInducedAreaMeasure

/-- Uniform vanishing of the actual Costa gradient cross term on the
coordinate unit sphere of the given finite-dimensional negative
space. The only data are the displayed subspace and its smooth compact support; the cross-term estimate itself uses the actual metric,
gradient, and induced-area measure. -/
theorem costaNayataniIndexFive_globalCutoff_crossTerm_uniformly_tendsto_zero
    (W : Submodule ℝ costaC1CompactTestSpace)
    (b : Module.Basis (Fin n) ℝ W) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ x ∈ Metric.sphere (0 : Fin n → ℝ) 1,
        |costaIndexGlobalCutoffCrossTerm δ
          (costaIndexCoordinateTestMap W b x : costaRegularTorusOpen → ℝ)| < ε := by
  intro ε hε
  obtain ⟨C, hC, hCbound⟩ := exists_costaIndexCross_uniform_test_bound W b
  obtain ⟨G, hG, hGbound⟩ := costaIndexCross_basisDerivative_l2_bound W b
  obtain ⟨εI, hεI, hEintegrable⟩ :=
    exists_small_costaIndexGlobalSmoothLogCutoff_gradient_energy_integrable
  have henergy := tendsto_costaIndexGlobalSmoothLogCutoff_integral_gradient_energy_zero
  have hroot : Tendsto (fun δ : ℝ => Real.sqrt
      (∫ q : costaRegularTorusOpen,
        ‖SteklovLean.ContGrad.grad J
          (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2
        ∂costaInducedAreaMeasure))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) := by
    have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp henergy
    have heq : (Real.sqrt ∘ fun δ : ℝ =>
        ∫ q : costaRegularTorusOpen,
          ‖SteklovLean.ContGrad.grad J
            (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2
          ∂costaInducedAreaMeasure) = fun δ => Real.sqrt
          (∫ q : costaRegularTorusOpen,
            ‖SteklovLean.ContGrad.grad J
              (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2
            ∂costaInducedAreaMeasure) := by
      funext δ
      rfl
    rw [heq] at hcomp
    simpa only [Real.sqrt_zero] using hcomp
  let R : ℝ → ℝ := fun δ => 2 * G * C * Real.sqrt
    (∫ q : costaRegularTorusOpen,
      ‖SteklovLean.ContGrad.grad J
        (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2
      ∂costaInducedAreaMeasure)
  have hR : Tendsto R (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) := by
    have := (tendsto_const_nhds : Tendsto (fun _ : ℝ => 2 * G * C)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (2 * G * C))).mul hroot
    simpa [R, mul_assoc] using this
  have hsmallR : ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), R δ < ε :=
    hR.eventually (Iio_mem_nhds hε)
  have hsmallEnergy : ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), δ ≤ εI := by
    have hsmall' : ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ), δ < εI := Iio_mem_nhds hεI
    exact (hsmall'.filter_mono nhdsWithin_le_nhds).mono fun _ hδ => hδ.le
  have hsmallOne : ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), δ < 1 := by
    have hsmall' : ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ), δ < 1 :=
      Iio_mem_nhds (a := (1 : ℝ)) (b := 0) (by norm_num)
    exact hsmall'.filter_mono nhdsWithin_le_nhds
  filter_upwards [hsmallR, hsmallEnergy, hsmallOne, self_mem_nhdsWithin]
    with δ hRδ hδε hδone hδ
  intro x hx
  let u : costaC1CompactTestSpace := costaIndexCoordinateTestMap W b x
  let f : costaRegularTorusOpen → ℝ :=
    SteklovLean.Pointwise.dfNorm J (u : costaRegularTorusOpen → ℝ)
  let dη : costaRegularTorusOpen → ℝ :=
    SteklovLean.Pointwise.dfNorm J (costaIndexGlobalSmoothLogCutoff δ)
  let g : costaRegularTorusOpen → ℝ := fun q =>
    |(u : costaRegularTorusOpen → ℝ) q| * dη q
  let P : costaRegularTorusOpen → ℝ := fun q =>
    2 * costaIndexGlobalSmoothLogCutoff δ q *
      (u : costaRegularTorusOpen → ℝ) q *
      inner ℝ (SteklovLean.ContGrad.grad J
        (u : costaRegularTorusOpen → ℝ) q)
        (SteklovLean.ContGrad.grad J (costaIndexGlobalSmoothLogCutoff δ) q)
  let E : costaRegularTorusOpen → ℝ := fun q =>
    ‖SteklovLean.ContGrad.grad J
      (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2
  let e : ℝ := ∫ q, E q ∂costaInducedAreaMeasure
  have hη : ContMDiff J 𝓘(ℝ, ℝ) 1
      (costaIndexGlobalSmoothLogCutoff δ) :=
    (costaIndexGlobalSmoothLogCutoff_contMDiff δ hδ hδone).of_le (by norm_num)
  have hηinterval : ∀ q, 0 ≤ costaIndexGlobalSmoothLogCutoff δ q ∧
      costaIndexGlobalSmoothLogCutoff δ q ≤ 1 := by
    intro q
    unfold costaIndexGlobalSmoothLogCutoff costaIndexSmoothLogCutoffProfile
    split_ifs with h
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hdfηcont : Continuous dη :=
    SteklovLean.ContGrad.continuous_dfNorm_of_contMDiff J hη
  have hdfη : ∀ q, 0 ≤ dη q := fun q =>
    SteklovLean.Pointwise.dfNorm_nonneg J _ q
  have hfint : MemLp f 2 costaInducedAreaMeasure := (hGbound x hx).1
  have hfnorm : (eLpNorm f 2 costaInducedAreaMeasure).toReal ≤ G :=
    (hGbound x hx).2
  have huBound : ∀ q, |(u : costaRegularTorusOpen → ℝ) q| ≤ C :=
    hCbound x hx
  have hgsmooth : Continuous g := by
    exact (u.property.1.continuous.abs).mul hdfηcont
  have hgsupport : Function.support g ⊆ tsupport (u : costaRegularTorusOpen → ℝ) := by
    intro q hq
    change q ∈ closure (Function.support (u : costaRegularTorusOpen → ℝ))
    by_contra hnot
    have hnot' : q ∉ tsupport (u : costaRegularTorusOpen → ℝ) := by
      simpa only [tsupport] using hnot
    have huq : (u : costaRegularTorusOpen → ℝ) q = 0 :=
      image_eq_zero_of_notMem_tsupport hnot'
    apply hq
    simp [g, huq]
  have hgsupport' : closure (Function.support g) ⊆
      tsupport (u : costaRegularTorusOpen → ℝ) :=
    closure_minimal hgsupport (isClosed_tsupport _)
  have hgcompact : HasCompactSupport g :=
    u.property.2.of_isClosed_subset isClosed_closure hgsupport'
  haveI : IsFiniteMeasureOnCompacts costaInducedAreaMeasure :=
    isFiniteMeasureOnCompacts_costaInducedAreaMeasure
  have hgmem : MemLp g 2 costaInducedAreaMeasure :=
    memLp_two_of_continuous_compactlySupported costaInducedAreaMeasure
      g hgsmooth hgcompact
  have hEint : Integrable E costaInducedAreaMeasure :=
    hEintegrable δ hδ hδone hδε
  have hgSqInt : Integrable (fun q => g q ^ 2) costaInducedAreaMeasure :=
    hgmem.integrable_sq
  have hscaledInt : Integrable (fun q => C ^ 2 * E q) costaInducedAreaMeasure :=
    hEint.const_mul (C ^ 2)
  have hgsqle : ∀ q, g q ^ 2 ≤ C ^ 2 * E q := by
    intro q
    have hηgrad : ‖SteklovLean.ContGrad.grad J
        (costaIndexGlobalSmoothLogCutoff δ) q‖ = dη q := by
      rw [SteklovLean.ContGrad.norm_grad]
    have huSq : ((u : costaRegularTorusOpen → ℝ) q) ^ 2 ≤ C ^ 2 := by
      have h := (sq_le_sq₀ (abs_nonneg _) hC).2 (huBound q)
      simpa only [sq_abs] using h
    change (|(u : costaRegularTorusOpen → ℝ) q| * dη q) ^ 2 ≤
      C ^ 2 * ‖SteklovLean.ContGrad.grad J
        (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2
    rw [hηgrad]
    calc
      (|(u : costaRegularTorusOpen → ℝ) q| * dη q) ^ 2 =
          ((u : costaRegularTorusOpen → ℝ) q) ^ 2 * (dη q) ^ 2 := by
            rw [mul_pow, sq_abs]
      _ ≤ C ^ 2 * (dη q) ^ 2 :=
        mul_le_mul_of_nonneg_right huSq (sq_nonneg _)
  have hgsqIntegral := integral_mono_ae hgSqInt hscaledInt
    (Filter.Eventually.of_forall hgsqle)
  have hgsqIntegral' : (∫ q, g q ^ 2 ∂costaInducedAreaMeasure) ≤ C ^ 2 * e := by
    calc
      _ ≤ ∫ q, C ^ 2 * E q ∂costaInducedAreaMeasure := hgsqIntegral
      _ = C ^ 2 * e := by rw [integral_const_mul]
  have hgnormSq := eLpNorm_two_toReal_sq_eq_integral_norm_sq
    costaInducedAreaMeasure (f := g) hgmem
  have hgnormSq' : (eLpNorm g 2 costaInducedAreaMeasure).toReal ^ 2 ≤ C ^ 2 * e := by
    calc
      (eLpNorm g 2 costaInducedAreaMeasure).toReal ^ 2 =
          ∫ q, ‖g q‖ ^ 2 ∂costaInducedAreaMeasure := hgnormSq
      _ = ∫ q, g q ^ 2 ∂costaInducedAreaMeasure := by
        apply integral_congr_ae
        filter_upwards with q
        simp [Real.norm_eq_abs, sq_abs]
      _ ≤ C ^ 2 * e := hgsqIntegral'
  have heNonneg : 0 ≤ e := by
    dsimp [e, E]
    apply integral_nonneg_of_ae
    filter_upwards with q
    exact sq_nonneg _
  have hgnormBound :
      (eLpNorm g 2 costaInducedAreaMeasure).toReal ≤ C * Real.sqrt e := by
    have hnonneg : 0 ≤ (eLpNorm g 2 costaInducedAreaMeasure).toReal :=
      ENNReal.toReal_nonneg
    calc
      (eLpNorm g 2 costaInducedAreaMeasure).toReal =
          Real.sqrt ((eLpNorm g 2 costaInducedAreaMeasure).toReal ^ 2) := by
            rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hnonneg]
      _ ≤ Real.sqrt (C ^ 2 * e) := Real.sqrt_le_sqrt hgnormSq'
      _ = C * Real.sqrt e := by
        calc
          Real.sqrt (C ^ 2 * e) = Real.sqrt (C ^ 2) * Real.sqrt e :=
            Real.sqrt_mul (sq_nonneg C) e
          _ = C * Real.sqrt e := by
            rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hC]
  have hgradUcont : Continuous (fun q : costaRegularTorusOpen =>
      (TotalSpace.mk' ℂ q (SteklovLean.ContGrad.grad J
        (u : costaRegularTorusOpen → ℝ) q) :
        TotalSpace ℂ (fun q : costaRegularTorusOpen => TangentSpace J q))) :=
    continuous_costaIndexGradientSection _ u.property.1
  have hgradηcont : Continuous (fun q : costaRegularTorusOpen =>
      (TotalSpace.mk' ℂ q (SteklovLean.ContGrad.grad J
        (costaIndexGlobalSmoothLogCutoff δ) q) :
        TotalSpace ℂ (fun q : costaRegularTorusOpen => TangentSpace J q))) :=
    continuous_costaIndexGradientSection _ hη
  have hinnerCont : Continuous (fun q : costaRegularTorusOpen =>
      inner ℝ (SteklovLean.ContGrad.grad J
        (u : costaRegularTorusOpen → ℝ) q)
        (SteklovLean.ContGrad.grad J (costaIndexGlobalSmoothLogCutoff δ) q)) :=
    Continuous.inner_bundle hgradUcont hgradηcont
  have hPcont : Continuous P := by
    exact (continuous_const.mul hη.continuous).mul u.property.1.continuous |>.mul
      hinnerCont
  have hPsupport : Function.support P ⊆ tsupport (u : costaRegularTorusOpen → ℝ) := by
    intro q hq
    change q ∈ closure (Function.support (u : costaRegularTorusOpen → ℝ))
    by_contra hnot
    have hnot' : q ∉ tsupport (u : costaRegularTorusOpen → ℝ) := by
      simpa only [tsupport] using hnot
    have huq : (u : costaRegularTorusOpen → ℝ) q = 0 :=
      image_eq_zero_of_notMem_tsupport hnot'
    apply hq
    simp [P, huq]
  have hPsupport' : closure (Function.support P) ⊆
      tsupport (u : costaRegularTorusOpen → ℝ) :=
    closure_minimal hPsupport (isClosed_tsupport _)
  have hPcompact : HasCompactSupport P :=
    u.property.2.of_isClosed_subset isClosed_closure hPsupport'
  have hPint : Integrable P costaInducedAreaMeasure :=
    integrable_costaInducedAreaMeasure_of_continuous_hasCompactSupport
      P hPcont hPcompact
  have hfgcont : Continuous (fun q => f q * g q) :=
    (SteklovLean.ContGrad.continuous_dfNorm_of_contMDiff J u.property.1).mul hgsmooth
  have hfgsupport : Function.support (fun q => f q * g q) ⊆ tsupport
      (u : costaRegularTorusOpen → ℝ) := by
    intro q hq
    change q ∈ closure (Function.support (u : costaRegularTorusOpen → ℝ))
    by_contra hnot
    have hnot' : q ∉ tsupport (u : costaRegularTorusOpen → ℝ) := by
      simpa only [tsupport] using hnot
    have huq : (u : costaRegularTorusOpen → ℝ) q = 0 :=
      image_eq_zero_of_notMem_tsupport hnot'
    apply hq
    simp [g, huq]
  have hfgsupport' : closure (Function.support (fun q => f q * g q)) ⊆
      tsupport (u : costaRegularTorusOpen → ℝ) :=
    closure_minimal hfgsupport (isClosed_tsupport _)
  have hfgcompact : HasCompactSupport (fun q => f q * g q) :=
    u.property.2.of_isClosed_subset isClosed_closure hfgsupport'
  have hfgint : Integrable (fun q => f q * g q) costaInducedAreaMeasure :=
    integrable_costaInducedAreaMeasure_of_continuous_hasCompactSupport
      _ hfgcont hfgcompact
  have hpoint : ∀ q, |P q| ≤ 2 * f q * g q := by
    intro q
    have hf0 : 0 ≤ f q := SteklovLean.Pointwise.dfNorm_nonneg J _ q
    have hg0 : 0 ≤ g q := mul_nonneg (abs_nonneg _) (hdfη q)
    have hηabs : |costaIndexGlobalSmoothLogCutoff δ q| ≤ 1 := by
      rcases hηinterval q with ⟨h0, h1⟩
      rw [abs_of_nonneg h0]
      exact h1
    have hinner := abs_real_inner_le_norm
      (SteklovLean.ContGrad.grad J (u : costaRegularTorusOpen → ℝ) q)
      (SteklovLean.ContGrad.grad J (costaIndexGlobalSmoothLogCutoff δ) q)
    have hnormU : ‖SteklovLean.ContGrad.grad J
        (u : costaRegularTorusOpen → ℝ) q‖ = f q := by
      rw [SteklovLean.ContGrad.norm_grad]
    have hnormη : ‖SteklovLean.ContGrad.grad J
        (costaIndexGlobalSmoothLogCutoff δ) q‖ = dη q := by
      rw [SteklovLean.ContGrad.norm_grad]
    dsimp [P, f, g]
    calc
      |2 * costaIndexGlobalSmoothLogCutoff δ q *
          (u : costaRegularTorusOpen → ℝ) q *
          inner ℝ (SteklovLean.ContGrad.grad J
            (u : costaRegularTorusOpen → ℝ) q)
            (SteklovLean.ContGrad.grad J
              (costaIndexGlobalSmoothLogCutoff δ) q)| =
          2 * |costaIndexGlobalSmoothLogCutoff δ q| *
            |(u : costaRegularTorusOpen → ℝ) q| *
            |inner ℝ (SteklovLean.ContGrad.grad J
              (u : costaRegularTorusOpen → ℝ) q)
              (SteklovLean.ContGrad.grad J
                (costaIndexGlobalSmoothLogCutoff δ) q)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * 1 * |(u : costaRegularTorusOpen → ℝ) q| *
            (‖SteklovLean.ContGrad.grad J
              (u : costaRegularTorusOpen → ℝ) q‖ *
              ‖SteklovLean.ContGrad.grad J
                (costaIndexGlobalSmoothLogCutoff δ) q‖) := by
          gcongr
      _ = 2 * f q * (|(u : costaRegularTorusOpen → ℝ) q| * dη q) := by
          rw [hnormU, hnormη]
          ring
  have hPabs := hPint.abs
  have hmajor := hfgint.const_mul 2
  have hpoint' : ∀ q, |P q| ≤ 2 * (f q * g q) := by
    intro q
    simpa [mul_assoc] using hpoint q
  have hPmono := integral_mono_ae hPabs hmajor
    (Filter.Eventually.of_forall fun q => hpoint' q)
  have hfgNonneg : 0 ≤ ∫ q, f q * g q ∂costaInducedAreaMeasure := by
    apply integral_nonneg_of_ae
    filter_upwards with q
    exact mul_nonneg (SteklovLean.Pointwise.dfNorm_nonneg J _ q)
      (mul_nonneg (abs_nonneg _) (hdfη q))
  have hcrossCS := abs_integral_mul_le_eLpNorm_two costaInducedAreaMeasure hfint hgmem
  have hcrossBound : |costaIndexGlobalCutoffCrossTerm δ
      (u : costaRegularTorusOpen → ℝ)| ≤
      2 * (eLpNorm f 2 costaInducedAreaMeasure).toReal *
        (eLpNorm g 2 costaInducedAreaMeasure).toReal := by
    rw [costaIndexGlobalCutoffCrossTerm, show
      (fun q => 2 * costaIndexGlobalSmoothLogCutoff δ q *
        (u : costaRegularTorusOpen → ℝ) q *
        inner ℝ (SteklovLean.ContGrad.grad J
          (u : costaRegularTorusOpen → ℝ) q)
          (SteklovLean.ContGrad.grad J
            (costaIndexGlobalSmoothLogCutoff δ) q)) = P by
          funext q; rfl]
    calc
      |∫ q, P q ∂costaInducedAreaMeasure| ≤
          ∫ q, |P q| ∂costaInducedAreaMeasure := abs_integral_le_integral_abs
      _ ≤ ∫ q, 2 * (f q * g q) ∂costaInducedAreaMeasure := hPmono
      _ = 2 * ∫ q, f q * g q ∂costaInducedAreaMeasure := integral_const_mul _ _
      _ = 2 * |∫ q, f q * g q ∂costaInducedAreaMeasure| := by
        rw [abs_of_nonneg hfgNonneg]
      _ ≤ 2 * ((eLpNorm f 2 costaInducedAreaMeasure).toReal *
          (eLpNorm g 2 costaInducedAreaMeasure).toReal) :=
        mul_le_mul_of_nonneg_left hcrossCS (by norm_num : 0 ≤ (2 : ℝ))
      _ = 2 * (eLpNorm f 2 costaInducedAreaMeasure).toReal *
          (eLpNorm g 2 costaInducedAreaMeasure).toReal := by ring
  have hfinal : |costaIndexGlobalCutoffCrossTerm δ
      (u : costaRegularTorusOpen → ℝ)| ≤ R δ := by
    dsimp [R, e]
    calc
      _ ≤ 2 * G * (C * Real.sqrt
          (∫ q, E q ∂costaInducedAreaMeasure)) := by
        calc
          _ ≤ 2 * (eLpNorm f 2 costaInducedAreaMeasure).toReal *
              (eLpNorm g 2 costaInducedAreaMeasure).toReal := hcrossBound
          _ ≤ 2 * G * (C * Real.sqrt
              (∫ q, E q ∂costaInducedAreaMeasure)) := by
            gcongr
      _ = 2 * G * C * Real.sqrt
          (∫ q, E q ∂costaInducedAreaMeasure) := by ring
  exact lt_of_le_of_lt hfinal hRδ

end SteklovLean.Costa


