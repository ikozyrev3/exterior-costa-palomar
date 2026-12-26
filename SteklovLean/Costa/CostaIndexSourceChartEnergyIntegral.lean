module

public import SteklovLean.Costa.CostaIndexChartMeasure
public import SteklovLean.Costa.CostaIndexSourceChartCutoff

@[expose] public section

/-! # Full-carrier Costa cutoff energy in preferred source coordinates

The actual gradient localization, canonical Costa area measure, and exact
conformal chart identity together transport the full-carrier cutoff energy to
the genuine preferred chart. The chart image and both measures are explicit.
-/

noncomputable section
namespace SteklovLean.Costa

open Bundle Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

local notation "J" => 𝓘(ℝ, ℂ)
local notation "b" => Complex.basisOneI

local instance costaIndexSourceEnergyIntegralRiemannianBundle :
    RiemannianBundle (fun q : costaRegularTorusOpen => TangentSpace J q) :=
  costaIntrinsicRiemannianBundle

local instance costaIndexSourceEnergyIntegralContinuousRiemannianBundle :
    IsContinuousRiemannianBundle ℂ
      (fun q : costaRegularTorusOpen => TangentSpace J q) := by
  exact costaIntrinsicContinuousRiemannianBundle

/-- For every sufficiently small scale, the full actual Costa-carrier
gradient energy equals its source-coordinate differential energy on the
entire preferred chart target. The canonical induced area measure, actual
metric gradient, chart target, and coordinate volume remain explicit. -/
theorem exists_small_costaIndexGlobalSmoothLogCutoff_lintegral_eq_sourceChart :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 → δ ≤ ε →
        (∫⁻ q : costaRegularTorusOpen,
          ENNReal.ofReal
            (‖SteklovLean.ContGrad.grad J
              (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2)
          ∂costaInducedAreaMeasure) =
        (∫⁻ z in (extChartAt J costaIndexSaddleRegularPoint).target,
          ENNReal.ofReal
            (‖fderiv ℝ
              (fun w : ℂ ↦ costaIndexGlobalSmoothLogCutoff δ
                ((chartAt ℂ costaIndexSaddleRegularPoint).symm w)) z‖ ^ 2)
          ∂(volume : Measure ℂ)) := by
  obtain ⟨_C, ε₀, R, hrest⟩ :=
    exists_small_costaIndexGlobalSmoothLogCutoff_sourceChart_global_annulus_bound
  have hε₀ : 0 < ε₀ := hrest.2.1
  have hR : 0 < R := hrest.2.2.1
  have hglobal := hrest.2.2.2
  let ε := min ε₀ (R * Real.pi / 4)
  have hε : 0 < ε := lt_min hε₀ (by positivity)
  refine ⟨ε, hε, ?_⟩
  intro δ hδ hδone hδε
  have hδε₀ : δ ≤ ε₀ := le_trans hδε (min_le_left _ _)
  have hδR : δ < R := by
    have hδscale : δ ≤ R * Real.pi / 4 :=
      le_trans hδε (min_le_right _ _)
    have hpiR : R * Real.pi < 4 * R := by
      nlinarith [mul_lt_mul_of_pos_right Real.pi_lt_four hR]
    have hscale : R * Real.pi / 4 < R := by
      apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 4)).2
      nlinarith
    exact lt_of_le_of_lt hδscale hscale
  have hδannulusUpper :
      (2 / Real.pi) * δ < R := by
    have hδscale : δ ≤ R * Real.pi / 4 :=
      le_trans hδε (min_le_right _ _)
    calc
      (2 / Real.pi) * δ ≤ (2 / Real.pi) * (R * Real.pi / 4) :=
        mul_le_mul_of_nonneg_left hδscale (by positivity)
      _ = R / 2 := by
        field_simp [ne_of_gt Real.pi_pos]
        ; ring
      _ < R := by linarith
  have hglobalδ := hglobal δ hδ hδone hδε₀
  rcases hglobalδ with ⟨hgradSupport, hballTarget, hpointwise⟩
  let p := costaIndexSaddleRegularPoint
  let χ := chartAt ℂ p
  let e := extChartAt J p
  let z₀ := χ p
  let V : Set costaRegularTorusOpen := χ.symm '' ball z₀ R
  let U : Set CostaParameterTorus :=
    (Subtype.val : costaRegularTorusOpen → CostaParameterTorus) '' V
  let f : costaRegularTorusOpen → ℝ≥0∞ := fun q =>
    ENNReal.ofReal
      (‖SteklovLean.ContGrad.grad J
        (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2)
  let F : ℂ → ℝ := fun z =>
    costaIndexGlobalSmoothLogCutoff δ (χ.symm z)
  have hball : ball z₀ R ⊆ χ.target := by
    intro z hz
    exact hballTarget z hz
  have hVopen : IsOpen V :=
    χ.isOpen_image_symm_of_subset_target Metric.isOpen_ball hball
  have hVmeas : MeasurableSet V := hVopen.measurableSet
  have hVsource : V ⊆ χ.source := by
    rintro q ⟨z, hz, rfl⟩
    have hzsource : z ∈ χ.symm.source := by
      simpa only [χ.symm_source] using hball hz
    simpa only [χ.symm_target] using χ.symm.map_source hzsource
  have hη : ContMDiff J 𝓘(ℝ, ℝ) 1
      (costaIndexGlobalSmoothLogCutoff δ) :=
    (costaIndexGlobalSmoothLogCutoff_contMDiff δ hδ hδone).of_le (by norm_num)
  have hdfNorm : Continuous (SteklovLean.Pointwise.dfNorm J
      (costaIndexGlobalSmoothLogCutoff δ)) :=
    SteklovLean.ContGrad.continuous_dfNorm_of_contMDiff J hη
  have hdfSq : Measurable (fun q : costaRegularTorusOpen =>
      SteklovLean.Pointwise.dfNorm J
        (costaIndexGlobalSmoothLogCutoff δ) q ^ 2) :=
    hdfNorm.pow 2 |>.measurable
  have hf : Measurable f := by
    have hfun : f = fun q : costaRegularTorusOpen =>
        ENNReal.ofReal
          (SteklovLean.Pointwise.dfNorm J
            (costaIndexGlobalSmoothLogCutoff δ) q ^ 2) := by
      funext q
      simp only [f, ← SteklovLean.ContGrad.norm_grad]
    rw [hfun]
    exact ENNReal.measurable_ofReal.comp hdfSq
  have hfullEq :
      (fun q : costaRegularTorusOpen => f q) =ᵐ[costaInducedAreaMeasure]
        V.indicator f := by
    filter_upwards with q
    by_cases hqV : q ∈ V
    · simp [Set.indicator, hqV]
    · have hqnotU : (q : CostaParameterTorus) ∉ U := by
        intro hqU
        rcases hqU with ⟨q', hq'V, hq'val⟩
        have hqEq : q' = q := Subtype.ext hq'val
        subst q'
        exact hqV hq'V
      have hqnotSupport : (q : CostaParameterTorus) ∉
          (Subtype.val : costaRegularTorusOpen → CostaParameterTorus) ''
            ((chartAt ℂ costaIndexSaddleRegularPoint).symm ''
              ball ((chartAt ℂ costaIndexSaddleRegularPoint)
                costaIndexSaddleRegularPoint) R) := by
        simpa [U, V, χ, z₀, p] using hqnotU
      have hgrad := hgradSupport q hqnotSupport
      simp [f, Set.indicator, hqV, hgrad]
  have hD : MeasurableSet e.target :=
    SteklovLean.measurableSet_extChartAt_target (I := J) p
  have hchartIntegral := costaInducedAreaMeasure_lintegral_chart
    p hVmeas hVsource f hf
  have hcoordinate :
      (∫⁻ z in e.target,
        (V.indicator f) (e.symm z) *
          SteklovLean.riemannianChartDensity J b p z
        ∂(Module.Basis.addHaar b)) =
        (∫⁻ z in e.target,
          (ball z₀ R).indicator
            (fun w : ℂ ↦ ENNReal.ofReal (‖fderiv ℝ F w‖ ^ 2)) z
        ∂(volume : Measure ℂ)) := by
    have hhaar : (Module.Basis.addHaar b : Measure ℂ) = volume := by
      rw [← Complex.toBasis_orthonormalBasisOneI]
      exact Complex.orthonormalBasisOneI.addHaar_eq_volume
    rw [← hhaar]
    apply setLIntegral_congr_fun hD
    intro z hz
    have hzχ : z ∈ χ.target := by
      simpa [χ, e] using hz
    let q : costaRegularTorusOpen := e.symm z
    have hqsource : q ∈ χ.source := by
      have h := e.symm.map_source hz
      simpa [q, e, χ, extChartAt_source] using h
    have hcoord : χ q = z := by
      simpa [q, χ, e] using e.right_inv hz
    have hqV : q ∈ V ↔ z ∈ ball z₀ R := by
      constructor
      · rintro ⟨w, hw, hqw⟩
        have hwt : w ∈ χ.target := hball hw
        have hmap := congrArg χ hqw
        rw [χ.right_inv hwt, hcoord] at hmap
        rw [← hmap]
        exact hw
      · intro hzball
        exact ⟨z, hzball, rfl⟩
    have hden : SteklovLean.riemannianChartDensity J b p z =
        ENNReal.ofReal (costaConformalMetricFactor q) := by
      rw [← hcoord]
      simpa [χ, e, q] using costaIndex_preferredChartDensity p q hqsource
    have henergy := costaIndexGlobalSmoothLogCutoff_grad_energy_density_eq_sourceChart
      δ hδ hδone p q hqsource
    have henergyZ : ‖SteklovLean.ContGrad.grad J
        (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2 *
          costaConformalMetricFactor q = ‖fderiv ℝ F z‖ ^ 2 := by
      rw [hcoord] at henergy
      change _ = ‖fderiv ℝ F z‖ ^ 2 at henergy
      exact henergy
    by_cases hzball : z ∈ ball z₀ R
    · change (V.indicator f (e.symm z)) *
          SteklovLean.riemannianChartDensity J b p z = _
      rw [Set.indicator_of_mem (hqV.mpr hzball), hden]
      dsimp [f]
      rw [← ENNReal.ofReal_mul (sq_nonneg
        ‖SteklovLean.ContGrad.grad J
          (costaIndexGlobalSmoothLogCutoff δ) q‖),
        henergyZ]
      rw [Set.indicator_of_mem hzball]
    · have hqnotV : e.symm z ∉ V := by
        intro hqV'
        exact hzball (hqV.mp hqV')
      change (V.indicator f (e.symm z)) *
          SteklovLean.riemannianChartDensity J b p z = _
      simp [Set.indicator, hqnotV, hzball]
  calc
    (∫⁻ q : costaRegularTorusOpen, f q ∂costaInducedAreaMeasure) =
        ∫⁻ q in V, f q ∂costaInducedAreaMeasure := by
          rw [lintegral_congr_ae hfullEq, lintegral_indicator hVmeas]
    _ = ∫⁻ z in e.target,
          (V.indicator f) (e.symm z) *
            SteklovLean.riemannianChartDensity J b p z
            ∂(Module.Basis.addHaar b) := hchartIntegral
    _ = ∫⁻ z in e.target,
          (ball z₀ R).indicator
            (fun w : ℂ ↦ ENNReal.ofReal (‖fderiv ℝ F w‖ ^ 2)) z
            ∂(volume : Measure ℂ) := hcoordinate
    _ = ∫⁻ z in e.target, ENNReal.ofReal (‖fderiv ℝ F z‖ ^ 2)
          ∂(volume : Measure ℂ) := by
          apply setLIntegral_congr_fun hD
          intro z hz
          by_cases hzball : z ∈ ball z₀ R
          · simp [Set.indicator, hzball]
          · have hzχ : z ∈ χ.target := by
              simpa [χ, e] using hz
            have hderivZero : fderiv ℝ F z = 0 := by
              rcases hpointwise z hzχ with hzero | ⟨hannulus, _hbound⟩
              · simpa [F, χ] using hzero
              · have hdist : R ≤ ‖z - z₀‖ := by
                  have hznot : ‖z - z₀‖ ≥ R := by
                    simpa [Metric.mem_ball, dist_eq_norm] using hzball
                  exact hznot
                have hupper : ‖z - z₀‖ < R := by
                  simpa [z₀] using hannulus.2.trans hδannulusUpper
                exact False.elim ((not_lt_of_ge hdist) hupper)
            simp [Set.indicator, hzball, hderivZero]

end SteklovLean.Costa


