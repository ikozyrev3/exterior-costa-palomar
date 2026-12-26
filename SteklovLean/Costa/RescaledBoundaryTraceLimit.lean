module

public import SteklovLean.Costa.RescaledBoundaryTraceTransfer
public import SteklovLean.Costa.RescaledExteriorBoundaryValueRegularity
public import SteklovLean.Costa.SaddleBoundaryNormalLimit

@[expose] public section

/-! A synchronized moving-boundary sequence reaches the radial trace of the
actual exterior limit. The selected scales simultaneously satisfy the
geometric crossing threshold, eventual identification with the true source,
and convergence of the annular readout at the radius used for that index. -/

noncomputable section
set_option maxHeartbeats 5000000

namespace SteklovLean.Costa

open Filter Topology
open scoped NNReal BoundedContinuousFunction

/-- Explicit certificates for the actual exterior first- and second-jet
identities and the uniform gradient/Hessian bounds used to define canonical
boundary traces. These fields are analytic properties, not target Robin
conclusions. -/
structure CostaRescaledExteriorBoundaryJetCertificate
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Lh : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM) : Prop where
  valueDerivative : ∀ z (hz : 1 < ‖z‖),
    HasFDerivAt
      (fun w : ℂ => if hw : 1 < ‖w‖ then
        costaRescaledExteriorLimitValue Lv ⟨w, hw⟩ else 0)
      (costaRescaledExteriorLimitGradient Lg ⟨z, hz⟩) z
  gradientBound : ∀ z,
    ‖costaRescaledExteriorLimitGradient Lg z‖ ≤ 1 / Real.pi
  gradientDerivative : ∀ z (hz : 1 < ‖z‖),
    HasFDerivAt
      (fun w : ℂ => if hw : 1 < ‖w‖ then
        costaRescaledExteriorLimitGradient Lg ⟨w, hw⟩ else 0)
      (costaRescaledExteriorLimitHessian Lh ⟨z, hz⟩) z
  hessianBound : ∀ z,
    ‖costaRescaledExteriorLimitHessian Lh z‖ ≤ 1 / Real.pi ^ 2

/-- Construct the boundary-jet certificate from the actual synchronized
annular diagonal and its compatible value, gradient, and Hessian limits. -/
theorem costaPhysicalHoleRescaledExteriorBoundaryJetCertificate_of_diagonal
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hαpos : 0 < (α : ℝ)) (εcap : ℝ)
    (sequence : ℕ → CostaRescaledHessianDatum hHM α εcap)
    (hε : Tendsto (fun n => (sequence n).ε) atTop (𝓝 0))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Fv : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Fg : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Fh : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Lh : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (hlimV : ∀ i, Tendsto (fun n => Fv i (φ n)) atTop (𝓝 (Lv i)))
    (hlimG : ∀ i, Tendsto (fun n => Fg i (φ n)) atTop (𝓝 (Lg i)))
    (hlimH : ∀ i, Tendsto (fun n => Fh i (φ n)) atTop (𝓝 (Lh i)))
    (hactualV : ∀ i, ∀ᶠ n in atTop, ∀ y,
      Fv i (φ n) y = costaRescaledValueFieldFamily hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) α εcap (sequence (φ n)) y)
    (hactualG : ∀ i, ∀ᶠ n in atTop, ∀ y,
      Fg i (φ n) y = costaRescaledGradientFieldFamily hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) α εcap (sequence (φ n)) y)
    (hactualH : ∀ i, ∀ᶠ n in atTop, ∀ y,
      Fh i (φ n) y = costaRescaledHessianFieldFamily hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) α εcap (sequence (φ n)) y)
    (hcompatV : ∀ i j (hij : i ≤ j) y,
      Lv i y = Lv j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (hcompatG : ∀ i j (hij : i ≤ j) y,
      Lg i y = Lg j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (hcompatH : ∀ i j (hij : i ≤ j) y,
      Lh i y = Lh j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y)) :
    CostaRescaledExteriorBoundaryJetCertificate Lv Lg Lh := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact costaPhysicalHoleRescaledExteriorLimit_value_has_gradient_of_diagonal
      hHM α hαpos εcap sequence hε φ hφ Fv Fg Lv Lg hlimV hlimG
      hactualV hactualG hcompatV hcompatG
  · exact costaPhysicalHoleRescaledExteriorLimit_gradient_norm_le_of_diagonal
      hHM α hαpos εcap sequence hε φ hφ Fg Lg hlimG hactualG hcompatG
  · exact costaPhysicalHoleRescaledExteriorLimit_gradient_has_hessian_of_diagonal
      hHM α hαpos εcap sequence hε φ hφ Fg Fh Lg Lh hlimG hlimH
      hactualG hactualH hcompatG hcompatH
  · exact costaPhysicalHoleRescaledExteriorLimit_hessian_norm_le_of_diagonal
      hHM α hαpos εcap sequence hε φ hφ Fh Lh hlimH hactualH hcompatH

def costaBoundaryTraceRadius (n : ℕ) : ℝ :=
  costaExteriorTraceRadius n

lemma costaBoundaryTraceRadius_gt_one (n : ℕ) :
    1 < costaBoundaryTraceRadius n := by
  simpa [costaBoundaryTraceRadius] using costaExteriorTraceRadius_gt_one n

lemma costaBoundaryTraceRadius_le_two (n : ℕ) :
    costaBoundaryTraceRadius n ≤ 2 := by
  simpa [costaBoundaryTraceRadius, costaExteriorTraceRadius] using
    (show 1 + 1 / ((n : ℝ) + 1) ≤ 2 by
      have hn : 0 < (n : ℝ) + 1 := by positivity
      have hrecip : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_iff₀ hn]
        linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
      linarith)

lemma costaBoundaryTraceRadius_in_annulus (n : ℕ) :
    costaRescaledExteriorAnnulusInner (n + 1) < costaBoundaryTraceRadius n ∧
      costaBoundaryTraceRadius n < costaRescaledExteriorAnnulusOuter (n + 1) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hsucc : (n : ℝ) + 1 < (n : ℝ) + 2 := by linarith
  have hrecip : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
    one_div_lt_one_div_of_lt hn hsucc
  have hsmall : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_iff₀ hn]
    have hn1 : 1 ≤ (n : ℝ) + 1 := by
      linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    linarith
  constructor
  · change 1 + 1 / (((n + 1 : ℕ) : ℝ) + 1) <
      1 + 1 / ((n : ℝ) + 1)
    push_cast
    convert add_lt_add_left hrecip 1 using 1 <;> ring
  · change 1 + 1 / ((n : ℝ) + 1) < ((n + 1 : ℕ) : ℝ) + 2
    push_cast
    have hn_nonneg : 0 ≤ (n : ℝ) := by positivity
    linarith

lemma costaBoundaryTraceRadius_norm (n : ℕ) (y : ℂ)
    (hy : ‖y‖ = 1) :
    ‖costaBoundaryTraceRadius n • y‖ = costaBoundaryTraceRadius n := by
  change ‖(costaBoundaryTraceRadius n : ℂ) * y‖ = costaBoundaryTraceRadius n
  have hr : 0 < costaBoundaryTraceRadius n :=
    lt_trans zero_lt_one (costaBoundaryTraceRadius_gt_one n)
  have hnorm : ‖(costaBoundaryTraceRadius n : ℂ)‖ =
      costaBoundaryTraceRadius n := RCLike.norm_of_nonneg hr.le
  rw [norm_mul, hnorm, hy, mul_one]

def costaBoundaryTraceAnnulusPoint (n : ℕ) (y : ℂ) (hy : ‖y‖ = 1) :
    CostaRescaledAnnulus (costaRescaledExteriorAnnulusInner (n + 1))
      (costaRescaledExteriorAnnulusOuter (n + 1)) :=
  ⟨costaBoundaryTraceRadius n • y, by
    rw [costaBoundaryTraceRadius_norm n y hy]
    exact ⟨le_of_lt (costaBoundaryTraceRadius_in_annulus n).1,
      le_of_lt (costaBoundaryTraceRadius_in_annulus n).2⟩⟩

/-- Along a further subsequence of the synchronized annular diagonal, actual
values on the moving physical boundary converge to the radial trace of the
exterior limiting field. The boundary points remain on the true torus
frontier. -/
theorem costaPhysicalHoleRescaledExteriorLimit_value_boundary_sequence_tendsto_of_diagonal
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hαpos : 0 < (α : ℝ)) (εcap : ℝ)
    (sequence : ℕ → CostaRescaledHessianDatum hHM α εcap)
    (hε : Tendsto (fun n => (sequence n).ε) atTop (𝓝 0))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Fv : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Fg : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Fh : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Lh : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (hlimV : ∀ i, Tendsto (fun n => Fv i (φ n)) atTop (𝓝 (Lv i)))
    (hlimG : ∀ i, Tendsto (fun n => Fg i (φ n)) atTop (𝓝 (Lg i)))
    (hlimH : ∀ i, Tendsto (fun n => Fh i (φ n)) atTop (𝓝 (Lh i)))
    (hactualV : ∀ i, ∀ᶠ n in atTop, ∀ y,
      Fv i (φ n) y = costaRescaledValueFieldFamily hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) α εcap (sequence (φ n)) y)
    (hactualG : ∀ i, ∀ᶠ n in atTop, ∀ y,
      Fg i (φ n) y = costaRescaledGradientFieldFamily hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) α εcap (sequence (φ n)) y)
    (hactualH : ∀ i, ∀ᶠ n in atTop, ∀ y,
      Fh i (φ n) y = costaRescaledHessianFieldFamily hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) α εcap (sequence (φ n)) y)
    (hcompatV : ∀ i j (hij : i ≤ j) y,
      Lv i y = Lv j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (hcompatG : ∀ i j (hij : i ≤ j) y,
      Lg i y = Lg j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (hcompatH : ∀ i j (hij : i ≤ j) y,
      Lh i y = Lh j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (jet : CostaRescaledExteriorBoundaryJetCertificate Lv Lg Lh)
    (y : ℂ) (hy : ‖y‖ = 1) :
    ∃ trace : ℝ, ∃ χ : ℕ → ℕ, StrictMono χ ∧
      ∃ t : ℕ → ℝ, ∃ q : ℕ → CostaParameterTorus,
        ∃ hfront : ∀ n,
          q n ∈ frontier (costaPhysicalHoleDomain (sequence (χ n)).ε),
        ∃ hnormal : ∀ n,
          (sequence (χ n)).ε < costaBoundaryNormalRadius hHM,
        (∀ n, 0 < t n ∧
          t n < costaBoundaryTraceRadius n * (sequence (χ n)).ε / Real.pi ∧
          |Real.pi * t n / (sequence (χ n)).ε - 1| <
            costaBoundaryTraceRadius n - 1 ∧
          q n = costaTorusProjection (omega + t n • y)) ∧
        Tendsto (fun n => costaPhysicalHoleRescaledBoundaryValue hHM
          (sequence (χ n)).ε (sequence (χ n)).hε α (sequence (χ n)).u
          ⟨q n, hfront n⟩)
          atTop (𝓝 trace) ∧
        Tendsto (fun n => costaBoundaryFlatOutwardNormal (sequence (χ n)).ε
          ⟨q n, hfront n⟩) atTop (𝓝 (-y)) ∧
        Tendsto (fun n => costaBoundaryConormalScale hHM (sequence (χ n)).ε
          ((hnormal n).trans_le (costaBoundaryNormalRadius_le hHM))
          ⟨q n, hfront n⟩) atTop (𝓝 (1 / Real.pi)) ∧
        ∃ gradientTrace : ℝ,
          Tendsto (fun n => costaPhysicalHoleRescaledBoundaryGradient hHM
            (sequence (χ n)).ε (sequence (χ n)).hε α (sequence (χ n)).u
            ⟨q n, hfront n⟩ y) atTop (𝓝 gradientTrace) ∧
          trace = costaRescaledExteriorBoundaryValueTrace Lv Lg
            jet.valueDerivative (1 / Real.pi) (by positivity)
            jet.gradientBound ⟨y, hy⟩ ∧
          gradientTrace =
            (costaRescaledExteriorBoundaryGradientTrace Lg Lh
              jet.gradientDerivative (1 / Real.pi ^ 2) (by positivity)
              jet.hessianBound ⟨y, hy⟩) y := by
  classical
  let hderiv := costaPhysicalHoleRescaledExteriorLimit_value_has_gradient_of_diagonal
    hHM α hαpos εcap sequence hε φ hφ Fv Fg Lv Lg hlimV hlimG
    hactualV hactualG hcompatV hcompatG
  let hgradbound := costaPhysicalHoleRescaledExteriorLimit_gradient_norm_le_of_diagonal
    hHM α hαpos εcap sequence hε φ hφ Fg Lg hlimG hactualG hcompatG
  have hderivG := costaPhysicalHoleRescaledExteriorLimit_gradient_has_hessian_of_diagonal
    hHM α hαpos εcap sequence hε φ hφ Fg Fh Lg Lh hlimG hlimH
    hactualG hactualH hcompatG hcompatH
  have hhessianbound :=
    costaPhysicalHoleRescaledExteriorLimit_hessian_norm_le_of_diagonal
      hHM α hαpos εcap sequence hε φ hφ Fh Lh hlimH hactualH hcompatH
  let hgradientTraceExists := costaRescaledExteriorLimitGradient_radial_trace_exists
      Lg Lh hderivG (1 / Real.pi ^ 2) (by positivity) hhessianbound y hy
  let gradientTrace := Classical.choose hgradientTraceExists
  have hgradientTrace : Tendsto (costaRescaledExteriorRayGradient Lg y hy)
      atTop (𝓝 gradientTrace) := Classical.choose_spec hgradientTraceExists
  let hvalueTraceExists := costaRescaledExteriorLimitValue_radial_trace_dist_le
    Lv Lg hderiv (1 / Real.pi) (by positivity)
    hgradbound y hy
  let trace := Classical.choose hvalueTraceExists
  have htraceSpec := Classical.choose_spec hvalueTraceExists
  have htraceDist : ∀ r : ℝ, ∀ hr : 1 < r,
      dist (costaRescaledExteriorLimitValue Lv ⟨r • y, by
        change 1 < ‖(r : ℂ) * y‖
        have hrpos : 0 < r := by linarith
        have hrNorm : ‖(r : ℂ)‖ = r := RCLike.norm_of_nonneg hrpos.le
        rw [norm_mul, hrNorm, hy, mul_one]
        exact hr⟩) trace ≤ (1 / Real.pi) * (r - 1) := htraceSpec.2

  let radius := costaBoundaryTraceRadius
  let point := costaBoundaryTraceAnnulusPoint
  let threshold : ℕ → ℝ := fun n =>
    (costaPhysicalHoleRescaledBoundary_radial_data_close_to_outer_readout
      hHM (radius n) (costaBoundaryTraceRadius_gt_one n)).choose
  have hthreshold (n : ℕ) : 0 < threshold n :=
    (costaPhysicalHoleRescaledBoundary_radial_data_close_to_outer_readout
      hHM (radius n) (costaBoundaryTraceRadius_gt_one n)).choose_spec.1

  have hεφ : Tendsto (fun m => (sequence (φ m)).ε) atTop (𝓝 0) :=
    hε.comp hφ.tendsto_atTop
  have hεnormalEventual : ∀ᶠ m in atTop,
      (sequence (φ m)).ε < costaBoundaryNormalRadius hHM := by
    have hnear := (Metric.tendsto_nhds.mp hεφ)
      (costaBoundaryNormalRadius hHM) (costaBoundaryNormalRadius_pos hHM)
    filter_upwards [hnear] with m hm
    have hdist : dist ((sequence (φ m)).ε) 0 < costaBoundaryNormalRadius hHM := by
      simpa using hm
    simpa [Real.dist_eq, abs_of_pos (sequence (φ m)).hε] using hdist
  have hP (n : ℕ) : ∀ᶠ m in atTop,
      (sequence (φ m)).ε < threshold n ∧
        (sequence (φ m)).ε < costaBoundaryNormalRadius hHM ∧
        (∀ z, Fv (n + 1) (φ m) z =
          costaRescaledValueFieldFamily hHM
            (costaRescaledExteriorAnnulusInner (n + 1))
            (costaRescaledExteriorAnnulusOuter (n + 1)) α εcap
            (sequence (φ m)) z) ∧
        (∀ z, Fg (n + 1) (φ m) z =
          costaRescaledGradientFieldFamily hHM
            (costaRescaledExteriorAnnulusInner (n + 1))
            (costaRescaledExteriorAnnulusOuter (n + 1)) α εcap
            (sequence (φ m)) z) ∧
        dist (Fv (n + 1) (φ m) (point n y hy))
          (Lv (n + 1) (point n y hy)) < 1 / ((n : ℝ) + 1) ∧
        dist (Fg (n + 1) (φ m) (point n y hy))
          (Lg (n + 1) (point n y hy)) < 1 / ((n : ℝ) + 1) := by
    have heps : ∀ᶠ m in atTop, (sequence (φ m)).ε < threshold n := by
      have hnear := (Metric.tendsto_nhds.mp hεφ)
        (threshold n) (hthreshold n)
      filter_upwards [hnear] with m hm
      have hmε := (sequence (φ m)).hε
      have hdist : dist ((sequence (φ m)).ε) 0 < threshold n := by
        simpa using hm
      simpa [Real.dist_eq, abs_of_pos hmε] using hdist
    have hpoint : ∀ᶠ m in atTop,
        dist (Fv (n + 1) (φ m) (point n y hy))
          (Lv (n + 1) (point n y hy)) < 1 / ((n : ℝ) + 1) := by
      have heval : Continuous
          (fun f : CostaRescaledAnnulus
              (costaRescaledExteriorAnnulusInner (n + 1))
              (costaRescaledExteriorAnnulusOuter (n + 1)) →ᵇ ℝ =>
            f (point n y hy)) :=
        (BoundedContinuousFunction.evalCLM ℝ (point n y hy)).continuous
      have hpt : Tendsto
          (fun m => Fv (n + 1) (φ m) (point n y hy)) atTop
          (𝓝 (Lv (n + 1) (point n y hy))) :=
        heval.continuousAt.tendsto.comp (hlimV (n + 1))
      exact (Metric.tendsto_nhds.mp hpt)
        (1 / ((n : ℝ) + 1)) (by positivity)
    have hpointG : ∀ᶠ m in atTop,
        dist (Fg (n + 1) (φ m) (point n y hy))
          (Lg (n + 1) (point n y hy)) < 1 / ((n : ℝ) + 1) := by
      have heval : Continuous
          (fun f : CostaRescaledAnnulus
              (costaRescaledExteriorAnnulusInner (n + 1))
              (costaRescaledExteriorAnnulusOuter (n + 1)) →ᵇ
                CostaRescaledGradientCLM => f (point n y hy)) :=
        (BoundedContinuousFunction.evalCLM ℝ (point n y hy)).continuous
      have hpt : Tendsto
          (fun m => Fg (n + 1) (φ m) (point n y hy)) atTop
          (𝓝 (Lg (n + 1) (point n y hy))) :=
        heval.continuousAt.tendsto.comp (hlimG (n + 1))
      exact (Metric.tendsto_nhds.mp hpt)
        (1 / ((n : ℝ) + 1)) (by positivity)
    filter_upwards [heps, hεnormalEventual, hactualV (n + 1),
      hactualG (n + 1), hpoint, hpointG]
      with m hmε hmnormal hactualV' hactualG' hptV hptG
    exact ⟨hmε, hmnormal, hactualV', hactualG', hptV, hptG⟩

  obtain ⟨ψ, hψ, hψP⟩ :=
    exists_strictMono_subseq_forall_eventually hP
  let χ : ℕ → ℕ := fun n => φ (ψ n)
  have hχ : StrictMono χ := hφ.comp hψ
  have hnormal : ∀ n, (sequence (χ n)).ε < costaBoundaryNormalRadius hHM :=
    fun n => (hψP n).2.1

  have hcross (n : ℕ) : ∃ t : ℝ, 0 < t ∧
      t < radius n * (sequence (χ n)).ε / Real.pi ∧
      |Real.pi * t / (sequence (χ n)).ε - 1| < radius n - 1 ∧
      ∃ q : CostaParameterTorus,
        ∃ hq : q ∈ frontier (costaPhysicalHoleDomain (sequence (χ n)).ε),
          (‖costaPhysicalHoleRescaledBoundaryValue hHM
              (sequence (χ n)).ε (sequence (χ n)).hε α (sequence (χ n)).u
              ⟨q, hq⟩ -
            costaPhysicalHoleRescaledJacobiReadout hHM
              (sequence (χ n)).ε (sequence (χ n)).hε α (sequence (χ n)).u
              (radius n • y)‖ ≤
              (2 * (radius n - 1) / Real.pi) *
                ‖(sequence (χ n)).u‖ ∧
            ‖costaPhysicalHoleRescaledBoundaryGradient hHM
                (sequence (χ n)).ε (sequence (χ n)).hε α (sequence (χ n)).u
                ⟨q, hq⟩ y -
              fderiv ℝ (costaPhysicalHoleRescaledJacobiReadout hHM
                (sequence (χ n)).ε (sequence (χ n)).hε α (sequence (χ n)).u)
                (radius n • y) y‖ ≤
              (2 * (radius n - 1) / Real.pi ^ 2) *
                ‖(sequence (χ n)).u‖) ∧
          (q = costaTorusProjection (omega + t • y)) := by
    have hdata := (hψP n).1
    have hgeometric :=
      (costaPhysicalHoleRescaledBoundary_radial_data_close_to_outer_readout
        hHM (radius n) (costaBoundaryTraceRadius_gt_one n)).choose_spec.2
        (sequence (χ n)).ε (sequence (χ n)).hε hdata α
        (sequence (χ n)).u y hy
    rcases hgeometric with
      ⟨t, ht, htouter, hrad, q, hq, _, hsharp, hqeq⟩
    exact ⟨t, ht, htouter, hrad, q, hq, hsharp, hqeq⟩

  choose t ht htouter hrad q hfront herrors using hcross

  let bval : ℕ → ℝ := fun n =>
    costaPhysicalHoleRescaledBoundaryValue hHM (sequence (χ n)).ε
      (sequence (χ n)).hε α (sequence (χ n)).u ⟨q n, hfront n⟩
  let rval : ℕ → ℝ := fun n =>
    costaPhysicalHoleRescaledJacobiReadout hHM (sequence (χ n)).ε
      (sequence (χ n)).hε α (sequence (χ n)).u (radius n • y)
  let rgrad : ℕ → ℝ := fun n =>
    fderiv ℝ (costaPhysicalHoleRescaledJacobiReadout hHM
      (sequence (χ n)).ε (sequence (χ n)).hε α (sequence (χ n)).u)
      (radius n • y) y
  let bgrad : ℕ → ℝ := fun n =>
    costaPhysicalHoleRescaledBoundaryGradient hHM (sequence (χ n)).ε
      (sequence (χ n)).hε α (sequence (χ n)).u ⟨q n, hfront n⟩ y
  have htransfer (n : ℕ) : dist (bval n) (rval n) ≤
      (2 * (radius n - 1) / Real.pi) := by
    have h := (herrors n).1.1
    have hfactor : 0 ≤ 2 * (radius n - 1) / Real.pi := by
      positivity [sub_nonneg.mpr (le_of_lt (costaBoundaryTraceRadius_gt_one n))]
    have hnorm := mul_le_mul_of_nonneg_left
      (sequence (χ n)).hu hfactor
    have hbound : ‖bval n - rval n‖ ≤
        (2 * (radius n - 1) / Real.pi) := by
      simpa [bval, rval] using h.trans hnorm
    simpa [dist_eq_norm] using hbound

  have hreadout (n : ℕ) :
      Fv (n + 1) (χ n) (point n y hy) = rval n := by
    have h := (hψP n).2.2.1 (point n y hy)
    simpa [χ, rval, costaRescaledValueFieldFamily, point,
      costaBoundaryTraceAnnulusPoint, radius, costaBoundaryTraceRadius] using h

  have happrox (n : ℕ) : dist (rval n)
      (Lv (n + 1) (point n y hy)) < 1 / ((n : ℝ) + 1) := by
    rw [← hreadout n]
    exact (hψP n).2.2.2.2.1

  have hreadoutG (n : ℕ) :
      (Fg (n + 1) (χ n) (point n y hy)) y = rgrad n := by
    have h := congrArg (fun D : CostaRescaledGradientCLM => D y)
      ((hψP n).2.2.2.1 (point n y hy))
    simpa [χ, rgrad, costaRescaledGradientFieldFamily, point,
      costaBoundaryTraceAnnulusPoint, radius, costaBoundaryTraceRadius] using h

  have happroxG (n : ℕ) : dist (rgrad n)
      ((Lg (n + 1) (point n y hy)) y) < 1 / ((n : ℝ) + 1) := by
    have hclose := (hψP n).2.2.2.2.2
    have hcomp : ‖((Fg (n + 1) (χ n) (point n y hy) -
        Lg (n + 1) (point n y hy)) y)‖ ≤
          ‖Fg (n + 1) (χ n) (point n y hy) -
            Lg (n + 1) (point n y hy)‖ := by
      calc
        ‖((Fg (n + 1) (χ n) (point n y hy) -
            Lg (n + 1) (point n y hy)) y)‖ ≤
            ‖Fg (n + 1) (χ n) (point n y hy) -
              Lg (n + 1) (point n y hy)‖ * ‖y‖ :=
          (Fg (n + 1) (χ n) (point n y hy) -
            Lg (n + 1) (point n y hy)).le_opNorm y
        _ = ‖Fg (n + 1) (χ n) (point n y hy) -
            Lg (n + 1) (point n y hy)‖ := by rw [hy, mul_one]
    have hdist : dist (rgrad n) ((Lg (n + 1) (point n y hy)) y) =
        ‖((Fg (n + 1) (χ n) (point n y hy) -
          Lg (n + 1) (point n y hy)) y)‖ := by
      rw [dist_eq_norm, ← hreadoutG n]
      simp [sub_apply]
    rw [hdist]
    exact hcomp.trans_lt (by simpa [dist_eq_norm] using hclose)

  have hglobal (n : ℕ) :
      costaRescaledExteriorLimitValue Lv
        ⟨radius n • y, by
          rw [costaBoundaryTraceRadius_norm n y hy]
          exact costaBoundaryTraceRadius_gt_one n⟩ =
        Lv (n + 1) (point n y hy) := by
    apply costaRescaledExteriorLimitValue_eq_on_annulus Lv hcompatV
      ⟨radius n • y, by
        rw [costaBoundaryTraceRadius_norm n y hy]
        exact costaBoundaryTraceRadius_gt_one n⟩ (n + 1)
    rw [costaBoundaryTraceRadius_norm n y hy]
    exact costaBoundaryTraceRadius_in_annulus n

  have htraceAtRadius (n : ℕ) :
      dist (Lv (n + 1) (point n y hy)) trace ≤
        (1 / Real.pi) * (radius n - 1) := by
    rw [← hglobal n]
    simpa using htraceDist (radius n) (costaBoundaryTraceRadius_gt_one n)

  have hglobalG (n : ℕ) :
      costaRescaledExteriorLimitGradient Lg
        ⟨radius n • y, by
          rw [costaBoundaryTraceRadius_norm n y hy]
          exact costaBoundaryTraceRadius_gt_one n⟩ =
        Lg (n + 1) (point n y hy) := by
    apply costaRescaledExteriorLimitGradient_eq_on_annulus Lg hcompatG
      ⟨radius n • y, by
        rw [costaBoundaryTraceRadius_norm n y hy]
        exact costaBoundaryTraceRadius_gt_one n⟩ (n + 1)
    rw [costaBoundaryTraceRadius_norm n y hy]
    exact costaBoundaryTraceRadius_in_annulus n
  have hradialG (n : ℕ) :
      costaRescaledExteriorRayGradient Lg y hy n =
        Lg (n + 1) (point n y hy) := by
    unfold costaRescaledExteriorRayGradient
    have hradius : costaExteriorTraceRadius n = radius n := rfl
    have hpt :
        (⟨costaExteriorTraceRadius n • y, by
          change 1 < ‖(costaExteriorTraceRadius n : ℂ) * y‖
          have hrpos : 0 < costaExteriorTraceRadius n := by
            linarith [costaExteriorTraceRadius_gt_one n]
          have hrNorm : ‖(costaExteriorTraceRadius n : ℂ)‖ =
              costaExteriorTraceRadius n :=
            RCLike.norm_of_nonneg hrpos.le
          rw [norm_mul, hrNorm, hy, mul_one]
          simpa only [hradius] using costaBoundaryTraceRadius_gt_one n⟩ :
          CostaRescaledExteriorPoint) =
        ⟨radius n • y, by
          rw [costaBoundaryTraceRadius_norm n y hy]
          exact costaBoundaryTraceRadius_gt_one n⟩ := by
      apply Subtype.ext
      simpa only [hradius]
    rw [hpt]
    exact hglobalG n
  have hpairEval : Tendsto
      (fun n => costaRescaledExteriorRayGradient Lg y hy n y) atTop
      (𝓝 (gradientTrace y)) := by
    have heval : Continuous (fun g : CostaRescaledGradientCLM => g y) := by
      fun_prop
    exact heval.continuousAt.tendsto.comp hgradientTrace
  have houterGrad : Tendsto
      (fun n => (Lg (n + 1) (point n y hy)) y) atTop
      (𝓝 (gradientTrace y)) := by
    have heq : (fun n => costaRescaledExteriorRayGradient Lg y hy n y) =
        fun n => (Lg (n + 1) (point n y hy)) y := by
      funext n
      rw [hradialG n]
    simpa only [heq] using hpairEval

  have htransferG (n : ℕ) : dist (bgrad n) (rgrad n) ≤
      2 * (radius n - 1) / Real.pi ^ 2 := by
    have h := (herrors n).1.2
    have hfactor : 0 ≤ 2 * (radius n - 1) / Real.pi ^ 2 := by
      positivity [sub_nonneg.mpr (le_of_lt (costaBoundaryTraceRadius_gt_one n))]
    have hnorm := mul_le_mul_of_nonneg_left
      (sequence (χ n)).hu hfactor
    have hbound : ‖bgrad n - rgrad n‖ ≤
        2 * (radius n - 1) / Real.pi ^ 2 := by
      simpa [bgrad, rgrad] using h.trans hnorm
    simpa [dist_eq_norm] using hbound

  let small : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let error : ℕ → ℝ := fun n =>
    ((2 / Real.pi) + 1 + (1 / Real.pi)) * small n
  have hsmall : Tendsto small atTop (𝓝 0) := by
    dsimp [small]
    exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have herror : Tendsto error atTop (𝓝 0) := by
    simpa [error] using hsmall.const_mul
      ((2 / Real.pi) + 1 + (1 / Real.pi))
  have hdistance (n : ℕ) : dist (bval n) trace ≤ error n := by
    have hradius : radius n - 1 = small n := by
      change (1 + 1 / ((n : ℝ) + 1)) - 1 = 1 / ((n : ℝ) + 1)
      ring
    have htriangle : dist (bval n) trace ≤
        dist (bval n) (rval n) +
          (dist (rval n) (Lv (n + 1) (point n y hy)) +
            dist (Lv (n + 1) (point n y hy)) trace) := by
      calc
        dist (bval n) trace ≤ dist (bval n) (rval n) + dist (rval n) trace :=
          dist_triangle _ _ _
        _ ≤ dist (bval n) (rval n) +
            (dist (rval n) (Lv (n + 1) (point n y hy)) +
              dist (Lv (n + 1) (point n y hy)) trace) :=
          by
            simpa [add_comm, add_left_comm, add_assoc] using
              add_le_add_left
                (dist_triangle (rval n) (Lv (n + 1) (point n y hy)) trace)
                (dist (bval n) (rval n))
    have hsum : dist (bval n) (rval n) +
        (dist (rval n) (Lv (n + 1) (point n y hy)) +
          dist (Lv (n + 1) (point n y hy)) trace) ≤
        (2 * (radius n - 1) / Real.pi) +
          (small n + (1 / Real.pi) * (radius n - 1)) := by
      exact add_le_add (htransfer n)
        (add_le_add (le_of_lt (happrox n)) (htraceAtRadius n))
    have hfactor :
        (2 * (radius n - 1) / Real.pi) +
          (small n + (1 / Real.pi) * (radius n - 1)) = error n := by
      rw [hradius]
      dsimp [error]
      ring
    exact htriangle.trans (hsum.trans (le_of_eq hfactor))
  have hdist : Tendsto (fun n => dist (bval n) trace) atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg)
      (Filter.Eventually.of_forall hdistance) herror
  have hbval : Tendsto bval atTop (𝓝 trace) :=
    tendsto_iff_dist_tendsto_zero.mpr hdist

  have hradius (n : ℕ) : radius n - 1 = small n := by
    change (1 + 1 / ((n : ℝ) + 1)) - 1 = 1 / ((n : ℝ) + 1)
    ring
  have htransferGradBound (n : ℕ) :
      dist (bgrad n) (rgrad n) ≤ (2 / Real.pi ^ 2) * small n := by
    rw [← hradius n]
    convert htransferG n using 1 <;> ring
  have htransferGradT : Tendsto
      (fun n => dist (bgrad n) (rgrad n)) atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg)
      (Filter.Eventually.of_forall htransferGradBound)
      (by simpa using hsmall.const_mul (2 / Real.pi ^ 2))
  have happroxGradT : Tendsto
      (fun n => dist (rgrad n) ((Lg (n + 1) (point n y hy)) y))
      atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun n => dist_nonneg)
      (Filter.Eventually.of_forall fun n => (le_of_lt (happroxG n)))
      hsmall
  have houterGradDist : Tendsto
      (fun n => dist ((Lg (n + 1) (point n y hy)) y) (gradientTrace y))
      atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp houterGrad
  have hsumGradT : Tendsto
      (fun n => dist (bgrad n) (rgrad n) +
        (dist (rgrad n) ((Lg (n + 1) (point n y hy)) y) +
          dist ((Lg (n + 1) (point n y hy)) y) (gradientTrace y)))
      atTop (𝓝 0) := by
    simpa using htransferGradT.add (happroxGradT.add houterGradDist)
  have hgradDistance (n : ℕ) :
      dist (bgrad n) (gradientTrace y) ≤
        dist (bgrad n) (rgrad n) +
          (dist (rgrad n) ((Lg (n + 1) (point n y hy)) y) +
            dist ((Lg (n + 1) (point n y hy)) y) (gradientTrace y)) := by
    calc
      dist (bgrad n) (gradientTrace y) ≤
          dist (bgrad n) (rgrad n) + dist (rgrad n) (gradientTrace y) :=
        dist_triangle _ _ _
      _ ≤ dist (bgrad n) (rgrad n) +
          (dist (rgrad n) ((Lg (n + 1) (point n y hy)) y) +
            dist ((Lg (n + 1) (point n y hy)) y) (gradientTrace y)) := by
        exact add_le_add_right
          (dist_triangle (rgrad n) ((Lg (n + 1) (point n y hy)) y)
            (gradientTrace y)) (dist (bgrad n) (rgrad n))
  have hgradDist : Tendsto
      (fun n => dist (bgrad n) (gradientTrace y)) atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg)
      (Filter.Eventually.of_forall hgradDistance) hsumGradT
  have hboundaryGradient : Tendsto bgrad atTop (𝓝 (gradientTrace y)) :=
    tendsto_iff_dist_tendsto_zero.mpr hgradDist

  have hεχ : Tendsto (fun n => (sequence (χ n)).ε) atTop (𝓝 0) :=
    hε.comp hχ.tendsto_atTop
  have hteps (n : ℕ) : t n ≤ (2 / Real.pi) * (sequence (χ n)).ε := by
    calc
      t n ≤ radius n * (sequence (χ n)).ε / Real.pi := (htouter n).le
      _ ≤ 2 * (sequence (χ n)).ε / Real.pi := by
        apply div_le_div_of_nonneg_right _ Real.pi_pos.le
        exact mul_le_mul_of_nonneg_right
          (costaBoundaryTraceRadius_le_two n) (sequence (χ n)).hε.le
      _ = (2 / Real.pi) * (sequence (χ n)).ε := by ring
  have htzero : Tendsto t atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun n => (ht n).le)
      (Filter.Eventually.of_forall hteps)
      (by simpa using hεχ.const_mul (2 / Real.pi))
  have htwithin : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨htzero, Filter.Eventually.of_forall fun n => Set.mem_Ioi.mpr (ht n)⟩
  let N : ℝ → ℂ := fun s => complexCovectorUnitOutward
    (fderiv ℝ (fun z : ℂ => ‖costaEuclideanCover z‖) (omega + s • y))
  have hN : Tendsto N (𝓝[>] (0 : ℝ)) (𝓝 (-y)) := by
    simpa [N] using costaPositionNormOutwardNormal_tendsto_saddle_ray y hy
  have hNseq : Tendsto (fun n => N (t n)) atTop (𝓝 (-y)) := hN.comp htwithin
  have hnormalEq (n : ℕ) :
      costaBoundaryFlatOutwardNormal (sequence (χ n)).ε
        ⟨q n, hfront n⟩ = N (t n) := by
    have hεatlas : (sequence (χ n)).ε < costaBoundaryAtlasRadius hHM :=
      (hnormal n).trans_le (costaBoundaryNormalRadius_le hHM)
    have hproj := (herrors n).2.symm
    have hnormal := costaPhysicalBoundary_flatOutwardNormal_eq_positionNorm
      hHM (sequence (χ n)).ε (sequence (χ n)).hε hεatlas
      ⟨q n, hfront n⟩ (omega + t n • y) hproj
    simpa [N] using hnormal
  have hnormalSeq :
      (fun n => costaBoundaryFlatOutwardNormal (sequence (χ n)).ε
        ⟨q n, hfront n⟩) = fun n => N (t n) := by
    funext n
    exact hnormalEq n
  have hboundaryNormal : Tendsto
      (fun n => costaBoundaryFlatOutwardNormal (sequence (χ n)).ε
        ⟨q n, hfront n⟩) atTop (𝓝 (-y)) := by
    rw [hnormalSeq]
    exact hNseq

  let hεatlas : ∀ n,
      (sequence (χ n)).ε < costaBoundaryAtlasRadius hHM :=
    fun n => (hnormal n).trans_le (costaBoundaryNormalRadius_le hHM)
  let qB (n : ℕ) : CostaPhysicalHoleBoundary (sequence (χ n)).ε :=
    ⟨q n, hfront n⟩
  have hconormalEq (n : ℕ) :
      costaBoundaryConormalScale hHM (sequence (χ n)).ε (hεatlas n) (qB n) =
        (‖fderiv ℝ costaEuclideanCover (omega + t n • y) (1 : ℂ)‖)⁻¹ := by
    let z : ℂ := omega + t n • y
    have hproj : costaTorusProjection z = q n := (herrors n).2.symm
    have hqregular : (qB n).val ∈ costaRegularTorusDomain :=
      costaPhysicalBoundary_mem_regular hHM (sequence (χ n)).ε
        (hεatlas n) (qB n)
    have hzregular : z ∈ costaRegularParameters := by
      apply (mem_costaRegularTorusDomain z).mp
      change costaTorusProjection z ∈ costaRegularTorusDomain
      rw [hproj]
      exact hqregular
    have hregularLift : costaPhysicalBoundaryToRegular hHM
        (sequence (χ n)).ε (hεatlas n) (qB n) =
          ⟨costaTorusProjection z, (mem_costaRegularTorusDomain z).mpr hzregular⟩ := by
      apply Subtype.ext
      exact hproj.symm
    rw [costaBoundaryConormalScale, hregularLift,
      costaConformalMetricFactor_lift_norm_sq z hzregular,
      Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _),
      fderiv_costaEuclideanCover hzregular]
  let cscale : ℕ → ℝ := fun n =>
    costaBoundaryConormalScale hHM (sequence (χ n)).ε (hεatlas n) (qB n)
  have hzseq : Tendsto (fun n => omega + t n • y) atTop (𝓝 omega) := by
    have hline : ContinuousAt (fun s : ℝ => omega + s • y) 0 := by fun_prop
    have htend := hline.tendsto.comp htzero
    simpa only [Function.comp_def, zero_smul, add_zero] using htend
  have hDcont : ContinuousAt
      (fun z : ℂ => fderiv ℝ costaEuclideanCover z) omega :=
    (contDiffAt_costaEuclideanCover omega_mem_costaRegularParameters).continuousAt_fderiv
      (by norm_num)
  have hDseq := hDcont.tendsto.comp hzseq
  have hEval : Continuous
      (fun D : ℂ →L[ℝ] CostaAmbient => D (1 : ℂ)) := by fun_prop
  have hD1seq : Tendsto
      (fun n => fderiv ℝ costaEuclideanCover (omega + t n • y) (1 : ℂ))
      atTop (𝓝 ((fderiv ℝ costaEuclideanCover omega) (1 : ℂ))) :=
    hEval.continuousAt.tendsto.comp hDseq
  have hnormSeq : Tendsto
      (fun n => ‖fderiv ℝ costaEuclideanCover (omega + t n • y) (1 : ℂ)‖)
      atTop (𝓝 Real.pi) := by
    have h := continuous_norm.continuousAt.tendsto.comp hD1seq
    have hpi : ‖(fderiv ℝ costaEuclideanCover omega) (1 : ℂ)‖ = Real.pi := by
      rw [fderiv_costaEuclideanCover omega_mem_costaRegularParameters,
        costaEuclideanDifferential_omega_norm]
      simp
    rw [← hpi]
    exact h
  have hinv : ContinuousAt (fun r : ℝ => r⁻¹) Real.pi :=
    continuousAt_inv₀ Real.pi_ne_zero
  have hscaleLimitRhs : Tendsto
      (fun n => (‖fderiv ℝ costaEuclideanCover (omega + t n • y) (1 : ℂ)‖)⁻¹)
      atTop (𝓝 (1 / Real.pi)) := by
    have h := hinv.tendsto.comp hnormSeq
    convert h using 1 <;> simp [Function.comp_def]
  have hcscale : Tendsto cscale atTop (𝓝 (1 / Real.pi)) := by
    apply hscaleLimitRhs.congr'
    filter_upwards [] with n
    exact (hconormalEq n).symm

  refine ⟨trace, χ, hχ, t, q, hfront, hnormal, ?_⟩
  refine ⟨?_, hbval, hboundaryNormal, ?_, ?_⟩
  · intro n
    exact ⟨ht n, htouter n, hrad n, (herrors n).2⟩
  · simpa [cscale] using hcscale
  · refine ⟨gradientTrace y, ?_⟩
    refine ⟨?_, ?_⟩
    · simpa [bgrad] using hboundaryGradient
    · exact ⟨rfl, rfl⟩

/-- If the actual Robin readings of a bounded sequence of Costa weighted
sources tend to zero in the true-boundary sup norm, any synchronized moving
boundary trace satisfies the limiting radial Robin identity. The carriers,
outward normals, conormal scales, and source norm bounds are all explicit. -/
theorem costaPhysicalHoleBoundaryRobinResidual_tendsto_zero_implies_radial_trace_eq
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n)
    (hεnormal : ∀ n, ε n < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (q : ∀ n, CostaPhysicalHoleBoundary (ε n))
    (y : ℂ) (hy : ‖y‖ = 1) (trace gradientTrace : ℝ)
    (hvalue : Tendsto
      (fun n => costaPhysicalHoleRescaledBoundaryValue hHM (ε n) (hε n)
        α (u n) (q n)) atTop (𝓝 trace))
    (hgradient : Tendsto
      (fun n => costaPhysicalHoleRescaledBoundaryGradient hHM (ε n) (hε n)
        α (u n) (q n) y) atTop (𝓝 gradientTrace))
    (hnormal : Tendsto
      (fun n => costaBoundaryFlatOutwardNormal (ε n) (q n)) atTop (𝓝 (-y)))
    (hconormal : Tendsto
      (fun n => costaBoundaryConormalScale hHM (ε n)
        ((hεnormal n).trans_le (costaBoundaryNormalRadius_le hHM)) (q n))
      atTop (𝓝 (1 / Real.pi)))
    (hRobinNorm : Tendsto
      (fun n => ‖costaWeightedSourceBoundaryRobinContinuousOperator hHM
        (ε n) (hε n) (hεnormal n) α (u n)‖) atTop (𝓝 0)) :
    trace = gradientTrace := by
  let normal : ℕ → ℂ := fun n => costaBoundaryFlatOutwardNormal (ε n) (q n)
  let gradient : ℕ → ℂ →L[ℝ] ℝ := fun n =>
    costaPhysicalHoleRescaledBoundaryGradient hHM (ε n) (hε n) α (u n) (q n)
  let cscale : ℕ → ℝ := fun n => costaBoundaryConormalScale hHM (ε n)
    ((hεnormal n).trans_le (costaBoundaryNormalRadius_le hHM)) (q n)
  let bvalue : ℕ → ℝ := fun n =>
    costaPhysicalHoleRescaledBoundaryValue hHM (ε n) (hε n) α (u n) (q n)
  let robin : ℕ → ℝ := fun n => costaWeightedSourceBoundaryRobinReading hHM
    (ε n) (hε n) ((hεnormal n).trans_le (costaBoundaryNormalRadius_le hHM))
    α (u n) (q n)

  have hnormalError : Tendsto (fun n => normal n + y) atTop (𝓝 0) := by
    simpa [normal] using hnormal.add_const y
  have hnormalErrorNorm : Tendsto (fun n => ‖normal n + y‖) atTop (𝓝 0) := by
    have h := continuous_norm.continuousAt.tendsto.comp hnormalError
    simpa only [Function.comp_def, norm_zero] using h
  have hgradientNorm (n : ℕ) : ‖gradient n‖ ≤ 1 / Real.pi := by
    calc
      ‖gradient n‖ ≤
          ‖costaPhysicalHoleRescaledBoundaryGradient hHM (ε n) (hε n)
            α (u n)‖ :=
        (costaPhysicalHoleRescaledBoundaryGradient hHM (ε n) (hε n)
          α (u n)).norm_coe_le_norm (q n)
      ‖costaPhysicalHoleRescaledBoundaryGradient hHM (ε n) (hε n)
          α (u n)‖ ≤ ‖u n‖ / Real.pi :=
        costaPhysicalHoleRescaledBoundaryGradient_norm_le hHM (ε n) (hε n) α (u n)
      _ ≤ 1 / Real.pi :=
        div_le_div_of_nonneg_right (hu n) Real.pi_pos.le
  have hpairClose (n : ℕ) :
      dist (gradient n (normal n)) (-(gradient n y)) ≤
        (1 / Real.pi) * ‖normal n + y‖ := by
    have hlin : gradient n (normal n) - -(gradient n y) =
        gradient n (normal n + y) := by
      rw [sub_neg_eq_add, map_add]
    rw [dist_eq_norm, hlin]
    calc
      ‖gradient n (normal n + y)‖ ≤
          ‖gradient n‖ * ‖normal n + y‖ := (gradient n).le_opNorm _
      _ ≤ (1 / Real.pi) * ‖normal n + y‖ :=
        mul_le_mul_of_nonneg_right (hgradientNorm n) (norm_nonneg _)
  have hpairErrorBound (n : ℕ) :
      ‖gradient n (normal n) + gradient n y‖ ≤
        (1 / Real.pi) * ‖normal n + y‖ := by
    have h := hpairClose n
    simpa only [dist_eq_norm, sub_neg_eq_add] using h
  have hpairError : Tendsto
      (fun n => gradient n (normal n) + gradient n y) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hbound : Tendsto (fun n => (1 / Real.pi) * ‖normal n + y‖)
        atTop (𝓝 0) := by
      simpa using hnormalErrorNorm.const_mul (1 / Real.pi)
    exact squeeze_zero (fun n => norm_nonneg _) hpairErrorBound hbound
  have hgradientRadial : Tendsto (fun n => gradient n y) atTop
      (𝓝 gradientTrace) := by
    simpa [gradient] using hgradient
  have hnegativeGradient : Tendsto (fun n => -(gradient n y)) atTop
      (𝓝 (-gradientTrace)) := hgradientRadial.neg
  have hpair : Tendsto (fun n => gradient n (normal n)) atTop
      (𝓝 (-gradientTrace)) := by
    have heq : (fun n => gradient n (normal n)) =
        fun n => (gradient n (normal n) + gradient n y) +
          -(gradient n y) := by
      funext n
      ring
    rw [heq]
    simpa using hpairError.add hnegativeGradient

  have hrobinNormBound (n : ℕ) : ‖robin n‖ ≤
      ‖costaWeightedSourceBoundaryRobinContinuousOperator hHM
        (ε n) (hε n) (hεnormal n) α (u n)‖ := by
    dsimp [robin]
    calc
      ‖costaWeightedSourceBoundaryRobinReading hHM (ε n) (hε n)
          ((hεnormal n).trans_le (costaBoundaryNormalRadius_le hHM))
          α (u n) (q n)‖ =
        ‖costaWeightedSourceBoundaryRobinContinuousOperator hHM
          (ε n) (hε n) (hεnormal n) α (u n) (q n)‖ := by
            rw [costaWeightedSourceBoundaryRobinContinuousOperator_apply]
      _ ≤ ‖costaWeightedSourceBoundaryRobinContinuousOperator hHM
          (ε n) (hε n) (hεnormal n) α (u n)‖ :=
        (costaWeightedSourceBoundaryRobinContinuousOperator hHM
          (ε n) (hε n) (hεnormal n) α (u n)).norm_coe_le_norm (q n)
  have hrobinNorm : Tendsto (fun n => ‖robin n‖) atTop (𝓝 0) :=
    squeeze_zero (fun n => norm_nonneg _) hrobinNormBound hRobinNorm
  have hrobin : Tendsto robin atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa using hrobinNorm

  have hrobinFormula (n : ℕ) : robin n =
      Real.pi * cscale n * gradient n (normal n) + bvalue n := by
    simpa [robin, cscale, gradient, normal, bvalue] using
      costaWeightedSourceBoundaryRobinReading_rescaled_formula hHM (ε n)
        (hε n) (hεnormal n) α (u n) (q n)
  have hscaleCoefficient : Tendsto (fun n => Real.pi * cscale n) atTop
      (𝓝 1) := by
    have hpi : Tendsto (fun _ : ℕ => Real.pi) atTop (𝓝 Real.pi) :=
      tendsto_const_nhds
    have h := hpi.mul hconormal
    simpa [cscale, Real.pi_ne_zero] using h
  have hrobinProduct : Tendsto
      (fun n => Real.pi * cscale n * gradient n (normal n)) atTop
      (𝓝 (-gradientTrace)) := by
    simpa using hscaleCoefficient.mul hpair
  have hformulaLimit : Tendsto
      (fun n => Real.pi * cscale n * gradient n (normal n) + bvalue n)
      atTop (𝓝 (trace - gradientTrace)) := by
    have h := hrobinProduct.add hvalue
    simpa [sub_eq_add_neg, add_comm] using h
  have hrobinLimit : Tendsto
      (fun n => Real.pi * cscale n * gradient n (normal n) + bvalue n)
      atTop (𝓝 0) := by
    have heq : robin = fun n =>
        Real.pi * cscale n * gradient n (normal n) + bvalue n := by
      funext n
      exact hrobinFormula n
    rw [← heq]
    exact hrobin
  have hzero : (0 : ℝ) = trace - gradientTrace :=
    tendsto_nhds_unique hrobinLimit hformulaLimit
  linarith

/-- The synchronized annular diagonal transfers a vanishing true-boundary
Robin residual to the radial Robin condition for its exterior trace. The
residual is measured in the actual continuous-function norm on each moving
physical frontier. -/
theorem costaPhysicalHoleRescaledExteriorLimit_robin_trace_of_diagonal
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hαpos : 0 < (α : ℝ)) (εcap : ℝ)
    (sequence : ℕ → CostaRescaledHessianDatum hHM α εcap)
    (hε : Tendsto (fun n => (sequence n).ε) atTop (𝓝 0))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Fv : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Fg : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Fh : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Lh : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (hlimV : ∀ i, Tendsto (fun n => Fv i (φ n)) atTop (𝓝 (Lv i)))
    (hlimG : ∀ i, Tendsto (fun n => Fg i (φ n)) atTop (𝓝 (Lg i)))
    (hlimH : ∀ i, Tendsto (fun n => Fh i (φ n)) atTop (𝓝 (Lh i)))
    (hactualV : ∀ i, ∀ᶠ n in atTop, ∀ y,
      Fv i (φ n) y = costaRescaledValueFieldFamily hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) α εcap (sequence (φ n)) y)
    (hactualG : ∀ i, ∀ᶠ n in atTop, ∀ y,
      Fg i (φ n) y = costaRescaledGradientFieldFamily hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) α εcap (sequence (φ n)) y)
    (hactualH : ∀ i, ∀ᶠ n in atTop, ∀ y,
      Fh i (φ n) y = costaRescaledHessianFieldFamily hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) α εcap (sequence (φ n)) y)
    (hcompatV : ∀ i j (hij : i ≤ j) y,
      Lv i y = Lv j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (hcompatG : ∀ i j (hij : i ≤ j) y,
      Lg i y = Lg j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (hcompatH : ∀ i j (hij : i ≤ j) y,
      Lh i y = Lh j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (hRobinRadius : ∀ n, (sequence n).ε < costaBoundaryNormalRadius hHM)
    (hRobinNorm : Tendsto
      (fun n => ‖costaWeightedSourceBoundaryRobinContinuousOperator hHM
        (sequence n).ε (sequence n).hε (hRobinRadius n) α (sequence n).u‖)
      atTop (𝓝 0))
    (jet : CostaRescaledExteriorBoundaryJetCertificate Lv Lg Lh)
    (y : ℂ) (hy : ‖y‖ = 1) :
    ∃ trace gradientTrace : ℝ, ∃ χ : ℕ → ℕ, StrictMono χ ∧
      ∃ t : ℕ → ℝ, ∃ q : ℕ → CostaParameterTorus,
        ∃ hfront : ∀ n,
          q n ∈ frontier (costaPhysicalHoleDomain (sequence (χ n)).ε),
        ∃ hboundaryRadius : ∀ n,
          (sequence (χ n)).ε < costaBoundaryNormalRadius hHM,
          (∀ n, 0 < t n ∧
            t n < costaBoundaryTraceRadius n * (sequence (χ n)).ε / Real.pi ∧
            |Real.pi * t n / (sequence (χ n)).ε - 1| <
              costaBoundaryTraceRadius n - 1 ∧
            q n = costaTorusProjection (omega + t n • y)) ∧
          Tendsto (fun n => costaPhysicalHoleRescaledBoundaryValue hHM
            (sequence (χ n)).ε (sequence (χ n)).hε α (sequence (χ n)).u
            ⟨q n, hfront n⟩) atTop (𝓝 trace) ∧
          Tendsto (fun n => costaBoundaryFlatOutwardNormal (sequence (χ n)).ε
            ⟨q n, hfront n⟩) atTop (𝓝 (-y)) ∧
          Tendsto (fun n => costaBoundaryConormalScale hHM (sequence (χ n)).ε
            ((hboundaryRadius n).trans_le (costaBoundaryNormalRadius_le hHM))
            ⟨q n, hfront n⟩) atTop (𝓝 (1 / Real.pi)) ∧
          Tendsto (fun n => costaPhysicalHoleRescaledBoundaryGradient hHM
            (sequence (χ n)).ε (sequence (χ n)).hε α (sequence (χ n)).u
            ⟨q n, hfront n⟩ y) atTop (𝓝 gradientTrace) ∧
          trace = gradientTrace ∧
          trace = costaRescaledExteriorBoundaryValueTrace Lv Lg
            jet.valueDerivative (1 / Real.pi) (by positivity)
            jet.gradientBound ⟨y, hy⟩ ∧
          gradientTrace =
            (costaRescaledExteriorBoundaryGradientTrace Lg Lh
              jet.gradientDerivative (1 / Real.pi ^ 2) (by positivity)
              jet.hessianBound ⟨y, hy⟩) y := by
  obtain ⟨trace, χ, hχ, t, q, hfront, hboundaryRadius,
      ⟨hcross, hvalue, hnormal, hconormal,
        ⟨gradientTrace, hgradient, htraceCanonical, hgradientCanonical⟩⟩⟩ :=
    costaPhysicalHoleRescaledExteriorLimit_value_boundary_sequence_tendsto_of_diagonal
      hHM α hαpos εcap sequence hε φ hφ Fv Fg Fh Lv Lg Lh
      hlimV hlimG hlimH hactualV hactualG hactualH hcompatV hcompatG hcompatH
      jet y hy
  have hRobinNormSubseq : Tendsto
      (fun n => ‖costaWeightedSourceBoundaryRobinContinuousOperator hHM
        (sequence (χ n)).ε (sequence (χ n)).hε (hRobinRadius (χ n)) α
          (sequence (χ n)).u‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using hRobinNorm.comp hχ.tendsto_atTop
  have htraceEq := costaPhysicalHoleBoundaryRobinResidual_tendsto_zero_implies_radial_trace_eq
    hHM (fun n => (sequence (χ n)).ε) (fun n => (sequence (χ n)).hε)
    (fun n => hRobinRadius (χ n)) α (fun n => (sequence (χ n)).u)
    (fun n => (sequence (χ n)).hu) (fun n => ⟨q n, hfront n⟩) y hy
    trace gradientTrace hvalue hgradient hnormal hconormal hRobinNormSubseq
  exact ⟨trace, gradientTrace, χ, hχ, t, q, hfront, hboundaryRadius,
    ⟨hcross, hvalue, hnormal, hconormal, hgradient, htraceEq,
      htraceCanonical, hgradientCanonical⟩⟩


end SteklovLean.Costa
