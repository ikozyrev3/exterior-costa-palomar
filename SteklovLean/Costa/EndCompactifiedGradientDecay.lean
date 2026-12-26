module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import SteklovLean.Costa.ArticleWeightedSourceEndDipole

@[expose] public section

/-! Decay estimate for the gradient of a logarithmic graph with C² compactified
remainder. The derivative calculations adapt the bounded-gradient proof in
`Statement/RegularEndGradientAdapter.lean`, preserving its sharper bound. -/
open scoped ContDiff RealInnerProductSpace Topology
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Filter

def articlePlanarInversionFDeriv (x : Plane) : Plane →L[ℝ] Plane :=
  (‖x‖ ^ 2)⁻¹ • (1 : Plane →L[ℝ] Plane) +
    ((-((‖x‖ ^ 2) ^ 2)⁻¹ * 2) • innerSL ℝ x).smulRight x

theorem differentiableAt_articlePlanarInversion {x : Plane} (hx : x ≠ 0) :
    DifferentiableAt ℝ articlePlanarInversion x := by
  have hsq : DifferentiableAt ℝ (fun z : Plane => ‖z‖ ^ 2) x :=
    (hasStrictFDerivAt_norm_sq x).differentiableAt
  have hq : DifferentiableAt ℝ (fun z : Plane => (‖z‖ ^ 2)⁻¹) x :=
    (differentiableAt_inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).comp x hsq
  change DifferentiableAt ℝ ((fun z : Plane => (‖z‖ ^ 2)⁻¹) •
    (id : Plane → Plane)) x
  exact hq.smul differentiableAt_id

theorem fderiv_articlePlanarInversion {x : Plane} (hx : x ≠ 0) :
    fderiv ℝ articlePlanarInversion x = articlePlanarInversionFDeriv x := by
  have hsq : DifferentiableAt ℝ (fun z : Plane => ‖z‖ ^ 2) x :=
    (hasStrictFDerivAt_norm_sq x).differentiableAt
  have hq : DifferentiableAt ℝ (fun z : Plane => (‖z‖ ^ 2)⁻¹) x :=
    (differentiableAt_inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).comp x hsq
  have hqderiv : fderiv ℝ (fun z : Plane => (‖z‖ ^ 2)⁻¹) x =
      (-((‖x‖ ^ 2) ^ 2)⁻¹ * 2) • innerSL ℝ x := by
    calc
      _ = fderiv ℝ ((fun t : ℝ => t⁻¹) ∘ (fun z : Plane => ‖z‖ ^ 2)) x := rfl
      _ = (fderiv ℝ (fun t : ℝ => t⁻¹) (‖x‖ ^ 2)).comp
          (fderiv ℝ (fun z : Plane => ‖z‖ ^ 2) x) :=
            fderiv_comp x
              (differentiableAt_inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))) hsq
      _ = (-((‖x‖ ^ 2) ^ 2)⁻¹ * 2) • innerSL ℝ x := by
        rw [fderiv_inv, fderiv_norm_sq_apply]
        ext u
        simp [innerSL_apply_apply]
        ring
  calc
    fderiv ℝ articlePlanarInversion x =
        (‖x‖ ^ 2)⁻¹ • (1 : Plane →L[ℝ] Plane) +
          (fderiv ℝ (fun z : Plane => (‖z‖ ^ 2)⁻¹) x).smulRight x := by
      change fderiv ℝ ((fun z : Plane => (‖z‖ ^ 2)⁻¹) •
        (id : Plane → Plane)) x = _
      rw [fderiv_smul hq differentiableAt_id]
      ext u
      simp
    _ = articlePlanarInversionFDeriv x := by
      rw [hqderiv]
      rfl

theorem norm_articlePlanarInversionFDeriv_le {x : Plane} (hx : x ≠ 0) :
    ‖articlePlanarInversionFDeriv x‖ ≤ 3 * (‖x‖ ^ 2)⁻¹ := by
  let q : ℝ := (‖x‖ ^ 2)⁻¹
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hcabs : |(-((‖x‖ ^ 2) ^ 2)⁻¹ * 2 : ℝ)| =
      2 * ((‖x‖ ^ 2) ^ 2)⁻¹ := by
    rw [abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hsecond : ‖((-((‖x‖ ^ 2) ^ 2)⁻¹ * 2) • innerSL ℝ x).smulRight x‖ =
      2 * q := by
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs,
      hcabs, innerSL_apply_norm]
    dsimp [q]
    have hn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
    field_simp [hn]
  calc
    ‖articlePlanarInversionFDeriv x‖ ≤
        ‖q • (1 : Plane →L[ℝ] Plane)‖ +
          ‖((-((‖x‖ ^ 2) ^ 2)⁻¹ * 2) • innerSL ℝ x).smulRight x‖ := by
            simpa [articlePlanarInversionFDeriv, q] using
              (norm_add_le (q • (1 : Plane →L[ℝ] Plane))
                (((-((‖x‖ ^ 2) ^ 2)⁻¹ * 2) • innerSL ℝ x).smulRight x))
    _ = q + 2 * q := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hq, norm_one, hsecond]
      ring
    _ = 3 * (‖x‖ ^ 2)⁻¹ := by dsimp [q]; field_simp; ring

theorem hasFDerivAt_log_norm {x : Plane} (hx : x ≠ 0) :
    HasFDerivAt (fun z : Plane => Real.log ‖z‖)
      ((‖x‖ ^ 2)⁻¹ • innerSL ℝ x) x := by
  have hn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hsquare : HasFDerivAt (fun z : Plane => ‖z‖ ^ 2)
      (2 • innerSL ℝ x) x := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hlog := hsquare.log hn
  have hhalf := hlog.const_smul (1 / 2 : ℝ)
  have hfun : (fun z : Plane => Real.log ‖z‖) =ᶠ[𝓝 x]
      (fun z => (1 / 2 : ℝ) * Real.log (‖z‖ ^ 2)) := by
    filter_upwards [eventually_ne_nhds hx] with z hz
    rw [Real.log_pow]
    ring
  have hderiv : (1 / 2 : ℝ) •
      ((‖x‖ ^ 2)⁻¹ • (2 • innerSL ℝ x)) =
      (‖x‖ ^ 2)⁻¹ • innerSL ℝ x := by module
  exact (hhalf.congr_fderiv hderiv).congr_of_eventuallyEq hfun

/-- A logarithmic graph with a C² correction across the inverted puncture has
horizontal gradient bounded by a constant divided by the radius. -/
theorem costaCompactifiedGraph_gradient_decay
    (f : Plane → ℝ) (R a : ℝ) (h : Plane → ℝ) (b : ℝ)
    (hh : ContDiffAt ℝ 2 h 0)
    (hgraph : ∀ x : Plane, R ≤ ‖x‖ →
      f x = a * Real.log ‖x‖ + b + h (articlePlanarInversion x)) :
    ∃ S K : ℝ, R ≤ S ∧ 0 ≤ K ∧ ∀ x : Plane, S ≤ ‖x‖ →
      ‖fderiv ℝ f x‖ ≤ K / ‖x‖ := by
  obtain ⟨U, hU, hUcont⟩ := hh.contDiffOn (m := (2 : WithTop ℕ∞))
    (by norm_num) (by simp)
  obtain ⟨δU, hδU, hballU⟩ := Metric.mem_nhds_iff.mp hU
  have hDfcont : ContinuousAt (fderiv ℝ h) 0 := hh.continuousAt_fderiv (by norm_num)
  have hDfnear : {y : Plane | fderiv ℝ h y ∈ Metric.ball (fderiv ℝ h 0) 1} ∈
      𝓝 (0 : Plane) := by
    change ∀ᶠ y : Plane in 𝓝 (0 : Plane),
      fderiv ℝ h y ∈ Metric.ball (fderiv ℝ h 0) 1
    exact hDfcont.eventually (Metric.ball_mem_nhds _ (by norm_num))
  obtain ⟨δD, hδD, hballD⟩ := Metric.mem_nhds_iff.mp hDfnear
  let r := min δU δD
  have hr : 0 < r := by dsimp [r]; positivity
  have hhalfU : r / 2 < δU := by dsimp [r]; have := min_le_left δU δD; linarith
  have hhalfD : r / 2 < δD := by dsimp [r]; have := min_le_right δU δD; linarith
  have hUball : Metric.ball (0 : Plane) (r / 2) ⊆ U := by
    intro y hy
    apply hballU
    have hy' : dist y 0 < r / 2 := by simpa only [Metric.mem_ball] using hy
    exact lt_trans hy' hhalfU
  have hDball : Metric.ball (0 : Plane) (r / 2) ⊆
      {y : Plane | fderiv ℝ h y ∈ Metric.ball (fderiv ℝ h 0) 1} := by
    intro y hy
    apply hballD
    have hy' : dist y 0 < r / 2 := by simpa only [Metric.mem_ball] using hy
    exact lt_trans hy' hhalfD
  have hUcont' := hUcont.mono hUball
  let A := ‖fderiv ℝ h 0‖ + 1
  let K := |a| + 3 * A
  let S := max (R + 1) (max 1 (4 / r))
  have hRS : R < S := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hSone : 1 ≤ S := le_trans (le_max_left _ _) (le_max_right _ _)
  refine ⟨S, K, hRS.le, ?_, ?_⟩
  · dsimp [K, A]; positivity
  · intro x hxS
    have hxlarge : 4 / r ≤ ‖x‖ := le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) hxS)
    have hxone : 1 ≤ ‖x‖ := le_trans hSone hxS
    have hxnorm : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hxone
    have hxne : x ≠ 0 := norm_pos_iff.mp hxnorm
    have hinvNorm := norm_articlePlanarInversion hxne
    have hinvsmall : ‖articlePlanarInversion x‖ < r / 2 := by
      rw [hinvNorm]
      have hrecip := one_div_le_one_div_of_le (show 0 < 4 / r by positivity) hxlarge
      calc
        ‖x‖⁻¹ = 1 / ‖x‖ := by simp [one_div]
        _ ≤ 1 / (4 / r) := hrecip
        _ = r / 4 := by field_simp
        _ < r / 2 := by linarith [hr]
    have hyU : articlePlanarInversion x ∈ Metric.ball (0 : Plane) (r / 2) := by
      simpa only [Metric.mem_ball, dist_zero_right] using hinvsmall
    have hyD := hDball hyU
    have hderivBound : ‖fderiv ℝ h (articlePlanarInversion x)‖ ≤ A := by
      have hdiff : ‖fderiv ℝ h (articlePlanarInversion x) - fderiv ℝ h 0‖ < 1 := by
        change fderiv ℝ h (articlePlanarInversion x) ∈
          Metric.ball (fderiv ℝ h 0) 1 at hyD
        simpa only [Metric.mem_ball, dist_eq_norm] using hyD
      calc
        ‖fderiv ℝ h (articlePlanarInversion x)‖ ≤
            ‖fderiv ℝ h (articlePlanarInversion x) - fderiv ℝ h 0‖ +
              ‖fderiv ℝ h 0‖ := by
                have := norm_add_le (fderiv ℝ h (articlePlanarInversion x) - fderiv ℝ h 0)
                  (fderiv ℝ h 0)
                simpa [sub_add_cancel] using this
        _ ≤ 1 + ‖fderiv ℝ h 0‖ := by linarith
        _ = A := by dsimp [A]; ring
    have hlog := (hasFDerivAt_log_norm hxne).const_mul a
    have hcorrection : HasFDerivAt (h ∘ articlePlanarInversion)
        ((fderiv ℝ h (articlePlanarInversion x)).comp (fderiv ℝ articlePlanarInversion x)) x := by
      have hcontAt := hUcont'.contDiffAt (Metric.isOpen_ball.mem_nhds hyU)
      exact hcontAt.differentiableAt (by norm_num) |>.hasFDerivAt.comp x
        (differentiableAt_articlePlanarInversion hxne).hasFDerivAt
    have hmodel : HasFDerivAt
        (fun z : Plane => a * Real.log ‖z‖ + b + h (articlePlanarInversion z))
        (a • ((‖x‖ ^ 2)⁻¹ • innerSL ℝ x) +
          (fderiv ℝ h (articlePlanarInversion x)).comp (fderiv ℝ articlePlanarInversion x)) x := by
      have hadd := hlog.add hcorrection
      have hsum := hadd.const_add b
      convert hsum using 1 <;> ext z <;> simp [Function.comp_apply] <;> ring
    have hlt : R < ‖x‖ := lt_of_lt_of_le hRS hxS
    have hlocal' : ∀ᶠ z : Plane in 𝓝 x, ‖z‖ ∈ Set.Ioi R :=
      continuous_norm.continuousAt.eventually
        (isOpen_Ioi.mem_nhds (show ‖x‖ ∈ Set.Ioi R from hlt))
    have hlocal : ∀ᶠ z : Plane in 𝓝 x, R ≤ ‖z‖ := by
      filter_upwards [hlocal'] with z hz
      exact le_of_lt hz
    have hgraphLocal : (fun z : Plane => f z) =ᶠ[𝓝 x]
        (fun z => a * Real.log ‖z‖ + b + h (articlePlanarInversion z)) := by
      filter_upwards [hlocal] with z hz
      exact hgraph z hz
    have hEderiv := hmodel.congr_of_eventuallyEq hgraphLocal
    have hlogEq : ‖a • ((‖x‖ ^ 2)⁻¹ • innerSL ℝ x)‖ = |a| * (1 / ‖x‖) := by
      have hq : 0 ≤ (‖x‖ ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
      have hrecip : 1 / ‖x‖ ≤ 1 := by
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hxone
        simpa using this
      have hqnorm : ‖(‖x‖ ^ 2)⁻¹‖ = (‖x‖ ^ 2)⁻¹ := by
        rw [Real.norm_eq_abs, abs_of_nonneg hq]
      rw [norm_smul, norm_smul, innerSL_apply_norm, hqnorm]
      have hnorm : ‖x‖ ≠ 0 := ne_of_gt hxnorm
      dsimp [one_div]
      field_simp [hnorm]
    have hlogBound := hlogEq.le
    have hqle : (‖x‖ ^ 2)⁻¹ ≤ 1 := by
      have hnormsq : 1 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
      have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hnormsq
      simpa using h
    have hinvBound : ‖fderiv ℝ articlePlanarInversion x‖ ≤ 3 * (‖x‖ ^ 2)⁻¹ := by
      rw [fderiv_articlePlanarInversion hxne]
      exact norm_articlePlanarInversionFDeriv_le hxne
    have hqrecip : (‖x‖ ^ 2)⁻¹ ≤ 1 / ‖x‖ := by
      have hsq : ‖x‖ ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
      simpa [one_div] using one_div_le_one_div_of_le hxnorm hsq
    have hcorrectionBound : ‖(fderiv ℝ h (articlePlanarInversion x)).comp
        (fderiv ℝ articlePlanarInversion x)‖ ≤ 3 * A * (1 / ‖x‖) := by
      calc
        _ ≤ ‖fderiv ℝ h (articlePlanarInversion x)‖ *
            ‖fderiv ℝ articlePlanarInversion x‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ A * (3 * (‖x‖ ^ 2)⁻¹) := by
          exact mul_le_mul hderivBound hinvBound
            (norm_nonneg _) (by positivity)
        _ ≤ A * (3 * (1 / ‖x‖)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqrecip (by norm_num)) (by dsimp [A]; positivity)
        _ = 3 * A * (1 / ‖x‖) := by ring
    rw [hEderiv.fderiv]
    dsimp [K]
    calc
      ‖a • ((‖x‖ ^ 2)⁻¹ • innerSL ℝ x) +
          (fderiv ℝ h (articlePlanarInversion x)).comp (fderiv ℝ articlePlanarInversion x)‖ ≤
        ‖a • ((‖x‖ ^ 2)⁻¹ • innerSL ℝ x)‖ +
          ‖(fderiv ℝ h (articlePlanarInversion x)).comp (fderiv ℝ articlePlanarInversion x)‖ := norm_add_le _ _
      _ ≤ |a| * (1 / ‖x‖) + 3 * A * (1 / ‖x‖) := add_le_add hlogBound hcorrectionBound
      _ = (|a| + 3 * A) / ‖x‖ := by ring


/-- A logarithmic graph with a C² compactified remainder has horizontal
gradient tending to zero along the planar exterior. -/
theorem costaCompactifiedGraph_gradient_tends_zero
    (f : Plane → ℝ) (R a : ℝ) (h : Plane → ℝ) (b : ℝ)
    (hh : ContDiffAt ℝ 2 h 0)
    (hgraph : ∀ x : Plane, R ≤ ‖x‖ →
      f x = a * Real.log ‖x‖ + b + h (articlePlanarInversion x)) :
    ∀ δ : ℝ, 0 < δ → ∃ S : ℝ, ∀ x : Plane, S ≤ ‖x‖ → ‖fderiv ℝ f x‖ < δ := by
  obtain ⟨S,K,hRS,hK,hbound⟩ := costaCompactifiedGraph_gradient_decay f R a h b hh hgraph
  intro δ hδ
  refine ⟨max S ((K+1)/δ),?_⟩
  intro x hx
  have hS : S ≤ ‖x‖ := (le_max_left _ _).trans hx
  have hh : (K+1)/δ ≤ ‖x‖ := (le_max_right _ _).trans hx
  have hnorm : 0 < ‖x‖ := lt_of_lt_of_le (by positivity : 0 < (K+1)/δ) hh
  have hδnorm : K + 1 ≤ ‖x‖ * δ := (div_le_iff₀ hδ).mp hh
  have hlt : K / ‖x‖ < δ := (div_lt_iff₀ hnorm).mpr (by nlinarith)
  exact (hbound x hS).trans_lt hlt

/-- A scaled compactified Costa log graph has vanishing horizontal gradient. -/
theorem costaScaledCompactifiedLogGraphHeight_gradient_tends_zero
    (h : CostaEndPlane → ℝ) (a b scale : ℝ) (hh : ContDiffAt ℝ 2 h 0) :
    ∀ δ : ℝ, 0 < δ → ∃ S : ℝ, ∀ x : CostaEndPlane, S ≤ ‖x‖ →
      ‖fderiv ℝ (costaScaledCompactifiedLogGraphHeight h a b scale) x‖ < δ := by
  let hScaled : CostaEndPlane → ℝ := fun y => h (scale • y)
  have hscale : ContDiffAt ℝ ∞ (fun y : CostaEndPlane => scale • y) 0 := by fun_prop
  have hScaledAt : ContDiffAt ℝ 2 hScaled 0 := by
    have hh0 : ContDiffAt ℝ 2 h (scale • (0 : CostaEndPlane)) := by simpa using hh
    change ContDiffAt ℝ 2 (h ∘ (fun y : CostaEndPlane => scale • y)) 0
    exact ContDiffAt.comp (f := fun y : CostaEndPlane => scale • y)
      (g := h) 0 hh0 (hscale.of_le (by norm_num))
  apply costaCompactifiedGraph_gradient_tends_zero _ 1 a hScaled b hScaledAt
  intro x hx
  simp [costaScaledCompactifiedLogGraphHeight, hScaled]

end SteklovLean.Costa
