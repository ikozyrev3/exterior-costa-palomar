module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import SteklovLean.Costa.PhysicalHoleRobinCovariance

@[expose] public section

/-! The actual conformal metric coefficient has value `pi^2` and vanishing
first derivative at the saddle. This is the first-jet part of the coefficient
estimate used when normalizing the shrinking Robin boundary in Step 1 of
`prop:uniform`; the quadratic remainder is proved below. The uniform rescaled
boundary geometry and Schauder estimates remain separate. -/
noncomputable section
namespace SteklovLean.Costa

open Filter
open scoped Topology

/-- The squared conformal density of the actual local Costa parametrization,
extended to the saddle using its analytic differential. -/
def costaSaddleMetricDensity (z : ℂ) : ℝ :=
  ∑ j : Fin 3, (saddleRealDifferential z 1 j) ^ 2

/-- The derivative at the saddle of the real tangent field in the first
coordinate direction. -/
def costaSaddleMetricTangentDerivative : ℂ →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun j ↦ Complex.reCLM.comp
    (((![0, 0, costaA / 2] j) : ℂ) • (1 : ℂ →L[ℝ] ℂ))

lemma hasFDerivAt_saddleRealDifferential_one_at_saddle :
    HasFDerivAt (fun z ↦ saddleRealDifferential z 1)
      costaSaddleMetricTangentDerivative omega := by
  apply hasFDerivAt_pi.mpr
  intro j
  have h := Complex.reCLM.hasFDerivAt.comp omega
    (hasDerivAt_saddleDifferential j).complexToReal_fderiv
  have hfun : (fun z : ℂ => saddleRealDifferential z 1 j) =
      (fun z => (saddleDifferential z j).re) := by
    funext z
    simp [saddleRealDifferential]
  rw [hfun]
  convert h using 1 <;> rfl

lemma costaSaddleMetricDensity_at_saddle :
    costaSaddleMetricDensity omega = Real.pi ^ 2 := by
  rw [costaSaddleMetricDensity, saddleRealDifferential_omega_apply]
  simp [Fin.sum_univ_three]

lemma costaSaddleMetricDensity_hasFDerivAt_saddle :
    HasFDerivAt costaSaddleMetricDensity (0 : ℂ →L[ℝ] ℝ) omega := by
  have hcoord (j : Fin 3) :
      HasFDerivAt (fun z : ℂ => (saddleRealDifferential z 1 j) ^ 2)
        (((2 : ℝ) * (saddleRealDifferential omega 1 j)) •
          ((ContinuousLinearMap.proj j).comp costaSaddleMetricTangentDerivative)) omega := by
    have h := (ContinuousLinearMap.proj j).hasFDerivAt.comp omega
      hasFDerivAt_saddleRealDifferential_one_at_saddle
    simpa using h.pow 2
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun j _ => hcoord j
  have hzero : ∑ j : Fin 3,
      ((2 : ℝ) * (saddleRealDifferential omega 1 j)) •
        ((ContinuousLinearMap.proj j).comp costaSaddleMetricTangentDerivative) = 0 := by
    ext z
    simp [saddleRealDifferential_omega_apply, costaSaddleMetricTangentDerivative,
      Fin.sum_univ_three]
  rw [hzero] at hsum
  convert hsum using 1 <;> rfl

lemma costaSaddleMetricDensity_contDiffAt_saddle :
    ContDiffAt ℝ 2 costaSaddleMetricDensity omega := by
  have hcoord (j : Fin 3) :
      ContDiffAt ℝ 2 (fun z ↦ saddleRealDifferential z 1 j) omega := by
    have h : ContDiffAt ℝ 2 (fun z ↦ (saddleDifferential z j).re) omega := by
      exact Complex.reCLM.contDiff.contDiffAt.comp omega
        ((analyticAt_saddleDifferential j).contDiffAt.restrict_scalars ℝ)
    simpa [saddleRealDifferential] using h
  change ContDiffAt ℝ 2 (fun z ↦ ∑ j : Fin 3, (saddleRealDifferential z 1 j) ^ 2) omega
  apply ContDiffAt.sum (s := Finset.univ)
  intro j hj
  exact (hcoord j).pow 2

/-- The vanishing first jet and local C² regularity imply the quadratic
remainder required for the saddle metric coefficient in Step 1. -/
lemma costaSaddleMetricDensity_quadratic_remainder :
    (fun z : ℂ ↦ costaSaddleMetricDensity z - costaSaddleMetricDensity omega) =O[𝓝 omega]
      (fun z ↦ ‖z - omega‖ ^ (2 : ℝ)) := by
  have hC2 := costaSaddleMetricDensity_contDiffAt_saddle
  have hC1deriv : ContDiffAt ℝ 1 (fderiv ℝ costaSaddleMetricDensity) omega :=
    hC2.fderiv_right (by norm_num)
  have hderivDiff : DifferentiableAt ℝ (fderiv ℝ costaSaddleMetricDensity) omega :=
    hC1deriv.differentiableAt (by norm_num)
  have hderivO := hderivDiff.isBigO_sub
  have hzero : fderiv ℝ costaSaddleMetricDensity omega = 0 :=
    costaSaddleMetricDensity_hasFDerivAt_saddle.fderiv
  have hderivO' : (fderiv ℝ costaSaddleMetricDensity) =O[𝓝 omega] (fun z ↦ z - omega) := by
    simpa [hzero] using hderivO
  obtain ⟨C, hC⟩ := hderivO'.bound
  have hC' : ∀ᶠ z in 𝓝 omega,
      ‖fderiv ℝ costaSaddleMetricDensity z‖ ≤ C * ‖z - omega‖ := by
    simpa using hC
  have hderivO'' : (fderiv ℝ costaSaddleMetricDensity) =O[𝓝 omega]
      (fun z ↦ ‖z - omega‖ ^ (1 : ℝ)) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [hC'] with z hz
    simpa using hz
  have hdiffEventually : ∀ᶠ z in 𝓝 omega,
      DifferentiableAt ℝ costaSaddleMetricDensity z := by
    filter_upwards [hC2.eventually (by norm_num)] with z hz
    exact hz.differentiableAt (by norm_num)
  have hquad := sub_isBigO_norm_rpow_add_one_of_fderiv (f := costaSaddleMetricDensity)
    (a := omega) (r := 1) (by norm_num) hdiffEventually hderivO''
  have hpow : (1 : ℝ) + 1 = 2 := by norm_num
  simpa only [hpow] using hquad

lemma costaSaddleMetricDensity_quadratic_remainder_at_zero :
    (fun w : ℂ ↦ costaSaddleMetricDensity (omega + w) - Real.pi ^ 2) =O[𝓝 0]
      (fun w ↦ ‖w‖ ^ (2 : ℝ)) := by
  have h := costaSaddleMetricDensity_quadratic_remainder
  have hconst : ContinuousAt (fun _ : ℂ ↦ omega) 0 := continuousAt_const
  have hid : ContinuousAt (fun w : ℂ ↦ w) 0 := continuousAt_id
  have ht' := (hconst.add hid).tendsto
  have ht : Tendsto (fun w : ℂ ↦ omega + w) (𝓝 0) (𝓝 omega) := by
    have hfun : ((fun _ : ℂ ↦ omega) + fun w : ℂ ↦ w) =
        (fun w ↦ omega + w) := by
      funext w
      rfl
    rw [hfun] at ht'
    simpa using ht'
  have hc := h.comp_tendsto ht
  convert hc using 1 <;> ext w <;> simp [costaSaddleMetricDensity_at_saddle,
    add_sub_cancel_left]

lemma costaSaddleMetricDensity_nonneg (z : ℂ) :
    0 ≤ costaSaddleMetricDensity z := by
  exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _

/-- The actual normalized Robin coefficient in the saddle coordinate `w`.
It is `pi * exp(-phi)` because the local metric density is `exp(2*phi)`. -/
def costaSaddleMetricRoot (w : ℂ) : ℝ :=
  Real.sqrt (costaSaddleMetricDensity (omega + w))

def costaSaddleNormalizedRobinCoefficient (w : ℂ) : ℝ :=
  Real.pi / costaSaddleMetricRoot w

lemma costaSaddleMetricRoot_continuousAt_zero :
    ContinuousAt costaSaddleMetricRoot 0 := by
  have hbase : ContinuousAt (fun z : ℂ ↦ costaSaddleMetricDensity z) omega :=
    costaSaddleMetricDensity_contDiffAt_saddle.continuousAt
  have hshift : ContinuousAt (fun w : ℂ ↦ omega + w) 0 := by fun_prop
  have hbase' : ContinuousAt (fun z : ℂ ↦ costaSaddleMetricDensity z) (omega + 0) := by
    simpa using hbase
  have hdensity : ContinuousAt (fun w : ℂ ↦ costaSaddleMetricDensity (omega + w)) 0 :=
    ContinuousAt.comp (g := costaSaddleMetricDensity)
      (f := fun w : ℂ ↦ omega + w) (x := 0) hbase' hshift
  change ContinuousAt (fun w : ℂ ↦ Real.sqrt (costaSaddleMetricDensity (omega + w))) 0
  exact Real.continuous_sqrt.continuousAt.comp hdensity

lemma costaSaddleMetricRoot_gt_half_pi_eventually :
    ∀ᶠ w in 𝓝 0, Real.pi / 2 < costaSaddleMetricRoot w := by
  have hroot := costaSaddleMetricRoot_continuousAt_zero
  have hvalue : costaSaddleMetricRoot 0 = Real.pi := by
    simp [costaSaddleMetricRoot, costaSaddleMetricDensity_at_saddle,
      Real.sqrt_sq_eq_abs, abs_of_pos Real.pi_pos]
  have hhalf : Real.pi / 2 < Real.pi := by nlinarith [Real.pi_pos]
  have hIoi : Set.Ioi (Real.pi / 2) ∈ 𝓝 (costaSaddleMetricRoot 0) := by
    rw [hvalue]
    exact isOpen_Ioi.mem_nhds hhalf
  have hevent := hroot.tendsto.eventually hIoi
  filter_upwards [hevent] with w hw
  simpa only [Set.mem_Ioi] using hw

/-- The article's coefficient `pi * exp(-phi)` differs from its limiting
value `1` by `O(|w|^2)` in the actual saddle coordinate. -/
lemma costaSaddleNormalizedRobinCoefficient_quadratic_remainder :
    (fun w : ℂ ↦ costaSaddleNormalizedRobinCoefficient w - 1) =O[𝓝 0]
      (fun w ↦ ‖w‖ ^ (2 : ℝ)) := by
  obtain ⟨C, hCpos, hCwith⟩ := costaSaddleMetricDensity_quadratic_remainder_at_zero.exists_pos
  have hC : ∀ᶠ w in 𝓝 0,
      ‖costaSaddleMetricDensity (omega + w) - Real.pi ^ 2‖ ≤
        C * ‖w‖ ^ (2 : ℝ) := by
    rw [Asymptotics.IsBigOWith_def] at hCwith
    filter_upwards [hCwith] with w hw
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hw
  have hlocal : ∀ᶠ w in 𝓝 0,
      ‖costaSaddleNormalizedRobinCoefficient w - 1‖ ≤
        (4 * C / (3 * Real.pi ^ 2)) * ‖w‖ ^ (2 : ℝ) := by
    filter_upwards [costaSaddleMetricRoot_gt_half_pi_eventually, hC] with w hroot hG
    let d := costaSaddleMetricRoot w
    let g := costaSaddleMetricDensity (omega + w)
    have hdpos : 0 < d := by dsimp [d]; linarith [Real.pi_pos]
    have hdplus : 0 < d + Real.pi := by positivity
    have hdenpos : 0 < d * (d + Real.pi) := mul_pos hdpos hdplus
    have hden : 3 * Real.pi ^ 2 / 4 ≤ d * (d + Real.pi) := by
      have hprod := mul_nonneg (sub_nonneg.mpr hroot.le)
        (by positivity : 0 ≤ d + 3 * Real.pi / 2)
      nlinarith [hprod]
    have hsquare : d ^ 2 = g := by
      dsimp [d, g, costaSaddleMetricRoot]
      exact Real.sq_sqrt (costaSaddleMetricDensity_nonneg _)
    have hidentity : costaSaddleNormalizedRobinCoefficient w - 1 =
        -(g - Real.pi ^ 2) / (d * (d + Real.pi)) := by
      change Real.pi / d - 1 = -(g - Real.pi ^ 2) / (d * (d + Real.pi))
      field_simp [hdpos.ne', hdplus.ne']
      nlinarith [hsquare]
    have hfactor : 1 ≤ (4 / (3 * Real.pi ^ 2)) * (d * (d + Real.pi)) := by
      calc
        1 = (4 / (3 * Real.pi ^ 2)) * (3 * Real.pi ^ 2 / 4) := by
          field_simp [Real.pi_ne_zero]
        _ ≤ (4 / (3 * Real.pi ^ 2)) * (d * (d + Real.pi)) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
    have hnorm :
        ‖costaSaddleNormalizedRobinCoefficient w - 1‖ ≤
          (4 / (3 * Real.pi ^ 2)) * ‖g - Real.pi ^ 2‖ := by
      rw [hidentity, norm_div, norm_neg,
        Real.norm_of_nonneg hdenpos.le]
      apply (div_le_iff₀ hdenpos).2
      have hN := norm_nonneg (g - Real.pi ^ 2)
      calc
        ‖g - Real.pi ^ 2‖ = 1 * ‖g - Real.pi ^ 2‖ := by ring
        _ ≤ ((4 / (3 * Real.pi ^ 2)) * (d * (d + Real.pi))) *
            ‖g - Real.pi ^ 2‖ := mul_le_mul_of_nonneg_right hfactor hN
        _ = (4 / (3 * Real.pi ^ 2)) * ‖g - Real.pi ^ 2‖ *
            (d * (d + Real.pi)) := by ring
    calc
      ‖costaSaddleNormalizedRobinCoefficient w - 1‖ ≤
          (4 / (3 * Real.pi ^ 2)) * ‖g - Real.pi ^ 2‖ := hnorm
      _ ≤ (4 / (3 * Real.pi ^ 2)) * (C * ‖w‖ ^ (2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hG (by positivity)
      _ = (4 * C / (3 * Real.pi ^ 2)) * ‖w‖ ^ (2 : ℝ) := by ring
  apply Asymptotics.IsBigO.of_bound (4 * C / (3 * Real.pi ^ 2))
  filter_upwards [hlocal] with w hw
  simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hw

/-- On any fixed disk in the rescaled saddle coordinate, the normalized
Robin coefficient differs from one by `O(epsilon^2)`, uniformly in the disk
variable. The scaling is `w = epsilon * y / pi`, as in Step 1. -/
lemma costaSaddleNormalizedRobinCoefficient_rescaled_uniform_bound
    (R : ℝ) (hR : 0 < R) :
    ∃ K > 0, ∃ ε₀ > 0, ∀ ε : ℝ, ∀ y : ℂ,
      0 < ε → ε < ε₀ → ‖y‖ ≤ R →
      ‖costaSaddleNormalizedRobinCoefficient (((ε / Real.pi : ℝ) : ℂ) * y) - 1‖ ≤
        K * ε ^ 2 := by
  obtain ⟨C, hCpos, hCwith⟩ :=
    costaSaddleNormalizedRobinCoefficient_quadratic_remainder.exists_pos
  rw [Asymptotics.IsBigOWith_def] at hCwith
  obtain ⟨δ, hδ, hbound⟩ := (Metric.eventually_nhds_iff_ball.mp hCwith)
  let ε₀ : ℝ := δ * Real.pi / R
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    positivity
  refine ⟨C * (R / Real.pi) ^ 2, by positivity, ε₀, hε₀, ?_⟩
  intro ε y hε hεsmall hy
  let w : ℂ := ((ε / Real.pi : ℝ) : ℂ) * y
  have hw_norm : ‖w‖ = (ε / Real.pi) * ‖y‖ := by
    dsimp [w]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ ε / Real.pi)]
  have hscaled : ε * R / Real.pi < δ := by
    have hm := mul_lt_mul_of_pos_right hεsmall hR
    dsimp [ε₀] at hm
    rw [div_lt_iff₀ Real.pi_pos]
    calc
      ε * R < (δ * Real.pi / R) * R := hm
      _ = δ * Real.pi := by field_simp [ne_of_gt hR]
  have hw_small : ‖w‖ < δ := by
    rw [hw_norm]
    calc
      (ε / Real.pi) * ‖y‖ ≤ (ε / Real.pi) * R :=
        mul_le_mul_of_nonneg_left hy (by positivity)
      _ = ε * R / Real.pi := by ring
      _ < δ := hscaled
  have hpoint := hbound w (by simpa [Metric.mem_ball, dist_eq_norm] using hw_small)
  have hlocal :
      ‖costaSaddleNormalizedRobinCoefficient w - 1‖ ≤ C * ‖w‖ ^ (2 : ℝ) := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hpoint
  have hnorm : ‖w‖ ≤ ε * R / Real.pi := by
    rw [hw_norm]
    calc
      (ε / Real.pi) * ‖y‖ ≤ (ε / Real.pi) * R :=
        mul_le_mul_of_nonneg_left hy (by positivity)
      _ = ε * R / Real.pi := by ring
  have hsquare : ‖w‖ ^ 2 ≤ (ε * R / Real.pi) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hnorm
  calc
    ‖costaSaddleNormalizedRobinCoefficient w - 1‖ ≤ C * ‖w‖ ^ 2 := by
      simpa only [Real.rpow_two] using hlocal
    _ ≤ C * (ε * R / Real.pi) ^ 2 := mul_le_mul_of_nonneg_left hsquare hCpos.le
    _ = (C * (R / Real.pi) ^ 2) * ε ^ 2 := by ring

lemma costaSaddleMetricDensity_eq_conformalMetricFactor
    (z : ℂ) (hz : z ∈ costaRegularParameters) :
    costaSaddleMetricDensity z =
      costaConformalMetricFactor
        ⟨costaTorusProjection z, (mem_costaRegularTorusDomain z).mpr hz⟩ := by
  rw [costaSaddleMetricDensity, costaConformalMetricFactor_lift z hz]
  change (∑ j : Fin 3, (saddleRealDifferential z 1 j) ^ 2) =
    ∑ j : Fin 3, saddleRealDifferential z 1 j * saddleRealDifferential z 1 j
  simp [pow_two]

end SteklovLean.Costa
