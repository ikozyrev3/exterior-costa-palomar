module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import SteklovLean.Costa.CompactHolderBanach
public import SteklovLean.Costa.SaddleRescaledBoundaryGlobalC2
public import SteklovLean.Costa.SaddleSecondDerivativeEstimates

@[expose] public section

/-! A smooth periodic parametrization of the actual rescaled Costa boundary
in the article's conformal coordinate, transported from the horizontal graph
chart by its genuine analytic inverse. -/

noncomputable section
namespace SteklovLean.Costa

open Filter Metric Set
open scoped Topology ContDiff


/-- The third angular derivative of a radial curve separates into the
Leibniz sum of radial and unit-direction jets. This makes the scalar third
derivative of the radius explicit in the actual level identity. -/
lemma iteratedDeriv_three_smul_curve
    (radius : ℝ → ℝ) (direction : ℝ → ℂ) (t : ℝ)
    (hradius : ContDiffAt ℝ 3 radius t)
    (hdirection : ContDiffAt ℝ 3 direction t) :
    iteratedDeriv 3 (fun s : ℝ ↦ radius s • direction s) t =
      ∑ i ∈ Finset.range (3 + 1),
        Nat.choose 3 i • iteratedDeriv i radius t •
          iteratedDeriv (3 - i) direction t := by
  have hwithin := iteratedDerivWithin_smul
    (hx := Set.mem_univ t) (h := uniqueDiffOn_univ)
    (n := 3) (f := radius) (g := direction)
    hradius.contDiffWithinAt hdirection.contDiffWithinAt
  change iteratedDeriv 3 (radius • direction) t = _
  simpa only [iteratedDerivWithin_univ] using hwithin

/-- The expanded form of the third Leibniz sum for a radial curve. -/
lemma iteratedDeriv_three_smul_curve_explicit
    (radius : ℝ → ℝ) (direction : ℝ → ℂ) (t : ℝ)
    (hradius : ContDiffAt ℝ 3 radius t)
    (hdirection : ContDiffAt ℝ 3 direction t) :
    iteratedDeriv 3 (fun s : ℝ ↦ radius s • direction s) t =
      iteratedDeriv 3 radius t • direction t +
        3 • (iteratedDeriv 2 radius t • deriv direction t) +
        3 • (deriv radius t • iteratedDeriv 2 direction t) +
        radius t • iteratedDeriv 3 direction t := by
  rw [iteratedDeriv_three_smul_curve radius direction t hradius hdirection]
  simp [Finset.sum_range_succ, Nat.choose, iteratedDeriv_succ]
  abel

/-- The expanded second-order Leibniz formula for a radial curve. -/
lemma iteratedDeriv_two_smul_curve_explicit
    (radius : ℝ → ℝ) (direction : ℝ → ℂ) (t : ℝ)
    (hradius : ContDiffAt ℝ 2 radius t)
    (hdirection : ContDiffAt ℝ 2 direction t) :
    iteratedDeriv 2 (fun s : ℝ ↦ radius s • direction s) t =
      iteratedDeriv 2 radius t • direction t +
        2 • (deriv radius t • deriv direction t) +
        radius t • iteratedDeriv 2 direction t := by
  have hwithin := iteratedDerivWithin_smul
    (hx := Set.mem_univ t) (h := uniqueDiffOn_univ)
    (n := 2) (f := radius) (g := direction)
    hradius.contDiffWithinAt hdirection.contDiffWithinAt
  change iteratedDeriv 2 (radius • direction) t = _
  rw [iteratedDerivWithin_univ] at hwithin
  rw [hwithin]
  simp [Finset.sum_range_succ, Nat.choose, iteratedDeriv_succ']
  abel

lemma iteratedDeriv_three_square
    (radius : ℝ → ℝ) (t : ℝ)
    (hradius : ContDiffAt ℝ 3 radius t) :
    iteratedDeriv 3 (fun s : ℝ ↦ radius s ^ 2) t =
      2 * radius t * iteratedDeriv 3 radius t +
        6 * deriv radius t * iteratedDeriv 2 radius t := by
  have hmul := iteratedDeriv_mul (n := 3) (f := radius) (g := radius)
    hradius hradius
  have hpow : (fun s : ℝ ↦ radius s ^ 2) =
      fun s ↦ radius s * radius s := by
    funext s
    ring
  rw [hpow]
  change iteratedDeriv 3 (radius * radius) t = _
  rw [hmul]
  simp [Finset.sum_range_succ, Nat.choose, iteratedDeriv_succ]
  ring

/-- Along a unit-direction radial graph, the third-order graph-sphere equation
reduces to a scalar equation for the radius. The two Euclidean-circle terms
are exactly the third derivative of `radius ^ 2`; the remaining terms are the
actual third-order derivatives of the Costa graph defect. -/
lemma saddleRescaledSphereLevel_third_derivative_radial_equation
    (ε : ℝ) (radius : ℝ → ℝ) (direction : ℝ → ℂ) (t : ℝ)
    (hradius : ContDiffAt ℝ 3 radius t)
    (hdirection : ContDiffAt ℝ 3 direction t)
    (hunit : ∀ᶠ s in 𝓝 t, ‖direction s‖ = 1)
    (hlevel : ContDiffAt ℝ 3 (saddleRescaledSphereLevel ε)
      (radius t • direction t))
    (hconstant : (saddleRescaledSphereLevel ε ∘
      (fun s : ℝ ↦ radius s • direction s)) =ᶠ[𝓝 t] fun _ ↦ 1) :
    let curve : ℝ → ℂ := fun s ↦ radius s • direction s
    iteratedFDeriv ℝ 3 (saddleRescaledSphereDefect ε) (curve t)
        (fun _ ↦ deriv curve t) +
      iteratedFDeriv ℝ 2 (saddleRescaledSphereDefect ε) (curve t)
        ![iteratedDeriv 2 curve t, deriv curve t] +
      2 • iteratedFDeriv ℝ 2 (saddleRescaledSphereDefect ε) (curve t)
        ![deriv curve t, iteratedDeriv 2 curve t] +
      fderiv ℝ (saddleRescaledSphereDefect ε) (curve t)
        (iteratedDeriv 3 curve t) +
      2 * radius t * iteratedDeriv 3 radius t +
        6 * deriv radius t * iteratedDeriv 2 radius t = 0 := by
  let curve : ℝ → ℂ := fun s ↦ radius s • direction s
  have hcurve : ContDiffAt ℝ 3 curve t := by
    change ContDiffAt ℝ 3 (fun s : ℝ ↦ radius s • direction s) t
    exact hradius.smul hdirection
  have hnorm : (fun s : ℝ ↦ ‖curve s‖ ^ 2) =ᶠ[𝓝 t]
      fun s ↦ radius s ^ 2 := by
    filter_upwards [hunit] with s hs
    simp [curve, Real.norm_eq_abs, hs, sq_abs]
  have hdefectConstant : (saddleRescaledSphereDefect ε ∘ curve) =ᶠ[𝓝 t]
      fun s ↦ 1 - radius s ^ 2 := by
    filter_upwards [hconstant, hunit] with s hs hu
    have hnormAt : ‖curve s‖ ^ 2 = radius s ^ 2 := by
      simp [curve, Real.norm_eq_abs, hu, sq_abs]
    have hs' : ‖curve s‖ ^ 2 + saddleRescaledSphereDefect ε (curve s) = 1 := by
      have hpoint : saddleRescaledSphereLevel ε (curve s) = 1 := by
        simpa [curve] using hs
      simpa [saddleRescaledSphereLevel] using hpoint
    rw [hnormAt] at hs'
    dsimp [Function.comp]
    linarith
  have hnormC3 : ContDiffAt ℝ 3 (fun z : ℂ ↦ ‖z‖ ^ 2) (curve t) :=
    (show ContDiffAt ℝ ∞ (fun z : ℂ ↦ ‖z‖ ^ 2) (curve t) from
      (contDiff_norm_sq ℝ).contDiffAt).of_le (by norm_num)
  have hdefectC3 : ContDiffAt ℝ 3 (saddleRescaledSphereDefect ε) (curve t) := by
    have hsub := hlevel.sub hnormC3
    have hfun : (saddleRescaledSphereLevel ε -
        (fun z : ℂ ↦ ‖z‖ ^ 2)) = saddleRescaledSphereDefect ε := by
      funext z
      simp [saddleRescaledSphereLevel]
    rw [← hfun]
    change ContDiffAt ℝ 3
      (fun z : ℂ ↦ saddleRescaledSphereLevel ε z - ‖z‖ ^ 2)
      (radius t • direction t)
    exact hsub
  have hdefectChain := iteratedDeriv_vcomp_three hdefectC3 hcurve
  have hdefectThird := hdefectConstant.iteratedDeriv_eq 3
  have hdefectThird' : iteratedDeriv 3 (saddleRescaledSphereDefect ε ∘ curve) t =
      -(2 * radius t * iteratedDeriv 3 radius t +
        6 * deriv radius t * iteratedDeriv 2 radius t) := by
    calc
      _ = iteratedDeriv 3 (fun s : ℝ ↦ 1 - radius s ^ 2) t := hdefectThird
      _ = -iteratedDeriv 3 (fun s : ℝ ↦ radius s ^ 2) t := by
        rw [iteratedDeriv_const_sub (by norm_num : 0 < 3) (1 : ℝ)]
        rw [iteratedDeriv_neg]
      _ = _ := by rw [iteratedDeriv_three_square radius t hradius]
  rw [hdefectChain] at hdefectThird'
  linarith

/-- Isolate the coefficient of the radial third derivative in the exact
equation. This coefficient is the radial derivative of the level up to the
small defect term, so it is the term controlled by transversality. -/
lemma saddleRescaledSphereLevel_third_derivative_radial_equation_isolated
    (ε : ℝ) (radius : ℝ → ℝ) (direction : ℝ → ℂ) (t : ℝ)
    (hradius : ContDiffAt ℝ 3 radius t)
    (hdirection : ContDiffAt ℝ 3 direction t)
    (hunit : ∀ᶠ s in 𝓝 t, ‖direction s‖ = 1)
    (hlevel : ContDiffAt ℝ 3 (saddleRescaledSphereLevel ε)
      (radius t • direction t))
    (hconstant : (saddleRescaledSphereLevel ε ∘
      (fun s : ℝ ↦ radius s • direction s)) =ᶠ[𝓝 t] fun _ ↦ 1) :
    let curve : ℝ → ℂ := fun s ↦ radius s • direction s
    let correction : ℂ :=
      3 • (iteratedDeriv 2 radius t • deriv direction t) +
        3 • (deriv radius t • iteratedDeriv 2 direction t) +
        radius t • iteratedDeriv 3 direction t
    (2 * radius t +
        fderiv ℝ (saddleRescaledSphereDefect ε) (curve t) (direction t)) *
        iteratedDeriv 3 radius t +
      iteratedFDeriv ℝ 3 (saddleRescaledSphereDefect ε) (curve t)
        (fun _ ↦ deriv curve t) +
      iteratedFDeriv ℝ 2 (saddleRescaledSphereDefect ε) (curve t)
        ![iteratedDeriv 2 curve t, deriv curve t] +
      2 • iteratedFDeriv ℝ 2 (saddleRescaledSphereDefect ε) (curve t)
        ![deriv curve t, iteratedDeriv 2 curve t] +
      fderiv ℝ (saddleRescaledSphereDefect ε) (curve t) correction +
      6 * deriv radius t * iteratedDeriv 2 radius t = 0 := by
  let curve : ℝ → ℂ := fun s ↦ radius s • direction s
  let correction : ℂ :=
    3 • (iteratedDeriv 2 radius t • deriv direction t) +
      3 • (deriv radius t • iteratedDeriv 2 direction t) +
      radius t • iteratedDeriv 3 direction t
  have hradial := saddleRescaledSphereLevel_third_derivative_radial_equation
    ε radius direction t hradius hdirection hunit hlevel hconstant
  have hbeta3 : iteratedDeriv 3 curve t =
      iteratedDeriv 3 radius t • direction t + correction := by
    rw [iteratedDeriv_three_smul_curve_explicit radius direction t hradius hdirection]
    dsimp [correction]
    abel
  have hlinear :
      fderiv ℝ (saddleRescaledSphereDefect ε) (curve t)
          (iteratedDeriv 3 curve t) =
        iteratedDeriv 3 radius t *
            fderiv ℝ (saddleRescaledSphereDefect ε) (curve t) (direction t) +
          fderiv ℝ (saddleRescaledSphereDefect ε) (curve t) correction := by
    rw [hbeta3]
    simp only [map_add, map_smul, smul_eq_mul]
  have hcurve_mul :
      (fun s : ℝ ↦ radius s • direction s) =
        fun s : ℝ ↦ (radius s : ℂ) * direction s := by
    funext s
    exact Complex.real_smul
  have hlinear' :
      fderiv ℝ (saddleRescaledSphereDefect ε)
          ((radius t : ℂ) * direction t)
          (iteratedDeriv 3 (fun s : ℝ ↦ (radius s : ℂ) * direction s) t) =
        iteratedDeriv 3 radius t *
            fderiv ℝ (saddleRescaledSphereDefect ε)
              ((radius t : ℂ) * direction t) (direction t) +
          fderiv ℝ (saddleRescaledSphereDefect ε)
            ((radius t : ℂ) * direction t) correction := by
    simpa only [curve, hcurve_mul] using hlinear
  dsimp [curve, correction] at hradial ⊢
  rw [hlinear'] at hradial
  linear_combination hradial

/-- The article's rescaled conformal coordinate of the actual graph-sphere
boundary point selected by the horizontal radial graph. -/
def saddleRescaledBoundaryArticleCoordinate
    (ε : ℝ) (radius : ℝ → ℝ) (y : ℂ) (t : ℝ) : ℂ :=
  (Real.pi / ε) •
    (saddleHorizontalChart.symm
      (ε • (radius t • saddleUnitCircleDirection y t)) - omega)

/-- The global smooth radial graph in horizontal coordinates induces a smooth
periodic parametrization in the article's conformal coordinate. Every point
is an actual Costa primitive point on the physical sphere; the parameter is
related to the horizontal graph point by the exact chart inverse. -/
theorem saddleRescaledSphereLevel_exists_global_smooth_article_boundary_parameter :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ y : ℂ, ‖y‖ = 1 →
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          (∀ t : ℝ, radius (t + 2 * Real.pi) = radius t) ∧
          (∀ t : ℝ,
            radius t ∈ Ioo (1 / 2) (3 / 2) ∧
              ε • (radius t • saddleUnitCircleDirection y t) ∈
                saddleHorizontalChart.target ∧
              ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
                  saddleGraphHeight
                    (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2) ∧
          ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
          (∀ t : ℝ,
            saddleRescaledBoundaryArticleCoordinate ε radius y
                (t + 2 * Real.pi) =
              saddleRescaledBoundaryArticleCoordinate ε radius y t) ∧
          ∀ t : ℝ,
            omega + ((ε / Real.pi : ℝ) : ℂ) *
                saddleRescaledBoundaryArticleCoordinate ε radius y t =
              saddleHorizontalChart.symm
                (ε • (radius t • saddleUnitCircleDirection y t)) ∧
            ‖WithLp.toLp 2 (saddleParametrization
                (omega + ((ε / Real.pi : ℝ) : ℂ) *
                  saddleRescaledBoundaryArticleCoordinate ε radius y t))‖ ^ 2 = ε ^ 2 := by
  obtain ⟨εroot, hεroot, hroot⟩ :=
    saddleRescaledSphereLevel_exists_global_smooth_radial_parameter
  have hInvNear : ∀ᶠ q : ℂ in 𝓝 (0 : ℂ),
      AnalyticAt ℝ (saddleHorizontalChart.symm : ℂ → ℂ) q :=
    analyticAt_saddleHorizontalInverse_real.eventually_analyticAt
  obtain ⟨δ, hδ, hInv⟩ := Metric.eventually_nhds_iff_ball.mp hInvNear
  let ε₀ : ℝ := min εroot (δ / 2)
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hεroot (by positivity)
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  have hεroot' : ε < εroot := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεδ : ε < δ / 2 := lt_of_lt_of_le hεsmall (min_le_right _ _)
  obtain ⟨radius, hradius, hperiod, hradiusSpec⟩ := hroot ε hε hεroot' y hy
  let γ : ℝ → ℂ := saddleUnitCircleDirection y
  let q : ℝ → ℂ := fun t ↦ ε • (radius t • γ t)
  let article : ℝ → ℂ := saddleRescaledBoundaryArticleCoordinate ε radius y
  have hγnorm (t : ℝ) : ‖γ t‖ = 1 := by
    simpa [γ] using saddleUnitCircleDirection_norm hy t
  have hγAt (t : ℝ) : ContDiffAt ℝ ∞ γ t := by
    have hcos : ContDiffAt ℝ ∞ Real.cos t := Real.contDiff_cos.contDiffAt
    have hsin : ContDiffAt ℝ ∞ Real.sin t := Real.contDiff_sin.contDiffAt
    change ContDiffAt ℝ ∞
      (fun s : ℝ ↦ Real.cos s • y + Real.sin s • ((Complex.I : ℂ) • y)) t
    exact (hcos.smul contDiffAt_const).add (hsin.smul contDiffAt_const)
  have hqAt (t : ℝ) : ContDiffAt ℝ ∞ q t := by
    change ContDiffAt ℝ ∞ (fun s : ℝ ↦ ε • (radius s • γ s)) t
    exact ((contDiff_iff_contDiffAt.mp hradius t).smul (hγAt t)).const_smul ε
  have hqnorm (t : ℝ) : ‖q t‖ = ε * radius t := by
    have hrpos : 0 < radius t := lt_trans (by norm_num : (0 : ℝ) < 1 / 2)
      (hradiusSpec t).1.1
    rw [show q t = ε • (radius t • γ t) by rfl,
      norm_smul, Real.norm_eq_abs, abs_of_pos hε,
      norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, hγnorm]
    ring
  have hqsmall (t : ℝ) : ‖q t‖ < δ := by
    rw [hqnorm]
    have hrupper : radius t < 3 / 2 := (hradiusSpec t).1.2
    calc
      ε * radius t ≤ ε * (3 / 2) := mul_le_mul_of_nonneg_left hrupper.le hε.le
      _ < δ := by nlinarith [hεδ, hδ]
  have hInvAt (t : ℝ) :
      AnalyticAt ℝ (saddleHorizontalChart.symm : ℂ → ℂ) (q t) :=
    hInv (q t) (by simpa [Metric.mem_ball, dist_zero_right] using hqsmall t)
  have harticleAt (t : ℝ) : ContDiffAt ℝ ∞ article t := by
    change ContDiffAt ℝ ∞
      (fun s : ℝ ↦ (Real.pi / ε) •
        (saddleHorizontalChart.symm (q s) - omega)) t
    exact ((hInvAt t).contDiffAt.comp t (hqAt t)).sub contDiffAt_const |>.const_smul _
  have harticle : ContDiff ℝ ∞ article :=
    contDiff_iff_contDiffAt.mpr harticleAt
  have hgammaPeriod (t : ℝ) : γ (t + 2 * Real.pi) = γ t := by
    dsimp [γ, saddleUnitCircleDirection]
    rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hqPeriod (t : ℝ) : q (t + 2 * Real.pi) = q t := by
    simp [q, hperiod t, hgammaPeriod t]
  have harticlePeriod (t : ℝ) : article (t + 2 * Real.pi) = article t := by
    change (Real.pi / ε) •
        (saddleHorizontalChart.symm (q (t + 2 * Real.pi)) - omega) =
      (Real.pi / ε) • (saddleHorizontalChart.symm (q t) - omega)
    rw [hqPeriod]
  refine ⟨radius, hradius, hperiod, ?_, harticle, harticlePeriod, ?_⟩
  · intro t
    simpa [q, γ] using hradiusSpec t
  · intro t
    let qt := q t
    have hqt := (hradiusSpec t).2.1
    have hzsource : saddleHorizontalChart.symm qt ∈ saddleHorizontalChart.source :=
      saddleHorizontalChart.map_target hqt
    have hzcoord : saddleHorizontalCoordinate (saddleHorizontalChart.symm qt) = qt := by
      have h := saddleHorizontalChart.right_inv hqt
      simpa only [saddleHorizontalChart_coe] using h
    have hscale : (ε / Real.pi) * (Real.pi / ε) = 1 := by
      field_simp [Real.pi_ne_zero, ne_of_gt hε]
    have hparam : omega + ((ε / Real.pi : ℝ) : ℂ) * article t =
        saddleHorizontalChart.symm qt := by
      change omega + (ε / Real.pi : ℝ) •
          ((Real.pi / ε : ℝ) • (saddleHorizontalChart.symm qt - omega)) = _
      rw [smul_smul, hscale, one_smul]
      abel
    have hnorm := saddleParametrization_euclidean_norm_sq_eq_graph hzsource
    rw [hzcoord] at hnorm
    refine ⟨hparam, ?_⟩
    rw [hparam]
    calc
      ‖WithLp.toLp 2 (saddleParametrization (saddleHorizontalChart.symm qt))‖ ^ 2 =
          ‖qt‖ ^ 2 + saddleGraphHeight qt ^ 2 := hnorm
      _ = ε ^ 2 := (hradiusSpec t).2.2


/-- The differential of the actual Costa horizontal coordinate composed with
the differential of its actual local inverse is the identity wherever both
maps are analytic and the point lies in the chart target. -/
lemma saddleHorizontalCoordinate_inverse_fderiv_comp
    {q : ℂ} (hq : q ∈ saddleHorizontalChart.target)
    (hcoordinate : AnalyticAt ℝ saddleHorizontalCoordinate
      (saddleHorizontalChart.symm q))
    (hinverse : AnalyticAt ℝ (saddleHorizontalChart.symm : ℂ → ℂ) q) :
    (fderiv ℝ saddleHorizontalCoordinate (saddleHorizontalChart.symm q)).comp
        (fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ) q) =
      ContinuousLinearMap.id ℝ ℂ := by
  have hright : (saddleHorizontalCoordinate ∘
      (saddleHorizontalChart.symm : ℂ → ℂ)) =ᶠ[𝓝 q] fun z : ℂ ↦ z := by
    filter_upwards [saddleHorizontalChart.open_target.mem_nhds hq] with z hz
    have h := saddleHorizontalChart.right_inv hz
    simpa only [Function.comp_apply, saddleHorizontalChart_coe] using h
  have hderiv := hright.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp q hcoordinate.differentiableAt hinverse.differentiableAt] at hderiv
  change (fderiv ℝ saddleHorizontalCoordinate (saddleHorizontalChart.symm q)).comp
      (fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ) q) = fderiv ℝ id q at hderiv
  rw [fderiv_id] at hderiv
  exact hderiv

/-- Near the saddle, the actual inverse-chart differential is a right inverse
of the actual horizontal-coordinate differential. Analyticity is inherited
from the two Costa maps themselves. -/
lemma saddleHorizontalCoordinate_inverse_fderiv_comp_eventually :
    ∀ᶠ q : ℂ in 𝓝 (0 : ℂ),
      (fderiv ℝ saddleHorizontalCoordinate (saddleHorizontalChart.symm q)).comp
          (fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ) q) =
        ContinuousLinearMap.id ℝ ℂ := by
  have hinverse : ∀ᶠ q : ℂ in 𝓝 (0 : ℂ),
      AnalyticAt ℝ (saddleHorizontalChart.symm : ℂ → ℂ) q :=
    analyticAt_saddleHorizontalInverse_real.eventually_analyticAt
  have hcoordinateAtSaddle : ∀ᶠ z : ℂ in 𝓝 omega,
      AnalyticAt ℝ saddleHorizontalCoordinate z :=
    analyticAt_saddleHorizontalCoordinate_real.eventually_analyticAt
  have hinverseContinuous :
      Tendsto (saddleHorizontalChart.symm : ℂ → ℂ) (𝓝 (0 : ℂ)) (𝓝 omega) := by
    simpa only [saddleHorizontalChart_symm_zero] using
      analyticAt_saddleHorizontalInverse_real.continuousAt.tendsto
  have hcoordinate : ∀ᶠ q : ℂ in 𝓝 (0 : ℂ),
      AnalyticAt ℝ saddleHorizontalCoordinate (saddleHorizontalChart.symm q) :=
    hinverseContinuous.eventually hcoordinateAtSaddle
  have htarget : ∀ᶠ q : ℂ in 𝓝 (0 : ℂ), q ∈ saddleHorizontalChart.target :=
    saddleHorizontalChart.open_target.mem_nhds zero_mem_saddleHorizontalChart_target
  filter_upwards [hinverse, hcoordinate, htarget] with q hInv hCoord hq
  exact saddleHorizontalCoordinate_inverse_fderiv_comp hq hCoord hInv


/-- The real component of the horizontal-coordinate Hessian also vanishes. -/
lemma saddleHorizontalCoordinate_re_hessian_zero (v w : ℂ) :
    fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ (saddleHorizontalCoordinate y).re) z v)
      omega w = 0 := by
  have h := saddleParametrization_coord_hessian_omega 0 v w
  have hReH : (fun z : ℂ ↦ (saddleHorizontalCoordinate z).re) =
      (fun z ↦ saddleParametrization z 0) := by
    funext z
    simp [saddleHorizontalCoordinate, horizontalProjection]
  rw [← hReH] at h
  simpa using h

/-- The imaginary component of the horizontal-coordinate Hessian also
vanishes. -/
lemma saddleHorizontalCoordinate_im_hessian_zero (v w : ℂ) :
    fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ (saddleHorizontalCoordinate y).im) z v)
      omega w = 0 := by
  have h := saddleParametrization_coord_hessian_omega 1 v w
  have hImH : (fun z : ℂ ↦ (saddleHorizontalCoordinate z).im) =
      (fun z ↦ saddleParametrization z 1) := by
    funext z
    simp [saddleHorizontalCoordinate, horizontalProjection]
  rw [← hImH] at h
  simpa using h

/-- The real component of the actual inverse-chart Hessian vanishes at the
saddle, by differentiating the genuine chart inverse identity twice. -/
lemma saddleHorizontalInverse_re_hessian_zero (v w : ℂ) :
    (fderiv ℝ (fun z ↦ fderiv ℝ
      (saddleHorizontalChart.symm : ℂ → ℂ) z v) 0 w).re = 0 := by
  let H : ℂ → ℂ := saddleHorizontalCoordinate
  let G : ℂ → ℂ := saddleHorizontalChart.symm
  have hH2 : ContDiffAt ℝ 2 H omega :=
    analyticAt_saddleHorizontalCoordinate_real.contDiffAt (n := 2)
  have hG2 : ContDiffAt ℝ 2 G 0 :=
    analyticAt_saddleHorizontalInverse_real.contDiffAt (n := 2)
  have hG0 : G 0 = omega := by simpa [G] using saddleHorizontalChart_symm_zero
  have hright : (fun q : ℂ ↦ H (G q)) =ᶠ[𝓝 0] fun q ↦ q := by
    filter_upwards [saddleHorizontalChart.open_target.mem_nhds
      zero_mem_saddleHorizontalChart_target] with q hq
    change saddleHorizontalCoordinate (saddleHorizontalChart.symm q) = q
    rw [← saddleHorizontalChart_coe]
    exact saddleHorizontalChart.right_inv hq
  have hRealEq : (fun q : ℂ ↦ (H (G q)).re) =ᶠ[𝓝 0] fun q ↦ q.re :=
    hright.mono fun q hq ↦ congrArg Complex.re hq
  have hRealFirst := hRealEq.fderiv (𝕜 := ℝ)
  have hRealSlice :
      (fun q : ℂ ↦ fderiv ℝ (fun x : ℂ ↦ (H (G x)).re) q v) =ᶠ[𝓝 0]
        (fun q ↦ fderiv ℝ (fun x : ℂ ↦ x.re) q v) := by
    filter_upwards [hRealFirst] with q hq
    exact congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) hq
  have hRealSecondEq := hRealSlice.fderiv_eq (𝕜 := ℝ)
  have hRealSecond :
      fderiv ℝ (fun q ↦ fderiv ℝ (fun x : ℂ ↦ (H (G x)).re) q v) 0 w = 0 := by
    have h := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L w) hRealSecondEq
    have hReId (q : ℂ) : fderiv ℝ (fun x : ℂ ↦ x.re) q = Complex.reCLM :=
      Complex.reCLM.hasFDerivAt.fderiv
    simp_rw [hReId] at h
    simpa using h
  have hRealSmooth : ContDiffAt ℝ 2 (fun z : ℂ ↦ (H z).re) (G 0) := by
    rw [hG0]
    exact Complex.reCLM.contDiff.contDiffAt.comp omega hH2
  have hRealChain := fderiv_hessian_slice_comp
    (f := fun z : ℂ ↦ (H z).re) (g := G) (x := 0) hRealSmooth hG2 v w
  change fderiv ℝ (fun q ↦ fderiv ℝ (fun x : ℂ ↦ (H (G x)).re) q v) 0 w = _
    at hRealChain
  rw [hRealSecond, hG0] at hRealChain
  have hRealHess :
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z : ℂ ↦ (H z).re) y
        (fderiv ℝ G 0 v)) omega (fderiv ℝ G 0 w) = 0 := by
    simpa [H] using saddleHorizontalCoordinate_re_hessian_zero
      (fderiv ℝ G 0 v) (fderiv ℝ G 0 w)
  rw [hRealHess] at hRealChain
  have hRealDeriv : fderiv ℝ (fun z : ℂ ↦ (H z).re) omega =
      Real.pi • Complex.reCLM := by
    have h := (Complex.reCLM.hasFDerivAt.comp omega
      hasFDerivAt_saddleHorizontalCoordinate).fderiv
    change fderiv ℝ (Complex.reCLM ∘ saddleHorizontalCoordinate) omega = _ at h
    have hlin : Complex.reCLM.comp (saddleHorizontalLinearEquiv : ℂ →L[ℝ] ℂ) =
        Real.pi • Complex.reCLM := by
      ext z
      simp [saddleHorizontalLinearEquiv]
    simpa [H, Function.comp_def] using h.trans hlin
  rw [hRealDeriv] at hRealChain
  have hmul : Real.pi * (fderiv ℝ (fun z ↦ fderiv ℝ G z v) 0 w).re = 0 := by
    have h := hRealChain
    simp only [zero_add, smul_apply, Complex.reCLM_apply, smul_eq_mul] at h
    linarith
  exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt Real.pi_pos)

/-- The imaginary component of the actual inverse-chart Hessian vanishes at
the saddle by the same twice-differentiated chart identity. -/
lemma saddleHorizontalInverse_im_hessian_zero (v w : ℂ) :
    (fderiv ℝ (fun z ↦ fderiv ℝ
      (saddleHorizontalChart.symm : ℂ → ℂ) z v) 0 w).im = 0 := by
  let H : ℂ → ℂ := saddleHorizontalCoordinate
  let G : ℂ → ℂ := saddleHorizontalChart.symm
  have hH2 : ContDiffAt ℝ 2 H omega :=
    analyticAt_saddleHorizontalCoordinate_real.contDiffAt (n := 2)
  have hG2 : ContDiffAt ℝ 2 G 0 :=
    analyticAt_saddleHorizontalInverse_real.contDiffAt (n := 2)
  have hG0 : G 0 = omega := by simpa [G] using saddleHorizontalChart_symm_zero
  have hright : (fun q : ℂ ↦ H (G q)) =ᶠ[𝓝 0] fun q ↦ q := by
    filter_upwards [saddleHorizontalChart.open_target.mem_nhds
      zero_mem_saddleHorizontalChart_target] with q hq
    change saddleHorizontalCoordinate (saddleHorizontalChart.symm q) = q
    rw [← saddleHorizontalChart_coe]
    exact saddleHorizontalChart.right_inv hq
  have hImEq : (fun q : ℂ ↦ (H (G q)).im) =ᶠ[𝓝 0] fun q ↦ q.im :=
    hright.mono fun q hq ↦ congrArg Complex.im hq
  have hImFirst := hImEq.fderiv (𝕜 := ℝ)
  have hImSlice :
      (fun q : ℂ ↦ fderiv ℝ (fun x : ℂ ↦ (H (G x)).im) q v) =ᶠ[𝓝 0]
        (fun q ↦ fderiv ℝ (fun x : ℂ ↦ x.im) q v) := by
    filter_upwards [hImFirst] with q hq
    exact congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) hq
  have hImSecondEq := hImSlice.fderiv_eq (𝕜 := ℝ)
  have hImSecond :
      fderiv ℝ (fun q ↦ fderiv ℝ (fun x : ℂ ↦ (H (G x)).im) q v) 0 w = 0 := by
    have h := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L w) hImSecondEq
    have hImId (q : ℂ) : fderiv ℝ (fun x : ℂ ↦ x.im) q = Complex.imCLM :=
      Complex.imCLM.hasFDerivAt.fderiv
    simp_rw [hImId] at h
    simpa using h
  have hImSmooth : ContDiffAt ℝ 2 (fun z : ℂ ↦ (H z).im) (G 0) := by
    rw [hG0]
    exact Complex.imCLM.contDiff.contDiffAt.comp omega hH2
  have hImChain := fderiv_hessian_slice_comp
    (f := fun z : ℂ ↦ (H z).im) (g := G) (x := 0) hImSmooth hG2 v w
  change fderiv ℝ (fun q ↦ fderiv ℝ (fun x : ℂ ↦ (H (G x)).im) q v) 0 w = _
    at hImChain
  rw [hImSecond, hG0] at hImChain
  have hImHess :
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z : ℂ ↦ (H z).im) y
        (fderiv ℝ G 0 v)) omega (fderiv ℝ G 0 w) = 0 := by
    simpa [H] using saddleHorizontalCoordinate_im_hessian_zero
      (fderiv ℝ G 0 v) (fderiv ℝ G 0 w)
  rw [hImHess] at hImChain
  have hImDeriv : fderiv ℝ (fun z : ℂ ↦ (H z).im) omega =
      Real.pi • Complex.imCLM := by
    have h := (Complex.imCLM.hasFDerivAt.comp omega
      hasFDerivAt_saddleHorizontalCoordinate).fderiv
    change fderiv ℝ (Complex.imCLM ∘ saddleHorizontalCoordinate) omega = _ at h
    have hlin : Complex.imCLM.comp (saddleHorizontalLinearEquiv : ℂ →L[ℝ] ℂ) =
        Real.pi • Complex.imCLM := by
      ext z
      simp [saddleHorizontalLinearEquiv]
    simpa [H, Function.comp_def] using h.trans hlin
  rw [hImDeriv] at hImChain
  have hmul : Real.pi * (fderiv ℝ (fun z ↦ fderiv ℝ G z v) 0 w).im = 0 := by
    have h := hImChain
    simp only [zero_add, smul_apply, Complex.imCLM_apply, smul_eq_mul] at h
    linarith
  exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt Real.pi_pos)

/-- The actual inverse horizontal chart has zero second real differential at
the saddle. -/
lemma saddleHorizontalInverse_hessian_zero :
    fderiv ℝ (fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ)) 0 = 0 := by
  have hG2 : ContDiffAt ℝ 2 (saddleHorizontalChart.symm : ℂ → ℂ) 0 :=
    analyticAt_saddleHorizontalInverse_real.contDiffAt (n := 2)
  have hG1 : ContDiffAt ℝ 1
      (fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ)) 0 :=
    hG2.fderiv_right (by norm_num)
  have hGdiff : DifferentiableAt ℝ
      (fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ)) 0 :=
    hG1.differentiableAt (by norm_num)
  ext v w
  have hEval := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L v)
    (fderiv_clm_apply hGdiff (differentiableAt_const w))
  have hEval' :
      fderiv ℝ (fun z ↦ fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ) z w) 0 v =
        (fderiv ℝ (fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ)) 0 v) w := by
    simpa [fderiv_const, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply] using hEval
  apply Complex.ext
  · have h := congrArg Complex.re hEval'
    rw [saddleHorizontalInverse_re_hessian_zero w v] at h
    exact h.symm
  · have h := congrArg Complex.im hEval'
    rw [saddleHorizontalInverse_im_hessian_zero w v] at h
    exact h.symm

/-- The Hessian of the actual inverse horizontal chart is `O(|q|)` near the
saddle. Its vanishing value follows from twice differentiating the chart
inverse identity, and analyticity controls its variation. -/
lemma saddleHorizontalInverse_hessian_linear_remainder :
    ∃ C > 0, ∃ δ > 0, ∀ q : ℂ, ‖q‖ < δ →
      ‖fderiv ℝ (fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ)) q‖ ≤ C * ‖q‖ := by
  have hG3 : ContDiffAt ℝ 3 (saddleHorizontalChart.symm : ℂ → ℂ) 0 :=
    analyticAt_saddleHorizontalInverse_real.contDiffAt (n := 3)
  have hG2 : ContDiffAt ℝ 2
      (fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ)) 0 :=
    hG3.fderiv_right (by norm_num)
  have hG1 : ContDiffAt ℝ 1
      (fderiv ℝ (fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ))) 0 :=
    hG2.fderiv_right (by norm_num)
  have hGdiff : DifferentiableAt ℝ
      (fderiv ℝ (fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ))) 0 :=
    hG1.differentiableAt (by norm_num)
  have hO := DifferentiableAt.isBigO_sub (𝕜 := ℝ)
    (f := fun q : ℂ ↦ fderiv ℝ (fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ)) q)
    (x₀ := (0 : ℂ)) hGdiff
  have hzero := saddleHorizontalInverse_hessian_zero
  have hO' :
      (fun q : ℂ ↦ fderiv ℝ (fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ)) q) =O[𝓝 0]
        (fun q ↦ q) := by
    simpa [hzero] using hO
  obtain ⟨C, hC, hCwith⟩ := hO'.exists_pos
  rw [Asymptotics.IsBigOWith_def] at hCwith
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff_ball.mp hCwith
  refine ⟨C, hC, δ, hδ, ?_⟩
  intro q hq
  have hqball : q ∈ Metric.ball (0 : ℂ) δ := by
    simpa [Metric.mem_ball, dist_zero_right] using hq
  have h := hbound q hqball
  simpa only [Real.norm_of_nonneg (norm_nonneg _)] using h

/-- The derivative of the actual Costa horizontal coordinate differs in
operator norm from its saddle value `pi * id` by a quadratic error. The two
real basis estimates are combined into an estimate for every vector. -/
lemma saddleHorizontalCoordinate_fderiv_operator_quadratic_remainder :
    ∃ C > 0, ∃ δ > 0, ∀ w : ℂ, ‖w‖ < δ →
      ‖fderiv ℝ saddleHorizontalCoordinate (omega + w) -
          Real.pi • (ContinuousLinearMap.id ℝ ℂ)‖ ≤ C * ‖w‖ ^ 2 := by
  obtain ⟨K₁, hK₁, hK₁with⟩ :=
    saddleHorizontalCoordinate_fderiv_one_quadratic_remainder.exists_pos
  obtain ⟨Kᵢ, hKᵢ, hKᵢwith⟩ :=
    saddleHorizontalCoordinate_fderiv_I_quadratic_remainder.exists_pos
  rw [Asymptotics.IsBigOWith_def] at hK₁with hKᵢwith
  obtain ⟨δ₁, hδ₁, hbound₁⟩ := Metric.eventually_nhds_iff_ball.mp hK₁with
  obtain ⟨δᵢ, hδᵢ, hboundᵢ⟩ := Metric.eventually_nhds_iff_ball.mp hKᵢwith
  let C : ℝ := K₁ + Kᵢ
  let δ : ℝ := min δ₁ δᵢ
  have hC : 0 < C := by dsimp [C]; positivity
  have hδ : 0 < δ := by dsimp [δ]; exact lt_min hδ₁ hδᵢ
  refine ⟨C, hC, δ, hδ, ?_⟩
  intro w hw
  have hw₁ : w ∈ Metric.ball (0 : ℂ) δ₁ := by
    apply Metric.mem_ball.mpr
    simpa [dist_zero_right] using lt_of_lt_of_le hw (min_le_left _ _)
  have hwᵢ : w ∈ Metric.ball (0 : ℂ) δᵢ := by
    apply Metric.mem_ball.mpr
    simpa [dist_zero_right] using lt_of_lt_of_le hw (min_le_right _ _)
  have h₁ := hbound₁ w hw₁
  have hᵢ := hboundᵢ w hwᵢ
  have h₁' : ‖fderiv ℝ saddleHorizontalCoordinate (omega + w) 1 - Real.pi‖ ≤
      K₁ * ‖w‖ ^ 2 := by simpa using h₁
  have hᵢ' : ‖fderiv ℝ saddleHorizontalCoordinate (omega + w) Complex.I -
      Complex.I * Real.pi‖ ≤ Kᵢ * ‖w‖ ^ 2 := by simpa using hᵢ
  let L : ℂ →L[ℝ] ℂ :=
    fderiv ℝ saddleHorizontalCoordinate (omega + w) -
      Real.pi • (ContinuousLinearMap.id ℝ ℂ)
  have hL₁ : ‖L 1‖ ≤ K₁ * ‖w‖ ^ 2 := by
    dsimp [L]
    simpa [Complex.real_smul] using h₁'
  have hLᵢ : ‖L Complex.I‖ ≤ Kᵢ * ‖w‖ ^ 2 := by
    dsimp [L]
    simpa [Complex.real_smul, mul_comm] using hᵢ'
  have hLapply (v : ℂ) : ‖L v‖ ≤ C * ‖w‖ ^ 2 * ‖v‖ := by
    have hvdecomp : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I := by
      apply Complex.ext <;> simp
    have hLdecomp : L v = (v.re : ℝ) • L 1 + (v.im : ℝ) • L Complex.I := by
      calc
        L v = L ((v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I) := congrArg L hvdecomp
        _ = (v.re : ℝ) • L 1 + (v.im : ℝ) • L Complex.I := by
          simp only [map_add, map_smul]
    rw [hLdecomp]
    calc
      ‖(v.re : ℝ) • L 1 + (v.im : ℝ) • L Complex.I‖ ≤
          ‖(v.re : ℝ) • L 1‖ + ‖(v.im : ℝ) • L Complex.I‖ := norm_add_le _ _
      _ = |v.re| * ‖L 1‖ + |v.im| * ‖L Complex.I‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ |v.re| * (K₁ * ‖w‖ ^ 2) + |v.im| * (Kᵢ * ‖w‖ ^ 2) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hL₁ (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hLᵢ (abs_nonneg _))
      _ ≤ ‖v‖ * (K₁ * ‖w‖ ^ 2) + ‖v‖ * (Kᵢ * ‖w‖ ^ 2) := by
        gcongr
        · exact Complex.abs_re_le_norm v
        · exact Complex.abs_im_le_norm v
      _ = C * ‖w‖ ^ 2 * ‖v‖ := by dsimp [C]; ring
  have hLnorm : ‖L‖ ≤ C * ‖w‖ ^ 2 :=
    L.opNorm_le_bound (by positivity) hLapply
  simpa [L] using hLnorm

/-- If the actual horizontal differential is within `E ≤ pi/2` of its
saddle value and its actual inverse differential composes to the identity,
then the inverse differential is within `2E/pi^2` of `pi⁻¹ * id`. -/
lemma saddleHorizontalInverse_fderiv_error_of_operator_bound
    {A D : ℂ →L[ℝ] ℂ} {E : ℝ}
    (hcomp : A.comp D = ContinuousLinearMap.id ℝ ℂ)
    (hE : 0 ≤ E)
    (hA : ‖A - Real.pi • (ContinuousLinearMap.id ℝ ℂ)‖ ≤ E)
    (hEsmall : E ≤ Real.pi / 2) :
    ‖D - Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ)‖ ≤
      2 * E / Real.pi ^ 2 := by
  let R : ℂ →L[ℝ] ℂ := A - Real.pi • (ContinuousLinearMap.id ℝ ℂ)
  have hAeq (x : ℂ) : A x = Real.pi • x + R x := by
    change A x = Real.pi • x + (A x - Real.pi • x)
    abel
  have hRbound (x : ℂ) : ‖R x‖ ≤ E * ‖x‖ := by
    calc
      ‖R x‖ ≤ ‖R‖ * ‖x‖ := R.le_opNorm x
      _ ≤ E * ‖x‖ := mul_le_mul_of_nonneg_right hA (norm_nonneg x)
  have hAlower (x : ℂ) : (Real.pi - E) * ‖x‖ ≤ ‖A x‖ := by
    have hx : A x - R x = Real.pi • x := by rw [hAeq]; abel
    have hmodel : Real.pi * ‖x‖ = ‖A x - R x‖ := by
      rw [hx, norm_smul, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have htriangle := norm_sub_le (A x) (R x)
    rw [← hmodel] at htriangle
    nlinarith [hRbound x]
  have hDpoint (v : ℂ) : ‖D v‖ ≤ (2 / Real.pi) * ‖v‖ := by
    have hcompv : A (D v) = v := by
      have h := congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T v) hcomp
      simpa using h
    have hlow := hAlower (D v)
    rw [hcompv] at hlow
    have hcoef : Real.pi / 2 ≤ Real.pi - E := by linarith [hEsmall]
    have hhalf : (Real.pi / 2) * ‖D v‖ ≤ ‖v‖ :=
      le_trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)) hlow
    have hpi : Real.pi * ‖D v‖ ≤ 2 * ‖v‖ := by nlinarith [hhalf]
    calc
      ‖D v‖ = (Real.pi * ‖D v‖) / Real.pi := by
        field_simp [Real.pi_ne_zero]
      _ ≤ (2 * ‖v‖) / Real.pi :=
        div_le_div_of_nonneg_right hpi (le_of_lt Real.pi_pos)
      _ = (2 / Real.pi) * ‖v‖ := by ring
  have hDnorm : ‖D‖ ≤ 2 / Real.pi := by
    apply D.opNorm_le_bound (by positivity)
    intro v
    simpa [mul_comm] using hDpoint v
  let T : ℂ →L[ℝ] ℂ := D - Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ)
  have hTpoint (v : ℂ) : ‖T v‖ ≤ (2 * E / Real.pi ^ 2) * ‖v‖ := by
    have hcompv : A (D v) = v := by
      have h := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L v) hcomp
      simpa using h
    have hAat : A (D v) = Real.pi • (D v) + R (D v) := hAeq (D v)
    have hscalar := congrArg (fun x : ℂ ↦ Real.pi⁻¹ • x) hcompv.symm
    have hidentity : D v - Real.pi⁻¹ • v = -Real.pi⁻¹ • R (D v) := by
      rw [hscalar, hAat]
      simp only [smul_add, smul_smul, inv_mul_cancel₀ (ne_of_gt Real.pi_pos),
        one_smul]
      module
    have hnorm : ‖T v‖ = (Real.pi⁻¹) * ‖R (D v)‖ := by
      change ‖D v - Real.pi⁻¹ • v‖ = _
      rw [hidentity, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (inv_pos.mpr Real.pi_pos)]
    rw [hnorm]
    calc
      Real.pi⁻¹ * ‖R (D v)‖ ≤ Real.pi⁻¹ * (E * ‖D v‖) :=
        mul_le_mul_of_nonneg_left (hRbound (D v)) (inv_nonneg.mpr Real.pi_pos.le)
      _ ≤ Real.pi⁻¹ * (E * ((2 / Real.pi) * ‖v‖)) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr Real.pi_pos.le)
        exact mul_le_mul_of_nonneg_left (hDpoint v) hE
      _ = (2 * E / Real.pi ^ 2) * ‖v‖ := by
        field_simp [ne_of_gt Real.pi_pos]
  have hTnorm : ‖T‖ ≤ 2 * E / Real.pi ^ 2 :=
    T.opNorm_le_bound (by positivity) hTpoint
  simpa [T] using hTnorm

/-- The differential of the actual inverse horizontal chart has a quadratic
operator-norm remainder from `pi⁻¹ * id` at the saddle. This follows from the
actual chart differential identity and the two directional estimates for the
Costa horizontal coordinate. -/
lemma saddleHorizontalInverse_fderiv_quadratic_remainder :
    ∃ C > 0, ∃ δ > 0, ∀ q : ℂ, ‖q‖ < δ →
      ‖fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ) q -
          Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ)‖ ≤ C * ‖q‖ ^ 2 := by
  obtain ⟨CH, hCH, δH, hδH, hHderiv⟩ :=
    saddleHorizontalCoordinate_fderiv_operator_quadratic_remainder
  obtain ⟨CW, hCW, hCWwith⟩ := saddleHorizontalInverse_isBigO.exists_pos
  rw [Asymptotics.IsBigOWith_def] at hCWwith
  obtain ⟨δW, hδW, hWbound⟩ := Metric.eventually_nhds_iff_ball.mp hCWwith
  have hinverseComp := saddleHorizontalCoordinate_inverse_fderiv_comp_eventually
  obtain ⟨δcomp, hδcomp, hcompBall⟩ :=
    Metric.eventually_nhds_iff_ball.mp hinverseComp
  let η : ℝ := min δH (Real.sqrt (Real.pi / (2 * CH)))
  have hη : 0 < η := by
    dsimp [η]
    refine lt_min hδH ?_
    exact Real.sqrt_pos.2 (by positivity)
  have hWcont : Tendsto
      (fun q : ℂ ↦ saddleHorizontalChart.symm q - omega) (𝓝 (0 : ℂ)) (𝓝 0) := by
    have hc := analyticAt_saddleHorizontalInverse_real.continuousAt.sub_const omega
    simpa only [saddleHorizontalChart_symm_zero, sub_self] using hc
  have hWsmallEventually :
      ∀ᶠ q : ℂ in 𝓝 (0 : ℂ),
        ‖saddleHorizontalChart.symm q - omega‖ < η := by
    have hball := hWcont.eventually (Metric.ball_mem_nhds (0 : ℂ) hη)
    filter_upwards [hball] with q hq
    simpa [Metric.mem_ball, dist_eq_norm] using hq
  obtain ⟨δcont, hδcont, hWsmallBall⟩ :=
    Metric.eventually_nhds_iff_ball.mp hWsmallEventually
  let C : ℝ := (2 * CH * CW ^ 2) / Real.pi ^ 2
  let δ : ℝ := min δcomp (min δW δcont)
  have hC : 0 < C := by dsimp [C]; positivity
  have hδ : 0 < δ := by dsimp [δ]; exact lt_min hδcomp (lt_min hδW hδcont)
  refine ⟨C, hC, δ, hδ, ?_⟩
  intro q hqsmall
  have hqcomp : q ∈ Metric.ball (0 : ℂ) δcomp := by
    apply Metric.mem_ball.mpr
    simpa [dist_zero_right] using lt_of_lt_of_le hqsmall (min_le_left _ _)
  have hqW : q ∈ Metric.ball (0 : ℂ) δW := by
    apply Metric.mem_ball.mpr
    simpa [dist_zero_right] using
      lt_of_lt_of_le hqsmall (le_trans (min_le_right _ _) (min_le_left _ _))
  have hqcont : q ∈ Metric.ball (0 : ℂ) δcont := by
    apply Metric.mem_ball.mpr
    simpa [dist_zero_right] using
      lt_of_lt_of_le hqsmall (le_trans (min_le_right _ _) (min_le_right _ _))
  have hWsmall : ‖saddleHorizontalChart.symm q - omega‖ < η := hWsmallBall q hqcont
  have hwH : ‖saddleHorizontalChart.symm q - omega‖ < δH := by
    exact lt_of_lt_of_le hWsmall (min_le_left _ _)
  have hWnorm : ‖saddleHorizontalChart.symm q - omega‖ ≤ CW * ‖q‖ := by
    have h := hWbound q hqW
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using h
  have hWsq : ‖saddleHorizontalChart.symm q - omega‖ ^ 2 ≤
      CW ^ 2 * ‖q‖ ^ 2 := by
    have hnonneg : 0 ≤ ‖saddleHorizontalChart.symm q - omega‖ := norm_nonneg _
    calc
      ‖saddleHorizontalChart.symm q - omega‖ ^ 2 ≤ (CW * ‖q‖) ^ 2 :=
        (sq_le_sq₀ hnonneg (mul_nonneg hCW.le (norm_nonneg q))).2 hWnorm
      _ = CW ^ 2 * ‖q‖ ^ 2 := by ring
  have hWupper : ‖saddleHorizontalChart.symm q - omega‖ ≤
      Real.sqrt (Real.pi / (2 * CH)) :=
    le_trans (le_of_lt hWsmall) (min_le_right _ _)
  have hWsquared : ‖saddleHorizontalChart.symm q - omega‖ ^ 2 ≤
      Real.pi / (2 * CH) := by
    have hsqrt : (Real.sqrt (Real.pi / (2 * CH))) ^ 2 =
        Real.pi / (2 * CH) := Real.sq_sqrt (by positivity)
    calc
      ‖saddleHorizontalChart.symm q - omega‖ ^ 2 ≤
          (Real.sqrt (Real.pi / (2 * CH))) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hWupper
      _ = Real.pi / (2 * CH) := hsqrt
  have hEsmall : CH * ‖saddleHorizontalChart.symm q - omega‖ ^ 2 ≤ Real.pi / 2 := by
    calc
      CH * ‖saddleHorizontalChart.symm q - omega‖ ^ 2 ≤
          CH * (Real.pi / (2 * CH)) := mul_le_mul_of_nonneg_left hWsquared hCH.le
      _ = Real.pi / 2 := by field_simp [ne_of_gt hCH]
  have hAop := hHderiv (saddleHorizontalChart.symm q - omega) hwH
  have harg : omega + (saddleHorizontalChart.symm q - omega) =
      saddleHorizontalChart.symm q := by abel
  rw [harg] at hAop
  have hcomp := hcompBall q hqcomp
  have hinverse := saddleHorizontalInverse_fderiv_error_of_operator_bound
    hcomp (mul_nonneg hCH.le (sq_nonneg _)) hAop hEsmall
  have hWnormSquared := hWsq
  change ‖fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ) q -
      Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ)‖ ≤ C * ‖q‖ ^ 2
  calc
    ‖fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ) q -
        Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ)‖ ≤
      2 * (CH * ‖saddleHorizontalChart.symm q - omega‖ ^ 2) / Real.pi ^ 2 := hinverse
    _ ≤ C * ‖q‖ ^ 2 := by
      dsimp [C]
      have hnum : 2 * (CH * ‖saddleHorizontalChart.symm q - omega‖ ^ 2) ≤
          2 * (CH * (CW ^ 2 * ‖q‖ ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left hWnormSquared hCH.le
      calc
        _ ≤ 2 * (CH * (CW ^ 2 * ‖q‖ ^ 2)) / Real.pi ^ 2 :=
          div_le_div_of_nonneg_right hnum (sq_nonneg Real.pi)
        _ = (2 * CH * CW ^ 2 / Real.pi ^ 2) * ‖q‖ ^ 2 := by ring

set_option maxHeartbeats 3000000 in
/-- The actual radial graph-sphere boundary has a uniform `O(epsilon^2)`
first-derivative error after transport to the article conformal coordinate.
The proof uses the genuine inverse-chart differential and the exact chart
composition identity. -/
theorem saddleRescaledSphereLevel_global_article_boundary_first_derivative_estimate :
    ∃ K > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ y : ℂ, ‖y‖ = 1 →
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          (∀ t : ℝ, radius (t + 2 * Real.pi) = radius t) ∧
          ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
          (∀ t : ℝ,
            saddleRescaledBoundaryArticleCoordinate ε radius y
                (t + 2 * Real.pi) =
              saddleRescaledBoundaryArticleCoordinate ε radius y t) ∧
          (∀ t : ℝ,
            radius t ∈ Ioo (1 / 2) (3 / 2) ∧
              ε • (radius t • saddleUnitCircleDirection y t) ∈
                saddleHorizontalChart.target ∧
              ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
                  saddleGraphHeight
                    (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 ∧
              ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t -
                  deriv (saddleUnitCircleDirection y) t‖ ≤ K * ε ^ 2) := by
  obtain ⟨Kradial, hKradial, Kderiv, hKderiv, εradial, hεradial, hradial⟩ :=
    saddleRescaledSphereLevel_global_radial_parameter_C1_estimates
  obtain ⟨Cinv, hCinv, δinv, hδinv, hinverseDeriv⟩ :=
    saddleHorizontalInverse_fderiv_quadratic_remainder
  have hinverseAnalytic : ∀ᶠ q : ℂ in 𝓝 (0 : ℂ),
      AnalyticAt ℝ (saddleHorizontalChart.symm : ℂ → ℂ) q :=
    analyticAt_saddleHorizontalInverse_real.eventually_analyticAt
  obtain ⟨δanalytic, hδanalytic, hAnalyticBall⟩ :=
    Metric.eventually_nhds_iff_ball.mp hinverseAnalytic
  let Kinverse : ℝ := Real.pi * Cinv * (3 / 2) ^ 2 * (Kderiv + 2)
  let K : ℝ := Kinverse + Kradial + Kderiv
  let ε₀ : ℝ := min εradial (min 1 (min (δanalytic / 2) (δinv / 2)))
  have hK : 0 < K := by dsimp [K, Kinverse]; positivity
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  refine ⟨K, hK, ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  have hεradial : ε < εradial := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεone : ε < 1 := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεanalytic : ε < δanalytic / 2 := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hεinverse : ε < δinv / 2 := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hεsq : ε ^ 2 ≤ 1 := by nlinarith
  obtain ⟨radius, hradius, hperiod, hrootSpec⟩ :=
    hradial ε hε hεradial y hy
  let γ : ℝ → ℂ := saddleUnitCircleDirection y
  let β : ℝ → ℂ := fun t ↦ radius t • γ t
  let q : ℝ → ℂ := fun t ↦ ε • β t
  let article : ℝ → ℂ := saddleRescaledBoundaryArticleCoordinate ε radius y
  have hγnorm (t : ℝ) : ‖γ t‖ = 1 := by
    simpa [γ] using saddleUnitCircleDirection_norm hy t
  have hγderivNorm (t : ℝ) : ‖deriv γ t‖ = 1 := by
    simpa [γ] using saddleUnitCircleDirection_fderiv_one_norm hy t
  have hγAt (t : ℝ) : ContDiffAt ℝ ∞ γ t := by
    change ContDiffAt ℝ ∞
      (fun s : ℝ ↦ Real.cos s • y + Real.sin s • ((Complex.I : ℂ) • y)) t
    fun_prop
  have hβAt (t : ℝ) : ContDiffAt ℝ ∞ β t := by
    change ContDiffAt ℝ ∞ (fun s : ℝ ↦ radius s • γ s) t
    exact (contDiff_iff_contDiffAt.mp hradius t).smul (hγAt t)
  have hqAt (t : ℝ) : ContDiffAt ℝ ∞ q t := by
    change ContDiffAt ℝ ∞ (fun s : ℝ ↦ ε • β s) t
    exact (hβAt t).const_smul ε
  have hqnorm (t : ℝ) : ‖q t‖ = ε * radius t := by
    have hrpos : 0 < radius t := lt_trans (by norm_num : (0 : ℝ) < 1 / 2)
      (hrootSpec t).1.1
    rw [show q t = ε • (radius t • γ t) by rfl,
      norm_smul, Real.norm_eq_abs, abs_of_pos hε,
      norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, hγnorm]
    ring
  have hqbound (t : ℝ) : ‖q t‖ ≤ ε * (3 / 2) := by
    rw [hqnorm]
    exact mul_le_mul_of_nonneg_left (le_of_lt (hrootSpec t).1.2) hε.le
  have hqsmallAnalytic (t : ℝ) : q t ∈ Metric.ball (0 : ℂ) δanalytic := by
    apply Metric.mem_ball.mpr
    have hqt : ‖q t‖ < δanalytic := by
      rw [hqnorm]
      nlinarith [hεanalytic, hδanalytic, (hrootSpec t).1.2]
    simpa [dist_zero_right] using hqt
  have hInvAt (t : ℝ) : AnalyticAt ℝ (saddleHorizontalChart.symm : ℂ → ℂ) (q t) :=
    hAnalyticBall (q t) (hqsmallAnalytic t)
  have hArticleAt (t : ℝ) : ContDiffAt ℝ ∞ article t := by
    change ContDiffAt ℝ ∞ (fun s : ℝ ↦ (Real.pi / ε) •
      (saddleHorizontalChart.symm (q s) - omega)) t
    exact ((hInvAt t).contDiffAt.comp t (hqAt t)).sub contDiffAt_const |>.const_smul _
  have harticle : ContDiff ℝ ∞ article := contDiff_iff_contDiffAt.mpr hArticleAt
  have hgammaPeriod (t : ℝ) : γ (t + 2 * Real.pi) = γ t := by
    dsimp [γ, saddleUnitCircleDirection]
    rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hqPeriod (t : ℝ) : q (t + 2 * Real.pi) = q t := by
    simp [q, β, hperiod t, hgammaPeriod t]
  have harticlePeriod (t : ℝ) : article (t + 2 * Real.pi) = article t := by
    change (Real.pi / ε) • (saddleHorizontalChart.symm (q (t + 2 * Real.pi)) - omega) =
      (Real.pi / ε) • (saddleHorizontalChart.symm (q t) - omega)
    rw [hqPeriod]
  have hβfirst (t : ℝ) : deriv β t =
      radius t • deriv γ t + deriv radius t • γ t := by
    have hr : DifferentiableAt ℝ radius t :=
      (contDiff_iff_contDiffAt.mp hradius t).differentiableAt (by norm_num)
    have hγ : DifferentiableAt ℝ γ t := (hγAt t).differentiableAt (by norm_num)
    exact (hr.hasDerivAt.smul hγ.hasDerivAt).deriv
  have hqderiv (t : ℝ) : deriv q t = ε • deriv β t := by
    have h := ((hβAt t).differentiableAt (by norm_num)).hasDerivAt.const_smul ε
    exact h.deriv
  have hbetaBound (t : ℝ) : ‖deriv β t‖ ≤ Kderiv + 2 := by
    obtain ⟨hinterval, _htarget, _hsphere, _hradialError, hderivError⟩ := hrootSpec t
    have hrpos : 0 < radius t := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hinterval.1
    rw [hβfirst]
    calc
      ‖radius t • deriv γ t + deriv radius t • γ t‖ ≤
          ‖radius t • deriv γ t‖ + ‖deriv radius t • γ t‖ := norm_add_le _ _
      _ = |radius t| * ‖deriv γ t‖ + |deriv radius t| * ‖γ t‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ (3 / 2) + Kderiv := by
        rw [abs_of_pos hrpos, hγderivNorm t, hγnorm t]
        nlinarith [hinterval.2, hderivError, hεsq]
      _ ≤ Kderiv + 2 := by linarith
  have hradialDerivativeError (t : ℝ) :
      ‖deriv β t - deriv γ t‖ ≤ (Kradial + Kderiv) * ε ^ 2 := by
    obtain ⟨_hinterval, _htarget, _hsphere, hradialError, hderivError⟩ := hrootSpec t
    have hdecomp : radius t • deriv γ t + deriv radius t • γ t - deriv γ t =
        (radius t - 1) • deriv γ t + deriv radius t • γ t := by module
    rw [hβfirst, hdecomp]
    calc
      ‖(radius t - 1) • deriv γ t + deriv radius t • γ t‖ ≤
          ‖(radius t - 1) • deriv γ t‖ + ‖deriv radius t • γ t‖ := norm_add_le _ _
      _ = |radius t - 1| * ‖deriv γ t‖ + |deriv radius t| * ‖γ t‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
      _ = |radius t - 1| + |deriv radius t| := by
        rw [hγderivNorm t, hγnorm t]
        ring
      _ ≤ Kradial * ε ^ 2 + Kderiv * ε ^ 2 := add_le_add hradialError hderivError
      _ = (Kradial + Kderiv) * ε ^ 2 := by ring
  refine ⟨radius, hradius, hperiod, harticle, harticlePeriod, ?_⟩
  intro t
  obtain ⟨hinterval, htarget, hsphere, _hradialError, _hderivError⟩ := hrootSpec t
  refine ⟨hinterval, htarget, hsphere, ?_⟩
  have hqderivAt : HasFDerivAt q (fderiv ℝ q t) t :=
    (hqAt t).differentiableAt (by norm_num) |>.hasFDerivAt
  have hInvF : HasFDerivAt (saddleHorizontalChart.symm : ℂ → ℂ)
      (fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ) (q t)) (q t) :=
    (hInvAt t).differentiableAt.hasFDerivAt
  have hcompF := hInvF.comp t hqderivAt
  have hcompD : HasDerivAt
      ((saddleHorizontalChart.symm : ℂ → ℂ) ∘ q)
      (fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ) (q t) (deriv q t)) t := by
    simpa only [ContinuousLinearMap.comp_apply, fderiv_apply_one_eq_deriv] using
      hcompF.hasDerivAt
  have harticleDeriv : deriv article t = (Real.pi / ε : ℝ) •
      (fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ) (q t) (deriv q t)) := by
    have h := (hcompD.sub_const omega).const_smul (Real.pi / ε : ℝ)
    have harticleEq : article = (Real.pi / ε : ℝ) •
        (fun s : ℝ ↦ saddleHorizontalChart.symm (q s) - omega) := by
      funext s
      simp [article, saddleRescaledBoundaryArticleCoordinate, q, β, γ]
    rw [harticleEq]
    simpa [Function.comp_def] using h.deriv
  let D : ℂ →L[ℝ] ℂ := fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ) (q t)
  have hcoef : (Real.pi / ε) * ε = Real.pi := by
    field_simp [ne_of_gt hε]
  have harticleMinusBeta : deriv article t - deriv β t =
      Real.pi • ((D - Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ)) (deriv β t)) := by
    rw [harticleDeriv, hqderiv]
    calc
      (Real.pi / ε : ℝ) • D (ε • deriv β t) - deriv β t =
          (((Real.pi / ε) * ε : ℝ) • D (deriv β t)) - deriv β t := by
            rw [map_smul, smul_smul]
      _ = Real.pi • D (deriv β t) - deriv β t := by rw [hcoef]
      _ = Real.pi • (D (deriv β t) - Real.pi⁻¹ • deriv β t) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ (ne_of_gt Real.pi_pos), one_smul]
      _ = Real.pi • ((D - Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ)) (deriv β t)) := by
        simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply]
  have hqsmallInv : ‖q t‖ < δinv := by
    rw [hqnorm]
    nlinarith [hεinverse, hδinv, hinterval.2]
  have hInvOp := hinverseDeriv (q t) hqsmallInv
  have hInvApply : ‖(D - Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ))
      (deriv β t)‖ ≤ Cinv * ‖q t‖ ^ 2 * (Kderiv + 2) := by
    calc
      ‖(D - Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ)) (deriv β t)‖ ≤
          ‖D - Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ)‖ * ‖deriv β t‖ :=
            (D - Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ)).le_opNorm _
      _ ≤ (Cinv * ‖q t‖ ^ 2) * (Kderiv + 2) :=
        mul_le_mul hInvOp (hbetaBound t) (norm_nonneg _) (by positivity)
  have hqbound' := hqbound t
  have hqSquare : ‖q t‖ ^ 2 ≤ (ε * (3 / 2)) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hqbound'
  have harticleBeta : ‖deriv article t - deriv β t‖ ≤ Kinverse * ε ^ 2 := by
    rw [harticleMinusBeta, norm_smul, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    calc
      Real.pi * ‖(D - Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ)) (deriv β t)‖ ≤
          Real.pi * (Cinv * ‖q t‖ ^ 2 * (Kderiv + 2)) :=
            mul_le_mul_of_nonneg_left hInvApply Real.pi_pos.le
      _ ≤ Real.pi * (Cinv * (ε * (3 / 2)) ^ 2 * (Kderiv + 2)) := by
        apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hqSquare hCinv.le
      _ = Kinverse * ε ^ 2 := by dsimp [Kinverse]; ring
  calc
    ‖deriv article t - deriv γ t‖ =
        ‖(deriv article t - deriv β t) + (deriv β t - deriv γ t)‖ := by congr 1; abel
    _ ≤ ‖deriv article t - deriv β t‖ + ‖deriv β t - deriv γ t‖ := norm_add_le _ _
    _ ≤ Kinverse * ε ^ 2 + (Kradial + Kderiv) * ε ^ 2 :=
      add_le_add harticleBeta (hradialDerivativeError t)
    _ = K * ε ^ 2 := by dsimp [K]; ring

/-- The actual article-coordinate boundary has a uniform speed upper bound on
the same radial-root family as its first-derivative error estimate. -/
theorem saddleRescaledSphereLevel_global_article_boundary_speed_upper_bound :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ y : ℂ, ‖y‖ = 1 →
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
          (∀ t : ℝ,
            radius t ∈ Ioo (1 / 2) (3 / 2) ∧
              ε • (radius t • saddleUnitCircleDirection y t) ∈
                saddleHorizontalChart.target ∧
              ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
                saddleGraphHeight
                  (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2) ∧
          ∀ t : ℝ,
            ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ≤ 2 := by
  obtain ⟨K, hK, ε₁, hε₁, hfirst⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_first_derivative_estimate
  let ε₀ : ℝ := min ε₁ (1 / (K + 1))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    positivity
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  have hεfirst : ε < ε₁ := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεratio : ε < 1 / (K + 1) :=
    lt_of_lt_of_le hεsmall (min_le_right _ _)
  have hden : 0 < K + 1 := by linarith
  have hεltone : ε < 1 := by
    have hratio : 1 / (K + 1) < 1 := (div_lt_one hden).2 (by linarith)
    exact lt_trans hεratio hratio
  have hεsq : ε ^ 2 ≤ ε := by nlinarith
  have hεratio' : ε < (K + 1)⁻¹ := by simpa [one_div] using hεratio
  have hKε : K * ε < K / (K + 1) :=
    (mul_lt_mul_of_pos_left hεratio' hK).trans_eq (by ring)
  have hKratio : K / (K + 1) < 1 :=
    (div_lt_one hden).2 (by linarith)
  have hKεsq : K * ε ^ 2 < 1 := by
    calc
      K * ε ^ 2 ≤ K * ε := mul_le_mul_of_nonneg_left hεsq hK.le
      _ < K / (K + 1) := hKε
      _ < 1 := hKratio
  obtain ⟨radius, hradius, hperiod, hcurve, hcurvePeriod, hspec⟩ :=
    hfirst ε hε hεfirst y hy
  refine ⟨radius, hradius, hcurve, ?_, ?_⟩
  · intro t
    obtain ⟨hinterval, htarget, hsphere, _herr⟩ := hspec t
    exact ⟨hinterval, htarget, hsphere⟩
  · intro t
    have herr : ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t -
        deriv (saddleUnitCircleDirection y) t‖ ≤ K * ε ^ 2 := (hspec t).2.2.2
    have hcircle : ‖deriv (saddleUnitCircleDirection y) t‖ = 1 :=
      saddleUnitCircleDirection_fderiv_one_norm hy t
    have htriangle :
        ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ≤
          ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t -
            deriv (saddleUnitCircleDirection y) t‖ +
              ‖deriv (saddleUnitCircleDirection y) t‖ := by
      calc
        _ = ‖(deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t -
            deriv (saddleUnitCircleDirection y) t) +
              deriv (saddleUnitCircleDirection y) t‖ := by congr 1 <;> abel
        _ ≤ _ := norm_add_le _ _
    rw [hcircle] at htriangle
    calc
      ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ≤
          ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t -
            deriv (saddleUnitCircleDirection y) t‖ + 1 := htriangle
      _ ≤ K * ε ^ 2 + 1 := by linarith [herr]
      _ ≤ 2 := by linarith

/-- The actual article-coordinate boundary is a regular parametrized curve at
all sufficiently small scales, with speed bounded below uniformly in the
angular parameter and unit direction. This gives a nondegenerate local
boundary coordinate for the uniform boundary estimates. -/
theorem saddleRescaledSphereLevel_global_article_boundary_speed_lower_bound :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ y : ℂ, ‖y‖ = 1 →
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          (∀ t : ℝ, radius (t + 2 * Real.pi) = radius t) ∧
          ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
          (∀ t : ℝ,
            saddleRescaledBoundaryArticleCoordinate ε radius y
                (t + 2 * Real.pi) =
              saddleRescaledBoundaryArticleCoordinate ε radius y t) ∧
          ∀ t : ℝ,
            radius t ∈ Ioo (1 / 2) (3 / 2) ∧
              ε • (radius t • saddleUnitCircleDirection y t) ∈
                saddleHorizontalChart.target ∧
              ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
                  saddleGraphHeight
                    (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 ∧
              (1 / 2 : ℝ) ≤
                ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ := by
  obtain ⟨K, hK, ε₁, hε₁, hfirst⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_first_derivative_estimate
  let ε₀ : ℝ := min ε₁ (1 / (2 * (K + 1)))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    positivity
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  have hε₁' : ε < ε₁ := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεbound : ε < 1 / (2 * (K + 1)) :=
    lt_of_lt_of_le hεsmall (min_le_right _ _)
  have hprod : ε * (2 * (K + 1)) < 1 :=
    (lt_div_iff₀ (by positivity)).mp hεbound
  have hεltone : ε < 1 := by nlinarith [hprod]
  have hεsq : ε ^ 2 ≤ ε := by
    nlinarith [mul_nonneg hε.le (show 0 ≤ 1 - ε by linarith)]
  have hKε : K * ε < 1 / 2 := by nlinarith [hprod]
  have hKεsq : K * ε ^ 2 < 1 / 2 := by
    calc
      K * ε ^ 2 ≤ K * ε := mul_le_mul_of_nonneg_left hεsq hK.le
      _ < 1 / 2 := hKε
  obtain ⟨radius, hradius, hperiod, harticle, harticlePeriod, hspec⟩ :=
    hfirst ε hε hε₁' y hy
  refine ⟨radius, hradius, hperiod, harticle, harticlePeriod, ?_⟩
  intro t
  obtain ⟨hinterval, htarget, hsphere, hderivativeError⟩ := hspec t
  refine ⟨hinterval, htarget, hsphere, ?_⟩
  let γ : ℝ → ℂ := saddleUnitCircleDirection y
  have hγnorm : ‖deriv γ t‖ = 1 := by
    simpa [γ] using saddleUnitCircleDirection_fderiv_one_norm hy t
  have htriangle : ‖deriv γ t‖ ≤
      ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ +
        ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t - deriv γ t‖ := by
    calc
      ‖deriv γ t‖ = ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t -
          (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t - deriv γ t)‖ := by
        congr 1
        abel
      _ ≤ _ := norm_sub_le _ _
  have herr : ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t -
      deriv γ t‖ < 1 / 2 := lt_of_le_of_lt hderivativeError (by
        simpa using hKεsq)
  rw [hγnorm] at htriangle
  nlinarith [htriangle, herr]

set_option maxHeartbeats 3000000 in
/-- The actual sphere-level boundary has a uniform second-derivative error of
order `epsilon^2` after transport by the genuine inverse horizontal chart to
the article coordinate. The chain rule uses the radial C2 estimate, the
quadratic inverse differential remainder, and the linearly vanishing inverse
Hessian. -/
theorem saddleRescaledSphereLevel_global_article_boundary_second_derivative_estimate :
    ∃ K > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ y : ℂ, ‖y‖ = 1 →
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          (∀ t : ℝ, radius (t + 2 * Real.pi) = radius t) ∧
          ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
          (∀ t : ℝ,
            saddleRescaledBoundaryArticleCoordinate ε radius y
                (t + 2 * Real.pi) =
              saddleRescaledBoundaryArticleCoordinate ε radius y t) ∧
          ∀ t : ℝ,
            radius t ∈ Ioo (1 / 2) (3 / 2) ∧
              ε • (radius t • saddleUnitCircleDirection y t) ∈
                saddleHorizontalChart.target ∧
              ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
                  saddleGraphHeight
                    (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 ∧
              ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) t -
                  deriv (deriv (saddleUnitCircleDirection y)) t‖ ≤ K * ε ^ 2 := by
  obtain ⟨Kvalue, hKvalue, Kderiv, hKderiv, Ksecond, hKsecond,
      εradial, hεradial, hradial⟩ :=
    saddleRescaledSphereLevel_global_boundary_C2_estimates
  obtain ⟨Cinv, hCinv, δinv, hδinv, hinverseDeriv⟩ :=
    saddleHorizontalInverse_fderiv_quadratic_remainder
  obtain ⟨Chess, hChess, δHess, hδHess, hinverseHess⟩ :=
    saddleHorizontalInverse_hessian_linear_remainder
  have hinverseAnalytic : ∀ᶠ q : ℂ in 𝓝 (0 : ℂ),
      AnalyticAt ℝ (saddleHorizontalChart.symm : ℂ → ℂ) q :=
    analyticAt_saddleHorizontalInverse_real.eventually_analyticAt
  obtain ⟨δanalytic, hδanalytic, hAnalyticBall⟩ :=
    Metric.eventually_nhds_iff_ball.mp hinverseAnalytic
  let Bfirst : ℝ := Kvalue + Kderiv + 2
  let Bsecond : ℝ := Kvalue + 2 * Kderiv + Ksecond + 2
  let Kinv : ℝ := Real.pi * Cinv * (3 / 2) ^ 2 * Bsecond
  let Khess : ℝ := Real.pi * Chess * (3 / 2) * Bfirst ^ 2
  let K : ℝ := Kinv + Khess + Kvalue + 2 * Kderiv + Ksecond
  let ε₀ : ℝ := min εradial
    (min 1 (min (δanalytic / 2) (min (δinv / 2) (δHess / 2))))
  have hK : 0 < K := by dsimp [K, Kinv, Khess, Bfirst, Bsecond]; positivity
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  refine ⟨K, hK, ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  have hεradial' : ε < εradial := lt_of_lt_of_le hεsmall
    (le_trans (min_le_left _ _) (le_refl _))
  have hεone : ε < 1 := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεanalytic : ε < δanalytic / 2 := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hεinverse : ε < δinv / 2 := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hεhess : ε < δHess / 2 := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _))))
  have hεsq : ε ^ 2 ≤ 1 := by nlinarith
  obtain ⟨radius, hradius, hperiod, hroot⟩ := hradial ε hε hεradial' y hy
  let γ : ℝ → ℂ := saddleUnitCircleDirection y
  let β : ℝ → ℂ := fun t ↦ radius t • γ t
  let q : ℝ → ℂ := fun t ↦ ε • β t
  let article : ℝ → ℂ := saddleRescaledBoundaryArticleCoordinate ε radius y
  have hγnorm (t : ℝ) : ‖γ t‖ = 1 := by
    simpa [γ] using saddleUnitCircleDirection_norm hy t
  have hγderivNorm (t : ℝ) : ‖deriv γ t‖ = 1 := by
    simpa [γ] using saddleUnitCircleDirection_fderiv_one_norm hy t
  have hγsecond (t : ℝ) : deriv (deriv γ) t = -γ t := by
    simpa [γ] using saddleUnitCircleDirection_second_derivative y t
  have hγsecondNorm (t : ℝ) : ‖deriv (deriv γ) t‖ = 1 := by
    rw [hγsecond, norm_neg, hγnorm]
  have hγAt (t : ℝ) : ContDiffAt ℝ ∞ γ t := by
    change ContDiffAt ℝ ∞
      (fun s : ℝ ↦ Real.cos s • y + Real.sin s • ((Complex.I : ℂ) • y)) t
    fun_prop
  have hβAt (t : ℝ) : ContDiffAt ℝ ∞ β t := by
    change ContDiffAt ℝ ∞ (fun s : ℝ ↦ radius s • γ s) t
    exact (contDiff_iff_contDiffAt.mp hradius t).smul (hγAt t)
  have hqAt (t : ℝ) : ContDiffAt ℝ ∞ q t := by
    change ContDiffAt ℝ ∞ (fun s : ℝ ↦ ε • β s) t
    exact (hβAt t).const_smul ε
  have hqnorm (t : ℝ) : ‖q t‖ = ε * radius t := by
    have hrpos : 0 < radius t := lt_trans (by norm_num : (0 : ℝ) < 1 / 2)
      (hroot t).1.1
    rw [show q t = ε • (radius t • γ t) by rfl,
      norm_smul, Real.norm_eq_abs, abs_of_pos hε,
      norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, hγnorm]
    ring
  have hqbound (t : ℝ) : ‖q t‖ ≤ ε * (3 / 2) := by
    rw [hqnorm]
    exact mul_le_mul_of_nonneg_left (le_of_lt (hroot t).1.2) hε.le
  have hqsmallAnalytic (t : ℝ) : q t ∈ Metric.ball (0 : ℂ) δanalytic := by
    apply Metric.mem_ball.mpr
    have hqt : ‖q t‖ < δanalytic := by
      rw [hqnorm]
      nlinarith [hεanalytic, hδanalytic, (hroot t).1.2]
    simpa [dist_zero_right] using hqt
  have hInvAt (t : ℝ) : AnalyticAt ℝ
      (saddleHorizontalChart.symm : ℂ → ℂ) (q t) :=
    hAnalyticBall (q t) (hqsmallAnalytic t)
  have harticleAt (t : ℝ) : ContDiffAt ℝ ∞ article t := by
    change ContDiffAt ℝ ∞ (fun s : ℝ ↦ (Real.pi / ε) •
      (saddleHorizontalChart.symm (q s) - omega)) t
    exact ((hInvAt t).contDiffAt.comp t (hqAt t)).sub contDiffAt_const |>.const_smul _
  have harticle : ContDiff ℝ ∞ article := contDiff_iff_contDiffAt.mpr harticleAt
  have hgammaPeriod (t : ℝ) : γ (t + 2 * Real.pi) = γ t := by
    dsimp [γ, saddleUnitCircleDirection]
    rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hqPeriod (t : ℝ) : q (t + 2 * Real.pi) = q t := by
    simp [q, β, hperiod t, hgammaPeriod t]
  have harticlePeriod (t : ℝ) : article (t + 2 * Real.pi) = article t := by
    change (Real.pi / ε) • (saddleHorizontalChart.symm (q (t + 2 * Real.pi)) - omega) =
      (Real.pi / ε) • (saddleHorizontalChart.symm (q t) - omega)
    rw [hqPeriod]
  refine ⟨radius, hradius, hperiod, harticle, harticlePeriod, ?_⟩
  intro t
  obtain ⟨hinterval, htarget, hsphere, hβvalue, hβfirstError, hβsecondError⟩ := hroot t
  refine ⟨hinterval, htarget, hsphere, ?_⟩
  have hβfirstBound : ‖deriv β t‖ ≤ Bfirst := by
    have hγbound : ‖deriv γ t‖ = 1 := hγderivNorm t
    have herror : ‖deriv β t - deriv γ t‖ ≤
        (Kvalue + Kderiv) * ε ^ 2 := by simpa [β, γ] using hβfirstError
    have htriangle : ‖deriv β t‖ ≤
        ‖deriv β t - deriv γ t‖ + ‖deriv γ t‖ := by
      calc
        ‖deriv β t‖ = ‖(deriv β t - deriv γ t) + deriv γ t‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    dsimp [Bfirst]
    nlinarith [htriangle, herror, hγbound]
  have hβsecondBound : ‖deriv (deriv β) t‖ ≤ Bsecond := by
    have herror : ‖deriv (deriv β) t - deriv (deriv γ) t‖ ≤
        (Kvalue + 2 * Kderiv + Ksecond) * ε ^ 2 := by
      simpa [β, γ] using hβsecondError
    have htriangle : ‖deriv (deriv β) t‖ ≤
        ‖deriv (deriv β) t - deriv (deriv γ) t‖ +
          ‖deriv (deriv γ) t‖ := by
      calc
        ‖deriv (deriv β) t‖ =
            ‖(deriv (deriv β) t - deriv (deriv γ) t) +
                deriv (deriv γ) t‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    dsimp [Bsecond]
    nlinarith [htriangle, herror, hγsecondNorm t]
  have hqsmallInv : ‖q t‖ < δinv := by
    rw [hqnorm]
    calc
      ε * radius t ≤ ε * (3 / 2) :=
        mul_le_mul_of_nonneg_left hinterval.2.le hε.le
      _ < (δinv / 2) * (3 / 2) :=
        mul_lt_mul_of_pos_right hεinverse (by norm_num)
      _ < δinv := by nlinarith [hδinv]
  have hqsmallHess : ‖q t‖ < δHess := by
    rw [hqnorm]
    calc
      ε * radius t ≤ ε * (3 / 2) :=
        mul_le_mul_of_nonneg_left hinterval.2.le hε.le
      _ < (δHess / 2) * (3 / 2) :=
        mul_lt_mul_of_pos_right hεhess (by norm_num)
      _ < δHess := by nlinarith [hδHess]
  have hqderiv (t : ℝ) : deriv q t = ε • deriv β t := by
    simp [q]
  have hqderivFun : deriv q = ε • deriv β := by
    funext s
    simp [q]
  have hqsecond (t : ℝ) : deriv (deriv q) t = ε • deriv (deriv β) t := by
    rw [hqderivFun]
    exact deriv_const_smul_field (x := t) ε (deriv β)
  have harticleEq : article = (Real.pi / ε : ℝ) •
      (fun s : ℝ ↦ saddleHorizontalChart.symm (q s) - omega) := by
    funext s
    simp [article, saddleRescaledBoundaryArticleCoordinate, q, β, γ]
  let D : ℂ →L[ℝ] ℂ :=
    fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ) (q t)
  let Hslice : ℂ := fderiv ℝ
      (fun z : ℂ ↦ fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ) z (deriv q t))
      (q t) (deriv q t)
  have hchain := deriv_deriv_comp_fderiv
    (f := (saddleHorizontalChart.symm : ℂ → ℂ)) (g := q) (x := t)
    ((hInvAt t).contDiffAt (n := 2)) (hqAt t |>.of_le (by norm_num))
  have hchain' : deriv (deriv
      ((saddleHorizontalChart.symm : ℂ → ℂ) ∘ q)) t =
      Hslice + D (deriv (deriv q) t) := by
    simpa [Hslice, D] using hchain
  have harticleDerivFun : deriv article =
      (Real.pi / ε : ℝ) • deriv
        ((saddleHorizontalChart.symm : ℂ → ℂ) ∘ q) := by
    rw [harticleEq]
    funext s
    rw [deriv_const_smul_field, deriv_sub_const]
    rfl
  have harticleSecond : deriv (deriv article) t =
      Real.pi • D (deriv (deriv β) t) + (Real.pi / ε) • Hslice := by
    rw [harticleDerivFun, deriv_const_smul_field]
    rw [hchain', hqsecond]
    have hcoef : (Real.pi / ε) * ε = Real.pi := by
      field_simp [ne_of_gt hε]
    rw [smul_add, map_smul, smul_smul, hcoef]
    module
  have hInvOp : ‖D - Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ)‖ ≤
      Cinv * ‖q t‖ ^ 2 := hinverseDeriv (q t) hqsmallInv
  have hHessOp : ‖fderiv ℝ
      (fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ)) (q t)‖ ≤
        Chess * ‖q t‖ := hinverseHess (q t) hqsmallHess
  have hHsliceBound : ‖Hslice‖ ≤ Chess * ‖q t‖ * ‖deriv q t‖ ^ 2 := by
    have hG2 : ContDiffAt ℝ 2 (saddleHorizontalChart.symm : ℂ → ℂ) (q t) :=
      (hInvAt t).contDiffAt (n := 2)
    have hdf : DifferentiableAt ℝ
        (fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ)) (q t) :=
      (hG2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have happ := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L (deriv q t))
      (fderiv_clm_apply hdf (differentiableAt_const (deriv q t)))
    have hz : fderiv ℝ (fun _ : ℂ ↦ deriv q t) (q t) = 0 :=
      (hasFDerivAt_const (𝕜 := ℝ) (deriv q t) (q t)).fderiv
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.flip_apply] at happ
    rw [hz] at happ
    simp only [zero_apply, map_zero, zero_add] at happ
    have hdiag : Hslice =
        (fderiv ℝ (fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ))
          (q t) (deriv q t)) (deriv q t) := happ
    rw [hdiag]
    calc
      ‖(fderiv ℝ (fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ))
          (q t) (deriv q t)) (deriv q t)‖ ≤
        ‖fderiv ℝ (fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ))
          (q t) (deriv q t)‖ * ‖deriv q t‖ :=
            (fderiv ℝ (fderiv ℝ (saddleHorizontalChart.symm : ℂ → ℂ))
              (q t) (deriv q t)).le_opNorm (deriv q t)
      _ ≤ (Chess * ‖q t‖ * ‖deriv q t‖) * ‖deriv q t‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        calc
          ‖fderiv ℝ (fderiv ℝ
              (saddleHorizontalChart.symm : ℂ → ℂ)) (q t) (deriv q t)‖ ≤
              ‖fderiv ℝ (fderiv ℝ
                (saddleHorizontalChart.symm : ℂ → ℂ)) (q t)‖ *
                ‖deriv q t‖ :=
              (fderiv ℝ (fderiv ℝ
                (saddleHorizontalChart.symm : ℂ → ℂ)) (q t)).le_opNorm
                  (deriv q t)
          _ ≤ Chess * ‖q t‖ * ‖deriv q t‖ :=
              mul_le_mul_of_nonneg_right hHessOp (norm_nonneg _)
      _ = Chess * ‖q t‖ * ‖deriv q t‖ ^ 2 := by ring
  have hqbound' : ‖q t‖ ≤ ε * (3 / 2) := hqbound t
  have hqSquare : ‖q t‖ ^ 2 ≤ (ε * (3 / 2)) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hqbound'
  have hqderivBound : ‖deriv q t‖ ≤ ε * Bfirst := by
    rw [hqderiv t, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left hβfirstBound hε.le
  have hqderivSquare : ‖deriv q t‖ ^ 2 ≤ (ε * Bfirst) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hqderivBound
  have harticleMinusBeta : deriv (deriv article) t - deriv (deriv β) t =
      Real.pi • ((D - Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ))
        (deriv (deriv β) t)) + (Real.pi / ε) • Hslice := by
    rw [harticleSecond]
    let v : ℂ := deriv (deriv β) t
    have hv : Real.pi • D v - v =
        Real.pi • ((D - Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ)) v) := by
      have hpi : (Real.pi * Real.pi⁻¹) • v = v := by
        rw [mul_inv_cancel₀ (ne_of_gt Real.pi_pos), one_smul]
      calc
        Real.pi • D v - v = Real.pi • D v - (Real.pi * Real.pi⁻¹) • v := by rw [hpi]
        _ = Real.pi • D v - Real.pi • (Real.pi⁻¹ • v) := by rw [smul_smul]
        _ = Real.pi • (D v - Real.pi⁻¹ • v) := by rw [smul_sub]
        _ = Real.pi • ((D - Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ)) v) := by
          simp
    calc
      Real.pi • D v + (Real.pi / ε) • Hslice - v =
          (Real.pi • D v - v) + (Real.pi / ε) • Hslice := by abel
      _ = Real.pi • ((D - Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ)) v) +
            (Real.pi / ε) • Hslice := by rw [hv]
  have hfirstError : ‖Real.pi • ((D - Real.pi⁻¹ •
      (ContinuousLinearMap.id ℝ ℂ)) (deriv (deriv β) t))‖ ≤ Kinv * ε ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    calc
      Real.pi * ‖(D - Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ))
          (deriv (deriv β) t)‖ ≤
          Real.pi * (Cinv * ‖q t‖ ^ 2 * Bsecond) := by
        apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
        calc
          ‖(D - Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ))
              (deriv (deriv β) t)‖ ≤
              ‖D - Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ)‖ *
                ‖deriv (deriv β) t‖ := (D - Real.pi⁻¹ •
                  (ContinuousLinearMap.id ℝ ℂ)).le_opNorm _
          _ ≤ Cinv * ‖q t‖ ^ 2 * Bsecond := by
            exact mul_le_mul hInvOp hβsecondBound (norm_nonneg _)
              (by positivity)
      _ ≤ Real.pi * (Cinv * (ε * (3 / 2)) ^ 2 * Bsecond) := by
        apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hqSquare hCinv.le
      _ = Kinv * ε ^ 2 := by dsimp [Kinv]; ring
  have hsecondError : ‖(Real.pi / ε) • Hslice‖ ≤ Khess * ε ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos Real.pi_pos hε)]
    calc
      (Real.pi / ε) * ‖Hslice‖ ≤
          (Real.pi / ε) * (Chess * ‖q t‖ * ‖deriv q t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hHsliceBound (div_nonneg Real.pi_pos.le hε.le)
      _ ≤ (Real.pi / ε) *
          (Chess * (ε * (3 / 2)) * (ε * Bfirst) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg Real.pi_pos.le hε.le)
        calc
          Chess * ‖q t‖ * ‖deriv q t‖ ^ 2 ≤
              Chess * ‖q t‖ * (ε * Bfirst) ^ 2 := by
            apply mul_le_mul_of_nonneg_left hqderivSquare
            positivity
          _ ≤ Chess * (ε * (3 / 2)) * (ε * Bfirst) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            exact mul_le_mul_of_nonneg_left hqbound' hChess.le
      _ = Khess * ε ^ 2 := by
        dsimp [Khess]
        field_simp [ne_of_gt hε]
  have hcompareBeta : ‖deriv (deriv β) t - deriv (deriv γ) t‖ ≤
      (Kvalue + 2 * Kderiv + Ksecond) * ε ^ 2 := by
    simpa [β, γ] using hβsecondError
  calc
    ‖deriv (deriv article) t - deriv (deriv γ) t‖ =
        ‖(deriv (deriv article) t - deriv (deriv β) t) +
          (deriv (deriv β) t - deriv (deriv γ) t)‖ := by congr 1; abel
    _ ≤ ‖deriv (deriv article) t - deriv (deriv β) t‖ +
        ‖deriv (deriv β) t - deriv (deriv γ) t‖ := norm_add_le _ _
    _ ≤ (Kinv + Khess + Kvalue + 2 * Kderiv + Ksecond) * ε ^ 2 := by
      rw [harticleMinusBeta]
      calc
        ‖Real.pi • ((D - Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ))
            (deriv (deriv β) t)) + (Real.pi / ε) • Hslice‖ +
            ‖deriv (deriv β) t - deriv (deriv γ) t‖ ≤
          ‖Real.pi • ((D - Real.pi⁻¹ • (ContinuousLinearMap.id ℝ ℂ))
            (deriv (deriv β) t))‖ + ‖(Real.pi / ε) • Hslice‖ +
            ‖deriv (deriv β) t - deriv (deriv γ) t‖ := by
              exact add_le_add (norm_add_le _ _) le_rfl
        _ ≤ Kinv * ε ^ 2 + Khess * ε ^ 2 +
            (Kvalue + 2 * Kderiv + Ksecond) * ε ^ 2 := by
              exact add_le_add (add_le_add (hfirstError) hsecondError) hcompareBeta
        _ = (Kinv + Khess + Kvalue + 2 * Kderiv + Ksecond) * ε ^ 2 := by ring
    _ = K * ε ^ 2 := by dsimp [K]

/-- In article coordinates, the actual graph-sphere boundary remains uniformly
`O(epsilon^2)` close in value to the limiting unit circle. This is the
boundary-level instance of the cubic remainder for the genuine inverse
horizontal chart; it does not assert derivative convergence. -/
theorem saddleRescaledSphereLevel_global_article_boundary_value_estimate :
    ∃ K > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ y : ℂ, ‖y‖ = 1 →
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          (∀ t : ℝ, radius (t + 2 * Real.pi) = radius t) ∧
          ∀ t : ℝ,
            radius t ∈ Ioo (1 / 2) (3 / 2) ∧
              ε • (radius t • saddleUnitCircleDirection y t) ∈
                saddleHorizontalChart.target ∧
              ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
              saddleGraphHeight
                    (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 ∧
              ‖saddleRescaledBoundaryArticleCoordinate ε radius y t -
                  saddleUnitCircleDirection y t‖ ≤ K * ε ^ 2 := by
  obtain ⟨C, hC, hCwith⟩ := saddleHorizontalInverse_cubic.exists_pos
  rw [Asymptotics.IsBigOWith_def] at hCwith
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff_ball.mp hCwith
  obtain ⟨Kradial, hKradial, Kderiv, hKderiv, εradial, hεradial, hradial⟩ :=
    saddleRescaledSphereLevel_global_radial_parameter_C1_estimates
  let Kcoordinate : ℝ := C * (Real.pi * (3 / 2) ^ 3)
  let K : ℝ := Kcoordinate + Kradial
  let ε₀ : ℝ := min εradial (δ / 2)
  have hK : 0 < K := by dsimp [K]; positivity
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; exact lt_min hεradial (by positivity)
  refine ⟨K, hK, ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  have hεradial' : ε < εradial := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεδ : ε < δ / 2 := lt_of_lt_of_le hεsmall (min_le_right _ _)
  obtain ⟨radius, hradius, hperiod, hrootSpec⟩ :=
    hradial ε hε hεradial' y hy
  let γ : ℝ → ℂ := saddleUnitCircleDirection y
  let β : ℝ → ℂ := fun t ↦ radius t • γ t
  let q : ℝ → ℂ := fun t ↦ ε • β t
  have hγnorm (t : ℝ) : ‖γ t‖ = 1 := by
    simpa [γ] using saddleUnitCircleDirection_norm hy t
  have hqnorm (t : ℝ) : ‖q t‖ = ε * radius t := by
    have hrpos : 0 < radius t := lt_trans (by norm_num : (0 : ℝ) < 1 / 2)
      (hrootSpec t).1.1
    rw [show q t = ε • (radius t • γ t) by rfl,
      norm_smul, Real.norm_eq_abs, abs_of_pos hε,
      norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, hγnorm]
    ring
  have hqsmall (t : ℝ) : ‖q t‖ < δ := by
    rw [hqnorm]
    have hrupper : radius t < 3 / 2 := (hrootSpec t).1.2
    nlinarith [hεδ, hδ]
  refine ⟨radius, hradius, hperiod, ?_⟩
  intro t
  obtain ⟨hinterval, htarget, hsphere, hradialError, _hderivError⟩ := hrootSpec t
  refine ⟨hinterval, htarget, hsphere, ?_⟩
  have hrem : ‖saddleHorizontalChart.symm (q t) - omega -
      q t / (Real.pi : ℂ)‖ ≤ C * ‖q t‖ ^ 3 := by
    have h := hbound (q t) (by
      simpa [Metric.mem_ball, dist_eq_norm] using hqsmall t)
    simpa only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using h
  have hmodel : ((Real.pi / ε : ℝ) : ℂ) *
      (q t / (Real.pi : ℂ)) = β t := by
    have hq : q t = (ε : ℂ) * β t := by
      simp [q, β, Complex.real_smul]
    rw [hq]
    calc
      ((Real.pi / ε : ℝ) : ℂ) * (((ε : ℂ) * β t) / (Real.pi : ℂ)) =
          ((((Real.pi / ε : ℝ) : ℂ) * ε) / (Real.pi : ℂ)) * β t := by ring
      _ = β t := by
        have hs : ((((Real.pi / ε : ℝ) : ℂ) * ε) / (Real.pi : ℂ)) = 1 := by
          push_cast
          field_simp [Real.pi_ne_zero, ne_of_gt hε]
        rw [hs, one_mul]
  have harticle : saddleRescaledBoundaryArticleCoordinate ε radius y t =
      ((Real.pi / ε : ℝ) : ℂ) *
        (saddleHorizontalChart.symm (q t) - omega) := by
    simp [saddleRescaledBoundaryArticleCoordinate, q, β, γ,
      Complex.real_smul]
  have hfactor : saddleRescaledBoundaryArticleCoordinate ε radius y t - β t =
      ((Real.pi / ε : ℝ) : ℂ) *
        (saddleHorizontalChart.symm (q t) - omega - q t / (Real.pi : ℂ)) := by
    rw [harticle]
    calc
      _ = ((Real.pi / ε : ℝ) : ℂ) *
          (saddleHorizontalChart.symm (q t) - omega) -
            ((Real.pi / ε : ℝ) : ℂ) * (q t / (Real.pi : ℂ)) := by
              rw [hmodel]
      _ = ((Real.pi / ε : ℝ) : ℂ) *
          (saddleHorizontalChart.symm (q t) - omega - q t / (Real.pi : ℂ)) := by
              rw [← mul_sub]
  have hqbound : ‖q t‖ ≤ ε * (3 / 2) := by
    rw [hqnorm]
    exact mul_le_mul_of_nonneg_left
      (le_of_lt (hrootSpec t).1.2) hε.le
  have hqcube : ‖q t‖ ^ 3 ≤ (ε * (3 / 2)) ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg _) hqbound 3
  have hscaleNorm : ‖((Real.pi / ε : ℝ) : ℂ)‖ = Real.pi / ε := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos Real.pi_pos hε)]
  have hcoordinate : ‖saddleRescaledBoundaryArticleCoordinate ε radius y t - β t‖ ≤
      Kcoordinate * ε ^ 2 := by
    rw [hfactor, norm_mul, hscaleNorm]
    calc
    (Real.pi / ε) *
        ‖saddleHorizontalChart.symm (q t) - omega - q t / (Real.pi : ℂ)‖ ≤
      (Real.pi / ε) * (C * ‖q t‖ ^ 3) :=
        mul_le_mul_of_nonneg_left hrem (by positivity)
    _ ≤ (Real.pi / ε) * (C * (ε * (3 / 2)) ^ 3) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hqcube hC.le
    _ = Kcoordinate * ε ^ 2 := by
      dsimp [Kcoordinate]
      field_simp [ne_of_gt hε]
  have hradialCoordinate : ‖β t - γ t‖ ≤ Kradial * ε ^ 2 := by
    have hidentity : β t - γ t = (radius t - 1) • γ t := by
      calc
        β t - γ t = radius t • γ t - (1 : ℝ) • γ t := by simp [β]
        _ = (radius t - 1) • γ t := (sub_smul _ _ _).symm
    rw [hidentity, norm_smul, Real.norm_eq_abs, hγnorm]
    simpa using hradialError
  calc
    ‖saddleRescaledBoundaryArticleCoordinate ε radius y t - γ t‖ =
        ‖(saddleRescaledBoundaryArticleCoordinate ε radius y t - β t) +
            (β t - γ t)‖ := by congr 1; abel
    _ ≤ ‖saddleRescaledBoundaryArticleCoordinate ε radius y t - β t‖ +
        ‖β t - γ t‖ := norm_add_le _ _
    _ ≤ Kcoordinate * ε ^ 2 + Kradial * ε ^ 2 := add_le_add hcoordinate hradialCoordinate
    _ = K * ε ^ 2 := by dsimp [K]; ring

/-- The uniform first- and second-derivative estimates can be realized by one
and the same actual article-coordinate boundary parameter. Its speed is
bounded below, and its second derivative is bounded above independently of
the small scale, direction, and angular parameter. -/
theorem saddleRescaledSphereLevel_global_article_boundary_uniform_C2_chart_bounds :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ y : ℂ, ‖y‖ = 1 →
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          (∀ t : ℝ, radius (t + 2 * Real.pi) = radius t) ∧
          ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
          (∀ t : ℝ,
            saddleRescaledBoundaryArticleCoordinate ε radius y
                (t + 2 * Real.pi) =
              saddleRescaledBoundaryArticleCoordinate ε radius y t) ∧
          ∀ t : ℝ,
            radius t ∈ Ioo (1 / 2) (3 / 2) ∧
              ε • (radius t • saddleUnitCircleDirection y t) ∈
                saddleHorizontalChart.target ∧
              ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
                  saddleGraphHeight
                    (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 ∧
              (1 / 2 : ℝ) ≤
                ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ∧
              ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) t‖ ≤ 2 := by
  obtain ⟨εspeed, hεspeed, hspeed⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_speed_lower_bound
  obtain ⟨Ksecond, hKsecond, εC2, hεC2, hsecond⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_second_derivative_estimate
  obtain ⟨εunique, hεunique, hunique⟩ :=
    saddleRescaledSphereLevel_existsUnique_radial_root
  let δ : ℝ := 1 / (Ksecond + 1)
  let ε₀ : ℝ := min εspeed (min εC2 (min εunique δ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hεspeed (lt_min hεC2 (lt_min hεunique hδ))
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  have hεspeed' : ε < εspeed := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεC2' : ε < εC2 := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεunique' : ε < εunique := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hεδ : ε < δ := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hprod : ε * (Ksecond + 1) < 1 := by
    simpa [δ] using (lt_div_iff₀ (by positivity)).mp hεδ
  have hεltone : ε < 1 := by nlinarith [hprod]
  have hεsq : ε ^ 2 ≤ ε := by
    nlinarith [mul_nonneg hε.le (show 0 ≤ 1 - ε by linarith)]
  have hKε : Ksecond * ε < 1 := by nlinarith [hprod]
  have hKεsq : Ksecond * ε ^ 2 ≤ 1 := by
    calc
      Ksecond * ε ^ 2 ≤ Ksecond * ε := mul_le_mul_of_nonneg_left hεsq hKsecond.le
      _ ≤ 1 := hKε.le
  obtain ⟨radius₁, hradius₁, hperiod₁, harticle₁, harticlePeriod₁, hspec₁⟩ :=
    hspeed ε hε hεspeed' y hy
  obtain ⟨radius₂, hradius₂, hperiod₂, harticle₂, harticlePeriod₂, hspec₂⟩ :=
    hsecond ε hε hεC2' y hy
  let γ : ℝ → ℂ := saddleUnitCircleDirection y
  have hγnorm (t : ℝ) : ‖γ t‖ = 1 := by
    simpa [γ] using saddleUnitCircleDirection_norm hy t
  have hradiusEq (t : ℝ) : radius₁ t = radius₂ t := by
    obtain ⟨r₀, _hr₀, hrootUnique⟩ :=
      hunique ε hε hεunique' (γ t) (hγnorm t)
    obtain ⟨hI₁, htarget₁, hsphere₁, _hspeed⟩ := hspec₁ t
    obtain ⟨hI₂, htarget₂, hsphere₂, _hsecond⟩ := hspec₂ t
    have hroot₁ : radius₁ t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radius₁ t • γ t) ∈ saddleHorizontalChart.target ∧
        ‖ε • (radius₁ t • γ t)‖ ^ 2 +
          saddleGraphHeight (ε • (radius₁ t • γ t)) ^ 2 = ε ^ 2 := by
      refine ⟨hI₁, ?_, ?_⟩
      · simpa [γ] using htarget₁
      · simpa [γ] using hsphere₁
    have hroot₂ : radius₂ t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radius₂ t • γ t) ∈ saddleHorizontalChart.target ∧
        ‖ε • (radius₂ t • γ t)‖ ^ 2 +
          saddleGraphHeight (ε • (radius₂ t • γ t)) ^ 2 = ε ^ 2 := by
      refine ⟨hI₂, ?_, ?_⟩
      · simpa [γ] using htarget₂
      · simpa [γ] using hsphere₂
    calc
      radius₁ t = r₀ := hrootUnique (radius₁ t) hroot₁
      _ = radius₂ t := (hrootUnique (radius₂ t) hroot₂).symm
  have hradii : radius₁ = radius₂ := funext hradiusEq
  have harticleEq : saddleRescaledBoundaryArticleCoordinate ε radius₁ y =
      saddleRescaledBoundaryArticleCoordinate ε radius₂ y := by
    funext t
    simp [saddleRescaledBoundaryArticleCoordinate, hradii]
  have hsecondEq := congrArg (fun f : ℝ → ℂ ↦ deriv (deriv f)) harticleEq
  refine ⟨radius₁, hradius₁, hperiod₁, harticle₁, harticlePeriod₁, ?_⟩
  intro t
  obtain ⟨hinterval, htarget, hsphere, hspeedBound⟩ := hspec₁ t
  obtain ⟨_hinterval₂, _htarget₂, _hsphere₂, hsecondError⟩ := hspec₂ t
  have hsecondEqAt :
      deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius₁ y)) t =
        deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius₂ y)) t :=
    congrFun hsecondEq t
  have hcircleSecondNorm :
      ‖deriv (deriv (saddleUnitCircleDirection y)) t‖ = 1 := by
    rw [saddleUnitCircleDirection_second_derivative, norm_neg]
    exact saddleUnitCircleDirection_norm hy t
  have htriangle :
      ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius₂ y)) t‖ ≤
        ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius₂ y)) t -
            deriv (deriv (saddleUnitCircleDirection y)) t‖ +
          ‖deriv (deriv (saddleUnitCircleDirection y)) t‖ := by
    calc
      _ = ‖(deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius₂ y)) t -
          deriv (deriv (saddleUnitCircleDirection y)) t) +
          deriv (deriv (saddleUnitCircleDirection y)) t‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have hsecond₂ :
      ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius₂ y)) t‖ ≤ 2 := by
    calc
      _ ≤ Ksecond * ε ^ 2 + 1 := by
        exact le_trans htriangle (add_le_add hsecondError (le_of_eq hcircleSecondNorm))
      _ ≤ 2 := by linarith [hKεsq]
  refine ⟨hinterval, htarget, hsphere, hspeedBound, ?_⟩
  rw [hsecondEqAt]
  exact hsecond₂

/-- The tangent of the genuine article-coordinate boundary is uniformly
Lipschitz in its angular parameter. The bound follows from the common
parameter's actual second-derivative estimate, without replacing the curve by
the limiting circle. -/
theorem saddleRescaledSphereLevel_global_article_boundary_tangent_lipschitz :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ y : ℂ, ‖y‖ = 1 →
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          (∀ t : ℝ, radius (t + 2 * Real.pi) = radius t) ∧
          ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
          (∀ t : ℝ,
            saddleRescaledBoundaryArticleCoordinate ε radius y
                (t + 2 * Real.pi) =
              saddleRescaledBoundaryArticleCoordinate ε radius y t) ∧
          (∀ t : ℝ,
            radius t ∈ Ioo (1 / 2) (3 / 2) ∧
              ε • (radius t • saddleUnitCircleDirection y t) ∈
                saddleHorizontalChart.target ∧
              ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
                  saddleGraphHeight
                    (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 ∧
              (1 / 2 : ℝ) ≤
                ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ∧
              ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) t‖ ≤ 2) ∧
          LipschitzWith (2 : NNReal)
            (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) := by
  obtain ⟨ε₀, hε₀, huniform⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_uniform_C2_chart_bounds
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  obtain ⟨radius, hradius, hperiod, harticle, harticlePeriod, hspec⟩ :=
    huniform ε hε hεsmall y hy
  refine ⟨radius, hradius, hperiod, harticle, harticlePeriod, hspec, ?_⟩
  have harticle₂ : ContDiff ℝ 2
      (saddleRescaledBoundaryArticleCoordinate ε radius y) :=
    harticle.of_le (by norm_num)
  have hderiv : ContDiff ℝ 1
      (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) :=
    harticle₂.deriv'
  have hdifferentiable : Differentiable ℝ
      (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) :=
    hderiv.differentiable (by norm_num)
  apply lipschitzWith_of_nnnorm_deriv_le hdifferentiable
  intro t
  exact_mod_cast ((hspec t).2.2.2.2)

lemma saddleBoundary_lipschitz_bounded_holderWith
    {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]
    (f : X → F) (C : NNReal) (hf : LipschitzWith C f)
    (hb : ∀ x, ‖f x‖ ≤ (C : ℝ))
    (α : NNReal) (hα : α ≤ 1) : HolderWith (2 * C) α f := by
  apply compactHolderWith_of_dist_bound
  intro x y
  change dist (f x) (f y) ≤ (2 * (C : ℝ)) * dist x y ^ (α : ℝ)
  by_cases hxy : x = y
  · subst y
    simp only [dist_self]
    positivity
  have hd : 0 < dist x y := dist_pos.mpr hxy
  by_cases hsmall : dist x y ≤ 1
  · have hp : dist x y ≤ dist x y ^ (α : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hd hsmall
        (show (α : ℝ) ≤ 1 by exact_mod_cast hα)
    calc
      _ ≤ (C : ℝ) * dist x y := hf.dist_le_mul x y
      _ ≤ (C : ℝ) * dist x y ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_left hp C.coe_nonneg
      _ ≤ _ := by
        nlinarith [mul_nonneg C.coe_nonneg
          (Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) (α : ℝ))]
  · have hp : 1 ≤ dist x y ^ (α : ℝ) := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
        (le_of_not_ge hsmall) α.coe_nonneg
    have hbound : dist (f x) (f y) ≤ 2 * (C : ℝ) := by
      calc
        _ ≤ ‖f x‖ + ‖f y‖ := dist_le_norm_add_norm _ _
        _ ≤ (C : ℝ) + (C : ℝ) := add_le_add (hb x) (hb y)
        _ = _ := by ring
    exact hbound.trans (le_mul_of_one_le_right (by positivity) hp)


/-- The actual article-coordinate boundary tangent is uniformly Holder of
every exponent at most one. The bound combines its uniform Lipschitz estimate
with the uniform speed bound from the article-coordinate C1 error; the radius
is the same unique actual graph-sphere root in both estimates. -/
theorem saddleRescaledSphereLevel_global_article_boundary_tangent_holder
    (α : NNReal) (hα : α ≤ 1) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ y : ℂ, ‖y‖ = 1 →
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          (∀ t : ℝ, radius (t + 2 * Real.pi) = radius t) ∧
          ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
          (∀ t : ℝ,
            saddleRescaledBoundaryArticleCoordinate ε radius y
                (t + 2 * Real.pi) =
              saddleRescaledBoundaryArticleCoordinate ε radius y t) ∧
          (∀ t : ℝ,
            radius t ∈ Ioo (1 / 2) (3 / 2) ∧
              ε • (radius t • saddleUnitCircleDirection y t) ∈
                saddleHorizontalChart.target ∧
              ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
                  saddleGraphHeight
                    (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 ∧
              (1 / 2 : ℝ) ≤
                ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ∧
              ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) t‖ ≤ 2) ∧
          HolderWith (4 : NNReal) α
            (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) := by
  obtain ⟨εC2, hεC2, hC2⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_tangent_lipschitz
  obtain ⟨Kfirst, hKfirst, εfirst, hεfirst, hfirst⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_first_derivative_estimate
  obtain ⟨εroot, hεroot, hroot⟩ :=
    saddleRescaledSphereLevel_existsUnique_radial_root
  let ε₀ : ℝ := min εC2 (min εfirst (min εroot (1 / (Kfirst + 1))))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hεC2 (lt_min hεfirst (lt_min hεroot (by positivity)))
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  have hεC2' : ε < εC2 := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεfirst' : ε < εfirst := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεroot' : ε < εroot := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hεK : ε < 1 / (Kfirst + 1) := lt_of_lt_of_le hεsmall
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (min_le_right _ _)))
  obtain ⟨radius, hradius, hperiod, harticle, harticlePeriod, hspec, hlip⟩ :=
    hC2 ε hε hεC2' y hy
  obtain ⟨radius₁, hradius₁, hperiod₁, harticle₁, harticlePeriod₁, hspec₁⟩ :=
    hfirst ε hε hεfirst' y hy
  have hrootRadius : radius₁ = radius := by
    funext t
    have hγnorm : ‖saddleUnitCircleDirection y t‖ = 1 :=
      saddleUnitCircleDirection_norm hy t
    obtain ⟨r₀, _hr₀, hunique⟩ := hroot ε hε hεroot'
      (saddleUnitCircleDirection y t) hγnorm
    have hrootC2 :
        radius t ∈ Ioo (1 / 2) (3 / 2) ∧
          ε • (radius t • saddleUnitCircleDirection y t) ∈
            saddleHorizontalChart.target ∧
          ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
            saddleGraphHeight
              (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 := by
      exact ⟨(hspec t).1, (hspec t).2.1, (hspec t).2.2.1⟩
    have hrootC1 :
        radius₁ t ∈ Ioo (1 / 2) (3 / 2) ∧
          ε • (radius₁ t • saddleUnitCircleDirection y t) ∈
            saddleHorizontalChart.target ∧
          ‖ε • (radius₁ t • saddleUnitCircleDirection y t)‖ ^ 2 +
            saddleGraphHeight
              (ε • (radius₁ t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 := by
      exact ⟨(hspec₁ t).1, (hspec₁ t).2.1, (hspec₁ t).2.2.1⟩
    exact (hunique (radius₁ t) hrootC1).trans
      (hunique (radius t) hrootC2).symm
  have harticleEq :
      saddleRescaledBoundaryArticleCoordinate ε radius₁ y =
        saddleRescaledBoundaryArticleCoordinate ε radius y := by
    funext t
    simp [saddleRescaledBoundaryArticleCoordinate, hrootRadius]
  have harticleDerivEq :
      deriv (saddleRescaledBoundaryArticleCoordinate ε radius₁ y) =
        deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) :=
    congrArg deriv harticleEq
  have hden : 1 < Kfirst + 1 := by linarith [hKfirst]
  have hεltone : ε < 1 := by
    have hfrac : 1 / (Kfirst + 1) < 1 := (div_lt_one (by positivity)).2 hden
    exact lt_trans hεK hfrac
  have hεsq : ε ^ 2 ≤ ε := by
    nlinarith [mul_nonneg hε.le (by linarith : 0 ≤ 1 - ε)]
  have hmul : Kfirst * ε < Kfirst * (1 / (Kfirst + 1)) :=
    mul_lt_mul_of_pos_left hεK hKfirst
  have hratio : Kfirst * (1 / (Kfirst + 1)) < 1 := by
    have hdiv : Kfirst / (Kfirst + 1) < 1 :=
      (div_lt_one (by positivity)).2 (by linarith)
    calc
      Kfirst * (1 / (Kfirst + 1)) = Kfirst / (Kfirst + 1) := by ring
      _ < 1 := hdiv
  have hKε : Kfirst * ε < 1 := lt_trans hmul hratio
  have hKεsq : Kfirst * ε ^ 2 ≤ 1 := by
    calc
      Kfirst * ε ^ 2 ≤ Kfirst * ε := mul_le_mul_of_nonneg_left hεsq hKfirst.le
      _ ≤ 1 := hKε.le
  have hholder : HolderWith (2 * (2 : NNReal)) α
      (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) := by
    apply saddleBoundary_lipschitz_bounded_holderWith
      (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) 2 hlip
    · intro t
      have herr := (hspec₁ t).2.2.2
      rw [harticleDerivEq] at herr
      have hcircle : ‖deriv (saddleUnitCircleDirection y) t‖ = 1 :=
        saddleUnitCircleDirection_fderiv_one_norm hy t
      calc
        ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ≤
            ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t -
              deriv (saddleUnitCircleDirection y) t‖ +
            ‖deriv (saddleUnitCircleDirection y) t‖ := by
          calc
            _ = ‖(deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t -
                  deriv (saddleUnitCircleDirection y) t) +
                  deriv (saddleUnitCircleDirection y) t‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
        _ ≤ 2 := by nlinarith [herr, hcircle, hKεsq]
    · exact hα
  have hcoeff : (2 : NNReal) * 2 = 4 := by norm_num
  rw [hcoeff] at hholder
  exact ⟨radius, hradius, hperiod, harticle, harticlePeriod, hspec, hholder⟩


end SteklovLean.Costa


