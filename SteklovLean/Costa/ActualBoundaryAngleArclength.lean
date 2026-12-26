module

public import Mathlib.Analysis.ODE.ExistUnique
public import SteklovLean.Costa.ActualGTRobinPhysicalCurve
public import SteklovLean.Costa.ArticleRobinBoundaryCoverage

@[expose] public section

set_option linter.style.haveILetI false

/-! Exact first-arclength-derivative transfer for the actual Costa
boundary-angle error. -/

noncomputable section
namespace SteklovLean.Costa

open Filter Metric Set
open scoped ContDiff Manifold Topology RealInnerProductSpace


/-- Chords of the article's unit-circle parameter control the shorter angular
separation. This is the quantitative circle estimate used to compare the
rescaled Costa curve with the inherited flat-torus metric. -/
theorem saddleUnitCircleDirection_chord_lower
    (y : ℂ) (hy : ‖y‖ = 1) {s t : ℝ} (hst : |s - t| ≤ Real.pi) :
    (2 / Real.pi) * |s - t| ≤
      ‖saddleUnitCircleDirection y s - saddleUnitCircleDirection y t‖ := by
  have hdir (x : ℝ) : saddleUnitCircleDirection y x = Complex.exp (x * Complex.I) * y := by
    simp [saddleUnitCircleDirection, Complex.real_smul, Complex.exp_mul_I]
    ring
  have hexp : Complex.exp (s * Complex.I) =
      Complex.exp (t * Complex.I) * Complex.exp ((s - t) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hfactor : Complex.exp (s * Complex.I) - Complex.exp (t * Complex.I) =
      Complex.exp (t * Complex.I) *
        (Complex.exp ((s - t) * Complex.I) - 1) := by
    rw [hexp]
    ring
  have hchord :
      ‖saddleUnitCircleDirection y s - saddleUnitCircleDirection y t‖ =
        2 * |Real.sin ((s - t) / 2)| := by
    have hcast : ((s - t : ℝ) : ℂ) = (s : ℂ) - (t : ℂ) := by push_cast; ring
    rw [hdir s, hdir t]
    have hmul : (Complex.exp (s * Complex.I) - Complex.exp (t * Complex.I)) * y =
        (Complex.exp (t * Complex.I) *
          (Complex.exp ((s - t) * Complex.I) - 1)) * y := by rw [hfactor]
    rw [show Complex.exp (s * Complex.I) * y -
        Complex.exp (t * Complex.I) * y =
          (Complex.exp (s * Complex.I) - Complex.exp (t * Complex.I)) * y by ring,
      hmul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hy,
      show (s - t) * Complex.I = Complex.I * (s - t) by ring,
      ← hcast, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hhalf : |(s - t) / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (div_le_div_of_nonneg_right hst (by norm_num : (0 : ℝ) ≤ 2))
  have hjordan := Real.mul_abs_le_abs_sin hhalf
  rw [hchord]
  have hscale := mul_le_mul_of_nonneg_left hjordan (by norm_num : (0 : ℝ) ≤ 2)
  have hconst : 2 * ((2 / Real.pi) * (|s - t| / 2)) =
      (2 / Real.pi) * |s - t| := by ring
  have hsin : 2 * ((2 / Real.pi) * (|(s - t) / 2|)) =
      (2 / Real.pi) * |s - t| := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact hconst
  nlinarith [hscale, hsin]

lemma holder_perturbation_chord_lower
    {f : ℝ → ℂ} {K ε : ℝ}
    (hK : 0 ≤ K)
    (hf : ContDiff ℝ 1 f)
    (hderiv : ∀ x, ‖deriv f x - deriv (saddleUnitCircleDirection (1 : ℂ)) x‖ ≤ K * ε ^ 2)
    (hsmall : K * ε ^ 2 ≤ 1 / Real.pi)
    {s t : ℝ} (hst : |s - t| ≤ Real.pi) :
    (1 / Real.pi) * |s - t| ≤ ‖f s - f t‖ := by
  let g : ℝ → ℂ := saddleUnitCircleDirection (1 : ℂ)
  let e : ℝ → ℂ := fun x => f x - g x
  have hg : ContDiff ℝ 1 g := by
    change ContDiff ℝ 1 (fun t : ℝ =>
      Real.cos t • (1 : ℂ) + Real.sin t • ((Complex.I : ℂ) • (1 : ℂ)))
    fun_prop
  have he : ContDiff ℝ 1 e := hf.sub hg
  have hederiv (x : ℝ) : deriv e x = deriv f x - deriv g x := by
    exact deriv_sub (hf.differentiable (by norm_num) x)
      (hg.differentiable (by norm_num) x)
  have hcoef : 0 ≤ K * ε ^ 2 := mul_nonneg hK (sq_nonneg ε)
  have hebound (x : ℝ) : ‖deriv e x‖ ≤ K * ε ^ 2 := by
    rw [hederiv]
    exact hderiv x
  have hediff : Differentiable ℝ e := he.differentiable (by norm_num)
  have hfdnorm (x : ℝ) : ‖fderiv ℝ e x‖ ≤ K * ε ^ 2 := by
    rw [← norm_deriv_eq_norm_fderiv]
    exact hebound x
  let C : NNReal := ⟨K * ε ^ 2, hcoef⟩
  have hLip : LipschitzWith C e :=
    lipschitzWith_of_nnnorm_fderiv_le hediff (fun x => by
      change ‖fderiv ℝ e x‖₊ ≤ C
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      change ‖fderiv ℝ e x‖ ≤ (C : ℝ)
      rw [show (C : ℝ) = K * ε ^ 2 by rfl]
      exact hfdnorm x)
  have herr : ‖e s - e t‖ ≤ (K * ε ^ 2) * |s - t| := by
    have h := hLip.norm_sub_le s t
    change ‖e s - e t‖ ≤ (C : ℝ) * dist s t at h
    rw [Real.dist_eq, show (C : ℝ) = K * ε ^ 2 by rfl] at h
    simpa [e, mul_comm] using h
  have hcircle := saddleUnitCircleDirection_chord_lower (1 : ℂ) (by norm_num) hst
  have hsplit :
      ‖saddleUnitCircleDirection (1 : ℂ) s -
          saddleUnitCircleDirection (1 : ℂ) t‖ ≤
        ‖f s - f t‖ + ‖e s - e t‖ := by
    have hrewrite : saddleUnitCircleDirection (1 : ℂ) s -
        saddleUnitCircleDirection (1 : ℂ) t =
          (f s - f t) - (e s - e t) := by
      simp [e, g]
      abel
    rw [hrewrite]
    exact norm_sub_le _ _
  have hparam : 0 ≤ |s - t| := abs_nonneg _
  have herror : ‖e s - e t‖ ≤ (1 / Real.pi) * |s - t| := by
    calc
      _ ≤ (K * ε ^ 2) * |s - t| := herr
      _ ≤ (1 / Real.pi) * |s - t| :=
        mul_le_mul_of_nonneg_right hsmall hparam
  have hmain : (1 / Real.pi) * |s - t| ≤
      ‖saddleUnitCircleDirection (1 : ℂ) s -
        saddleUnitCircleDirection (1 : ℂ) t‖ - ‖e s - e t‖ := by
    calc
      (1 / Real.pi) * |s - t| =
          (2 / Real.pi) * |s - t| - (1 / Real.pi) * |s - t| := by ring
      _ ≤ _ := sub_le_sub hcircle herror
  linarith [hsplit, hmain]

set_option maxHeartbeats 5000000 in
/-- The actual global article curve has a quantitative lower chord bound in
the inherited flat quotient metric. The proof combines its `O(epsilon^2)`
derivative error from the unit circle with the exact local isometry of the
torus covering on the actual small-hole lift. -/
theorem costaPhysicalHoleBoundary_article_curve_quotient_distance_lower_bound
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
        (∀ t : ℝ, radius (t + 2 * Real.pi) = radius t) ∧
        (∀ t : ℝ,
          radius t ∈ Ioo (1 / 2) (3 / 2) ∧
            ε • (radius t • saddleUnitCircleDirection (1 : ℂ) t) ∈
              saddleHorizontalChart.target ∧
            ‖ε • (radius t • saddleUnitCircleDirection (1 : ℂ) t)‖ ^ 2 +
              saddleGraphHeight
                (ε • (radius t • saddleUnitCircleDirection (1 : ℂ) t)) ^ 2 = ε ^ 2) ∧
        ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius 1) ∧
        (∀ t : ℝ,
          saddleRescaledBoundaryArticleCoordinate ε radius 1
            (t + 2 * Real.pi) =
          saddleRescaledBoundaryArticleCoordinate ε radius 1 t) ∧
        ∃ hfront : ∀ t : ℝ,
          costaTorusProjection
            (omega + ((ε / Real.pi : ℝ) : ℂ) *
              saddleRescaledBoundaryArticleCoordinate ε radius 1 t) ∈
            frontier (costaPhysicalHoleDomain ε),
          (∀ q : CostaParameterTorus,
            q ∈ frontier (costaPhysicalHoleDomain ε) →
              ∃ t ∈ Icc 0 (2 * Real.pi),
                q = costaTorusProjection
                  (omega + ((ε / Real.pi : ℝ) : ℂ) *
                    saddleRescaledBoundaryArticleCoordinate ε radius 1 t)) ∧
          ∀ s t : ℝ, |s - t| ≤ Real.pi →
            (ε / Real.pi ^ 2) * |s - t| ≤
              dist
                (costaPhysicalHoleFrontierCurve ε
                  (fun u => omega + ((ε / Real.pi : ℝ) : ℂ) *
                    saddleRescaledBoundaryArticleCoordinate ε radius 1 u) hfront s)
                (costaPhysicalHoleFrontierCurve ε
                  (fun u => omega + ((ε / Real.pi : ℝ) : ℂ) *
                    saddleRescaledBoundaryArticleCoordinate ε radius 1 u) hfront t) := by
  obtain ⟨εcurve, hεcurve, hglobal⟩ :=
    costaPhysicalHoleBoundary_global_article_curve_eq_implies_period hHM
  obtain ⟨K, hK, εfirst, hεfirst, hfirst⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_first_derivative_estimate
  obtain ⟨εroot, hεroot, hroot⟩ :=
    saddleRescaledSphereLevel_existsUnique_radial_root
  let ε₀ := min εcurve
    (min εfirst (min εroot (1 / (K * Real.pi + 1))))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    positivity
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall
  have hεcurve' : ε < εcurve := hεsmall.trans_le (by
    dsimp [ε₀]
    exact min_le_left _ _)
  have hεfirst' : ε < εfirst := hεsmall.trans_le (by
    dsimp [ε₀]
    exact le_trans (min_le_right _ _) (min_le_left _ _))
  have hεroot' : ε < εroot := hεsmall.trans_le (by
    dsimp [ε₀]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hεcap : ε < 1 / (K * Real.pi + 1) := hεsmall.trans_le (by
    dsimp [ε₀]
    exact le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hden : 0 < K * Real.pi + 1 := by positivity
  have hεltone : ε < 1 := by
    exact lt_trans hεcap ((div_lt_one hden).2 (by nlinarith [mul_pos hK Real.pi_pos]))
  have hεsq : ε ^ 2 ≤ ε := by
    nlinarith [mul_nonneg hε.le (show 0 ≤ 1 - ε by linarith)]
  have hKε : K * ε < K / (K * Real.pi + 1) := by
    calc
      K * ε < K * (1 / (K * Real.pi + 1)) :=
        mul_lt_mul_of_pos_left hεcap hK
      _ = K / (K * Real.pi + 1) := by ring
  have hKdiv : K / (K * Real.pi + 1) < 1 / Real.pi := by
    apply (div_lt_div_iff₀ hden Real.pi_pos).2
    nlinarith [hK]
  have hcoefficient : K * ε ^ 2 ≤ 1 / Real.pi := le_of_lt (by
    calc
      K * ε ^ 2 ≤ K * ε := mul_le_mul_of_nonneg_left hεsq hK.le
      _ < K / (K * Real.pi + 1) := hKε
      _ < 1 / Real.pi := hKdiv)
  obtain ⟨radius, hradius, hperiod, hspec, harticleSmooth,
      harticlePeriod, _hposition, hfront, hcoverage, hball, _hinjective⟩ :=
    hglobal ε hε hεcurve'
  obtain ⟨radiusF, _hradiusF, _hperiodF, harticleSmoothF,
      _harticlePeriodF, hspecF⟩ := hfirst ε hε hεfirst'
        (1 : ℂ) (by norm_num)
  have hradiusEq (t : ℝ) : radiusF t = radius t := by
    obtain ⟨_r₀, _hr₀, hunique⟩ := hroot ε hε hεroot'
      (saddleUnitCircleDirection (1 : ℂ) t)
      (saddleUnitCircleDirection_norm (by norm_num) t)
    have hspecG := hspec t
    have hspecJ := hspecF t
    exact (hunique (radiusF t)
      ⟨hspecJ.1, hspecJ.2.1, hspecJ.2.2.1⟩).trans
        (hunique (radius t) hspecG).symm
  have harticleEq :
      saddleRescaledBoundaryArticleCoordinate ε radiusF (1 : ℂ) =
        saddleRescaledBoundaryArticleCoordinate ε radius (1 : ℂ) := by
    funext t
    simp only [saddleRescaledBoundaryArticleCoordinate]
    rw [hradiusEq t]
  have harticleSmooth' :
      ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius (1 : ℂ)) := by
    rw [← harticleEq]
    exact harticleSmoothF
  let article := saddleRescaledBoundaryArticleCoordinate ε radius (1 : ℂ)
  have hderiv (t : ℝ) :
      ‖deriv article t - deriv (saddleUnitCircleDirection (1 : ℂ)) t‖ ≤
        K * ε ^ 2 := by
    change ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius (1 : ℂ)) t -
      deriv (saddleUnitCircleDirection (1 : ℂ)) t‖ ≤ K * ε ^ 2
    rw [← harticleEq]
    exact (hspecF t).2.2.2
  let z : ℝ → ℂ := fun t => omega + ((ε / Real.pi : ℝ) : ℂ) * article t
  have hball' (t : ℝ) : z t ∈ Metric.ball omega (1 / 4 : ℝ) := by
    simpa [z, article] using hball t
  have hfront' (t : ℝ) : costaTorusProjection (z t) ∈
      frontier (costaPhysicalHoleDomain ε) := by
    simpa [z, article] using hfront t
  let q : ℝ → CostaPhysicalHoleBoundary ε :=
    costaPhysicalHoleFrontierCurve ε z hfront'
  refine ⟨radius, hradius, hperiod, hspec, ?_, ?_, ?_⟩
  · exact harticleSmooth'
  · exact harticlePeriod
  · refine ⟨hfront', ?_, ?_⟩
    · intro p hp
      simpa [article] using hcoverage p hp
    · intro s t hst
      have hcurveC1 : ContDiff ℝ 1 article := harticleSmooth'.of_le (by norm_num)
      have hchord := holder_perturbation_chord_lower hK.le hcurveC1 hderiv
        hcoefficient hst
      have hliftDistance : dist (z s) (z t) =
          (ε / Real.pi) * ‖article s - article t‖ := by
        have hz : z s - z t = ((ε / Real.pi : ℝ) : ℂ) * (article s - article t) := by
          dsimp [z]
          ring
        rw [dist_eq_norm, hz, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos hε Real.pi_pos)]
      have htorusDistance : dist (costaTorusProjection (z s))
          (costaTorusProjection (z t)) = dist (z s) (z t) :=
        costaTorusProjection_dist_eq_on_quarter_ball omega (hball' s) (hball' t)
      have hscale : 0 ≤ ε / Real.pi := div_nonneg hε.le Real.pi_pos.le
      change (ε / Real.pi ^ 2) * |s - t| ≤ dist (q s) (q t)
      rw [show dist (q s) (q t) =
        dist (costaTorusProjection (z s)) (costaTorusProjection (z t)) by rfl,
        htorusDistance, hliftDistance]
      calc
        (ε / Real.pi ^ 2) * |s - t| =
            (ε / Real.pi) * ((1 / Real.pi) * |s - t|) := by ring
        _ ≤ (ε / Real.pi) * ‖article s - article t‖ :=
          mul_le_mul_of_nonneg_left hchord hscale


end SteklovLean.Costa
