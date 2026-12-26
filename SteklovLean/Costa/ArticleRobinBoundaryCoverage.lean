module

public import SteklovLean.Costa.ActualGTBoundaryArticleParameter
public import SteklovLean.Costa.SaddleBoundaryArticleOutwardAdapter

@[expose] public section

set_option linter.style.haveILetI false

/-! Put every actual point of the small physical-hole frontier on one fixed
global article-coordinate curve.  The proof retains the smooth periodic
radial profile and uses uniqueness of the actual graph-sphere root to pass
from the pointwise direction chosen by the coverage theorem to the fixed
unit-circle parameter. -/

noncomputable section
namespace SteklovLean.Costa

open Set
open scoped Topology ContDiff

lemma costaCircleDirection_one_arg (y : ℂ) (hy : ‖y‖ = 1) :
    saddleUnitCircleDirection (1 : ℂ) (Complex.arg y) = y := by
  have h := Complex.norm_mul_cos_add_sin_mul_I y
  have h' : (Complex.cos (Complex.arg y) +
      Complex.sin (Complex.arg y) * Complex.I : ℂ) = y := by
    simpa only [hy, Complex.ofReal_one, one_mul] using h
  simpa [saddleUnitCircleDirection, Complex.real_smul] using h'

/-- For every sufficiently small actual Costa hole, one smooth periodic
radial graph profile in the article conformal coordinate reaches every point
of the physical frontier.  The selected parameter lies in a single period.
The radial level, chart inverse, and actual sphere norm are retained in the
statement; this is coverage, not a proof that the curve is one-to-one
modulo its period or a change-of-variables theorem for boundary integrals. -/
theorem costaPhysicalHoleBoundary_exists_single_global_article_curve
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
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
        (∀ t : ℝ,
          omega + ((ε / Real.pi : ℝ) : ℂ) *
              saddleRescaledBoundaryArticleCoordinate ε radius 1 t =
            saddleHorizontalChart.symm
              (ε • (radius t • saddleUnitCircleDirection (1 : ℂ) t)) ∧
              ‖WithLp.toLp 2 (saddleParametrization
              (omega + ((ε / Real.pi : ℝ) : ℂ) *
                saddleRescaledBoundaryArticleCoordinate ε radius 1 t))‖ ^ 2 = ε ^ 2) ∧
        (∀ t : ℝ,
          costaTorusProjection
            (omega + ((ε / Real.pi : ℝ) : ℂ) *
              saddleRescaledBoundaryArticleCoordinate ε radius 1 t) ∈
            frontier (costaPhysicalHoleDomain ε)) ∧
        ∀ q : CostaParameterTorus,
          q ∈ frontier (costaPhysicalHoleDomain ε) →
          ∃ t ∈ Icc 0 (2 * Real.pi),
            q = costaTorusProjection
              (omega + ((ε / Real.pi : ℝ) : ℂ) *
                saddleRescaledBoundaryArticleCoordinate ε radius 1 t) := by
  obtain ⟨εcover, hεcover, hcover⟩ :=
    costaPhysicalHoleBoundary_exists_global_article_parameter hHM
  obtain ⟨εroot, hεroot, hroots⟩ :=
    saddleRescaledSphereLevel_existsUnique_radial_root
  obtain ⟨εparam, hεparam, hparams⟩ :=
    saddleRescaledSphereLevel_exists_global_smooth_article_boundary_parameter
  obtain ⟨εfront, hεfront, hfrontCurves⟩ :=
    costaPhysicalHoleBoundary_article_level_derivative_negative hHM
  let ε₀ := min εcover (min εroot (min εparam εfront))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hεcover (lt_min hεroot (lt_min hεparam hεfront))
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall
  have hεcover' : ε < εcover := hεsmall.trans_le (min_le_left _ _)
  have hεroot' : ε < εroot := hεsmall.trans_le
    (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεparam' : ε < εparam := hεsmall.trans_le
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hεfront' : ε < εfront := hεsmall.trans_le
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  obtain ⟨radius, hradius, hperiod, hlevel, hcoord, hcoordperiod, hlift⟩ :=
    hparams ε hε hεparam' (1 : ℂ) (by norm_num)
  obtain ⟨radiusOut, hradiusOut, hperiodOut, hlevelOut, hcoordOut, hspeedOut,
      hfrontOut⟩ := hfrontCurves ε hε hεfront' (1 : ℂ) (by norm_num)
  have hfront : ∀ s : ℝ,
      costaTorusProjection
        (omega + ((ε / Real.pi : ℝ) : ℂ) *
          saddleRescaledBoundaryArticleCoordinate ε radius 1 s) ∈
        frontier (costaPhysicalHoleDomain ε) := by
    intro s
    obtain ⟨rstar, _, hrootUnique⟩ := hroots ε hε hεroot'
      (saddleUnitCircleDirection (1 : ℂ) s)
      (saddleUnitCircleDirection_norm (by norm_num) s)
    have hsameRadius : radiusOut s = radius s :=
      (hrootUnique (radiusOut s) (hlevelOut s)).trans
        (hrootUnique (radius s) (hlevel s)).symm
    obtain ⟨q, hq, _hnormal, _hderivative⟩ := hfrontOut s
    have hcurveEq :
        omega + ((ε / Real.pi : ℝ) : ℂ) *
            saddleRescaledBoundaryArticleCoordinate ε radius 1 s =
          omega + ((ε / Real.pi : ℝ) : ℂ) *
            saddleRescaledBoundaryArticleCoordinate ε radiusOut 1 s := by
      congr 1
      simp [saddleRescaledBoundaryArticleCoordinate, hsameRadius]
    rw [hcurveEq, ← hq]
    exact q.property
  refine ⟨radius, hradius, hperiod, hlevel, hcoord, hcoordperiod, hlift, hfront, ?_⟩
  intro q hq
  obtain ⟨y, hy, radiusY, hradiusY, hlevelY, hqY⟩ :=
    hcover ε hε hεcover' q hq
  let θ := Complex.arg y
  let t : ℝ := if 0 ≤ θ then θ else θ + 2 * Real.pi
  have ht : t ∈ Icc 0 (2 * Real.pi) := by
    dsimp only [t]
    split_ifs with hθ
    · constructor
      · exact hθ
      · nlinarith [Complex.arg_le_pi y, Real.pi_pos]
    · have hθneg : θ < 0 := lt_of_not_ge hθ
      have hθlower : -Real.pi < θ := (Complex.arg_mem_Ioc y).1
      constructor <;> nlinarith [hθlower, hθneg, Real.pi_pos]
  have hdir : saddleUnitCircleDirection (1 : ℂ) θ = y :=
    costaCircleDirection_one_arg y hy
  obtain ⟨rstar, _, huniq⟩ := hroots ε hε hεroot' y hy
  have hfixedLevel :
      radius θ ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radius θ • y) ∈ saddleHorizontalChart.target ∧
          ‖ε • (radius θ • y)‖ ^ 2 +
            saddleGraphHeight (ε • (radius θ • y)) ^ 2 = ε ^ 2 := by
    simpa only [hdir] using hlevel θ
  have hdir0 : saddleUnitCircleDirection y 0 = y := by
    simp [saddleUnitCircleDirection]
  have hrootY : radiusY 0 ∈ Ioo (1 / 2) (3 / 2) ∧
      ε • (radiusY 0 • y) ∈ saddleHorizontalChart.target ∧
        ‖ε • (radiusY 0 • y)‖ ^ 2 +
          saddleGraphHeight (ε • (radiusY 0 • y)) ^ 2 = ε ^ 2 := by
    simpa only [hdir0] using hlevelY
  have hrootYEq : radiusY 0 = rstar := huniq (radiusY 0) hrootY
  have hrootFixedEq : radius θ = rstar := huniq (radius θ) hfixedLevel
  have hradiusEq : radiusY 0 = radius θ := hrootYEq.trans hrootFixedEq.symm
  have hcoordinate :
      saddleRescaledBoundaryArticleCoordinate ε radius 1 θ =
        saddleRescaledBoundaryArticleCoordinate ε radiusY y 0 := by
    simp [saddleRescaledBoundaryArticleCoordinate, hdir, hdir0, hradiusEq]
  have hshift :
      saddleRescaledBoundaryArticleCoordinate ε radius 1 t =
        saddleRescaledBoundaryArticleCoordinate ε radius 1 θ := by
    by_cases hθ : 0 ≤ θ
    · simp [t, hθ]
    · simp [t, hθ, hcoordperiod θ]
  refine ⟨t, ht, ?_⟩
  calc
    q = costaTorusProjection
        (omega + ((ε / Real.pi : ℝ) : ℂ) *
          saddleRescaledBoundaryArticleCoordinate ε radiusY y 0) := hqY
    _ = costaTorusProjection
        (omega + ((ε / Real.pi : ℝ) : ℂ) *
          saddleRescaledBoundaryArticleCoordinate ε radius 1 t) := by
      rw [← hcoordinate, ← hshift]

/-- Equality of two unit-circle directions is exactly equality of their
parameters modulo an integral number of turns. -/
lemma costaCircleDirection_one_eq_period {s t : ℝ}
    (h : saddleUnitCircleDirection (1 : ℂ) s =
      saddleUnitCircleDirection (1 : ℂ) t) :
    ∃ k : ℤ, s = t + (k : ℝ) * (2 * Real.pi) := by
  have hs : saddleUnitCircleDirection (1 : ℂ) s =
      Complex.exp ((s : ℂ) * Complex.I) := by
    simp [saddleUnitCircleDirection, Complex.exp_mul_I, Complex.real_smul]
  have ht : saddleUnitCircleDirection (1 : ℂ) t =
      Complex.exp ((t : ℂ) * Complex.I) := by
    simp [saddleUnitCircleDirection, Complex.exp_mul_I, Complex.real_smul]
  have hexp : Complex.exp ((s : ℂ) * Complex.I) =
      Complex.exp ((t : ℂ) * Complex.I) := by
    rw [← hs, ← ht]
    exact h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hk
  have hst : s = t + (k : ℝ) * (2 * Real.pi) := by
    simpa using him
  exact ⟨k, hst⟩

/-- The fixed global article curve has no repeated points except for its
`2π` period. The lift is kept in a genuine injectivity ball for the square
torus quotient, and the graph chart then reduces quotient equality to equality
of unit-circle directions. -/
theorem costaPhysicalHoleBoundary_global_article_curve_eq_implies_period
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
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
        (∀ t : ℝ,
          omega + ((ε / Real.pi : ℝ) : ℂ) *
              saddleRescaledBoundaryArticleCoordinate ε radius 1 t =
            saddleHorizontalChart.symm
              (ε • (radius t • saddleUnitCircleDirection (1 : ℂ) t)) ∧
              ‖WithLp.toLp 2 (saddleParametrization
                (omega + ((ε / Real.pi : ℝ) : ℂ) *
                  saddleRescaledBoundaryArticleCoordinate ε radius 1 t))‖ ^ 2 = ε ^ 2) ∧
        (∀ t : ℝ,
          costaTorusProjection
            (omega + ((ε / Real.pi : ℝ) : ℂ) *
              saddleRescaledBoundaryArticleCoordinate ε radius 1 t) ∈
            frontier (costaPhysicalHoleDomain ε)) ∧
        (∀ q : CostaParameterTorus,
          q ∈ frontier (costaPhysicalHoleDomain ε) →
          ∃ t ∈ Icc 0 (2 * Real.pi),
            q = costaTorusProjection
              (omega + ((ε / Real.pi : ℝ) : ℂ) *
                saddleRescaledBoundaryArticleCoordinate ε radius 1 t)) ∧
        (∀ t : ℝ,
          omega + ((ε / Real.pi : ℝ) : ℂ) *
              saddleRescaledBoundaryArticleCoordinate ε radius 1 t ∈
            Metric.ball omega (1 / 4 : ℝ)) ∧
        ∀ s t : ℝ,
          costaTorusProjection
            (omega + ((ε / Real.pi : ℝ) : ℂ) *
              saddleRescaledBoundaryArticleCoordinate ε radius 1 s) =
          costaTorusProjection
            (omega + ((ε / Real.pi : ℝ) : ℂ) *
              saddleRescaledBoundaryArticleCoordinate ε radius 1 t) →
          ∃ k : ℤ, s = t + (k : ℝ) * (2 * Real.pi) := by
  obtain ⟨εcover, hεcover, hcoverage⟩ :=
    costaPhysicalHoleBoundary_exists_single_global_article_curve hHM
  have hinverseContinuous : ContinuousAt
      (saddleHorizontalChart.symm : ℂ → ℂ) 0 :=
    saddleHorizontalChart.continuousAt_symm zero_mem_saddleHorizontalChart_target
  have htargetBall : Metric.ball omega (1 / 4 : ℝ) ∈
      𝓝 ((saddleHorizontalChart.symm : ℂ → ℂ) 0) := by
    rw [saddleHorizontalChart_symm_zero]
    exact Metric.ball_mem_nhds omega (by norm_num)
  have hinverseNear : ∀ᶠ x : ℂ in 𝓝 (0 : ℂ),
      saddleHorizontalChart.symm x ∈ Metric.ball omega (1 / 4 : ℝ) :=
    hinverseContinuous.eventually htargetBall
  obtain ⟨δ, hδ, hδinverse⟩ := Metric.eventually_nhds_iff.mp hinverseNear
  let ε₀ := min εcover (δ / 2)
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hεcover (by positivity)
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall
  have hεcover' : ε < εcover := hεsmall.trans_le (min_le_left _ _)
  have hεδ : ε < δ / 2 := hεsmall.trans_le (min_le_right _ _)
  obtain ⟨radius, hradius, hperiod, hlevel, hcoord, hcoordperiod,
      hlift, hfront, hcoverage'⟩ := hcoverage ε hε hεcover'
  let z : ℝ → ℂ := fun t => omega + ((ε / Real.pi : ℝ) : ℂ) *
    saddleRescaledBoundaryArticleCoordinate ε radius 1 t
  have hzball : ∀ t : ℝ, z t ∈ Metric.ball omega (1 / 4 : ℝ) := by
    intro t
    have hrpos : 0 < radius t := lt_trans (by norm_num) (hlevel t).1.1
    have hrupper : radius t < 3 / 2 := (hlevel t).1.2
    have hdirection : ‖saddleUnitCircleDirection (1 : ℂ) t‖ = 1 :=
      saddleUnitCircleDirection_norm (by norm_num) t
    have hargNorm :
        ‖ε • (radius t • saddleUnitCircleDirection (1 : ℂ) t)‖ =
          ε * radius t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε,
        norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, hdirection]
      ring
    have hargSmall :
        ‖ε • (radius t • saddleUnitCircleDirection (1 : ℂ) t)‖ < δ := by
      rw [hargNorm]
      calc
        ε * radius t < (δ / 2) * radius t :=
          mul_lt_mul_of_pos_right hεδ hrpos
        _ < (δ / 2) * (3 / 2) :=
          mul_lt_mul_of_pos_left hrupper (by positivity)
        _ < δ := by nlinarith [hδ]
    have hnear := hδinverse
      (y := ε • (radius t • saddleUnitCircleDirection (1 : ℂ) t))
      (by simpa [Metric.mem_ball, dist_zero_right] using hargSmall)
    change (omega + ((ε / Real.pi : ℝ) : ℂ) *
      saddleRescaledBoundaryArticleCoordinate ε radius 1 t) ∈
        Metric.ball omega (1 / 4 : ℝ)
    rw [(hlift t).1]
    exact hnear
  refine ⟨radius, hradius, hperiod, hlevel, hcoord, hcoordperiod,
    hlift, hfront, hcoverage', hzball, ?_⟩
  intro s t hproj
  have hzEq := costaTorusProjection_injOn_quarter_ball omega
    (hzball s) (hzball t) hproj
  have hchartEq := congrArg saddleHorizontalChart hzEq
  have hscaled :
      ε • (radius s • saddleUnitCircleDirection (1 : ℂ) s) =
        ε • (radius t • saddleUnitCircleDirection (1 : ℂ) t) := by
    change saddleHorizontalChart (z s) = saddleHorizontalChart (z t) at hchartEq
    dsimp only [z] at hchartEq
    rw [(hlift s).1, (hlift t).1,
      saddleHorizontalChart.right_inv (hlevel s).2.1,
      saddleHorizontalChart.right_inv (hlevel t).2.1] at hchartEq
    exact hchartEq
  have hradialDir : radius s • saddleUnitCircleDirection (1 : ℂ) s =
      radius t • saddleUnitCircleDirection (1 : ℂ) t :=
    (smul_right_injective ℂ (r := ε) (ne_of_gt hε)) hscaled
  have hspos : 0 < radius s := lt_trans (by norm_num) (hlevel s).1.1
  have htpos : 0 < radius t := lt_trans (by norm_num) (hlevel t).1.1
  have hdirNormS : ‖saddleUnitCircleDirection (1 : ℂ) s‖ = 1 :=
    saddleUnitCircleDirection_norm (by norm_num) s
  have hdirNormT : ‖saddleUnitCircleDirection (1 : ℂ) t‖ = 1 :=
    saddleUnitCircleDirection_norm (by norm_num) t
  have hnorm := congrArg norm hradialDir
  have hnormS : ‖radius s • saddleUnitCircleDirection (1 : ℂ) s‖ = radius s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hspos, hdirNormS]
    ring
  have hnormT : ‖radius t • saddleUnitCircleDirection (1 : ℂ) t‖ = radius t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos, hdirNormT]
    ring
  have hradiusEq : radius s = radius t := by
    rw [hnormS, hnormT] at hnorm
    exact hnorm
  have hdirections :
      saddleUnitCircleDirection (1 : ℂ) s =
        saddleUnitCircleDirection (1 : ℂ) t := by
    rw [hradiusEq] at hradialDir
    exact (smul_right_injective ℂ (r := radius t) (ne_of_gt htpos)) hradialDir
  exact costaCircleDirection_one_eq_period hdirections


/-- The actual small Costa hole boundary is homeomorphic to the additive
circle of angular parameters. The homeomorphism is induced by the global
article curve, and its evaluation on one period agrees with the actual
physical-boundary subtype. -/
theorem costaPhysicalHoleBoundary_global_article_circle_homeomorph
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
        (∀ t : ℝ, radius (t + 2 * Real.pi) = radius t) ∧
        (∀ t : ℝ,
          costaTorusProjection
            (omega + ((ε / Real.pi : ℝ) : ℂ) *
              saddleRescaledBoundaryArticleCoordinate ε radius 1 t) ∈
            frontier (costaPhysicalHoleDomain ε)) ∧
        ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius 1) ∧
        (∀ t : ℝ,
          saddleRescaledBoundaryArticleCoordinate ε radius 1
            (t + 2 * Real.pi) =
          saddleRescaledBoundaryArticleCoordinate ε radius 1 t) ∧
        ∃ e : AddCircle (2 * Real.pi) ≃ₜ CostaPhysicalHoleBoundary ε,
          ∀ t : ℝ, t ∈ Ico 0 (2 * Real.pi) →
            (e (t : AddCircle (2 * Real.pi))).val =
              costaTorusProjection
                (omega + ((ε / Real.pi : ℝ) : ℂ) *
                  saddleRescaledBoundaryArticleCoordinate ε radius 1 t) := by
  obtain ⟨εunique, hεunique, hunique⟩ :=
    costaPhysicalHoleBoundary_global_article_curve_eq_implies_period hHM
  refine ⟨εunique, hεunique, ?_⟩
  intro ε hε hεsmall
  obtain ⟨radius, hradius, hperiod, hlevel, hcoord, hcoordperiod,
      hlift, hfront, hcoverage, _hzball, hcurveUnique⟩ := hunique ε hε hεsmall
  let p : ℝ := 2 * Real.pi
  letI : Fact (0 < p) := ⟨by dsimp [p]; positivity⟩
  let z : ℝ → ℂ := fun t => omega + ((ε / Real.pi : ℝ) : ℂ) *
    saddleRescaledBoundaryArticleCoordinate ε radius 1 t
  let γ : ℝ → CostaPhysicalHoleBoundary ε :=
    fun t => ⟨costaTorusProjection (z t), hfront t⟩
  have hzcont : Continuous z := by
    dsimp [z]
    exact continuous_const.add (continuous_const.mul hcoord.continuous)
  have hγcont : Continuous γ := by
    dsimp [γ]
    exact (isCoveringMap_costaTorusProjection.continuous.comp hzcont).subtype_mk hfront
  have hγperiod : ∀ t : ℝ, γ (t + p) = γ t := by
    intro t
    apply Subtype.ext
    change costaTorusProjection (z (t + p)) = costaTorusProjection (z t)
    dsimp [z, p]
    rw [hcoordperiod t]
  let F : AddCircle p → CostaPhysicalHoleBoundary ε := AddCircle.liftIco p 0 γ
  have hFcont : Continuous F := by
    dsimp [F]
    apply AddCircle.liftIco_zero_continuous
    · simpa [p] using (hγperiod 0).symm
    · exact hγcont.continuousOn
  have hFsurj : Function.Surjective F := by
    intro q
    obtain ⟨t, ht, hqt⟩ := hcoverage q.val q.property
    by_cases htp : t < p
    · have htIco : t ∈ Ico 0 p := ⟨ht.1, htp⟩
      have htLift : t ∈ Ico 0 (0 + p) := by simpa [p] using htIco
      refine ⟨(t : AddCircle p), ?_⟩
      change AddCircle.liftIco p 0 γ (t : AddCircle p) = q
      rw [AddCircle.liftIco_coe_apply (a := 0) (x := t) htLift]
      apply Subtype.ext
      change costaTorusProjection (z t) = q.val
      exact hqt.symm
    · have htpEq : t = p := le_antisymm ht.2 (le_of_not_gt htp)
      have hγperiod0 : γ 0 = γ p := by
        simpa [p] using (hγperiod 0).symm
      have hqγ : q = γ p := by
        apply Subtype.ext
        simpa [γ, z, htpEq] using hqt
      refine ⟨0, ?_⟩
      have hFzero : F (0 : AddCircle p) = γ 0 := by
        change AddCircle.liftIco p 0 γ (0 : AddCircle p) = γ 0
        have hp : 0 < p := Fact.out
        exact AddCircle.liftIco_coe_apply (a := 0) (x := 0) (by
          change 0 ∈ Ico 0 (0 + p)
          exact ⟨le_rfl, by simpa using hp⟩)
      calc
        F (0 : AddCircle p) = γ 0 := hFzero
        _ = γ p := hγperiod0
        _ = q := hqγ.symm
  have hFinj : Function.Injective F := by
    intro a b hab
    let x : ℝ := (AddCircle.equivIco p 0 a).val
    let y : ℝ := (AddCircle.equivIco p 0 b).val
    have hx : x ∈ Ico 0 (0 + p) := (AddCircle.equivIco p 0 a).property
    have hy : y ∈ Ico 0 (0 + p) := (AddCircle.equivIco p 0 b).property
    have hcoeA : (x : AddCircle p) = a := AddCircle.coe_equivIco
    have hcoeB : (y : AddCircle p) = b := AddCircle.coe_equivIco
    have hFx : F (x : AddCircle p) = γ x := by
      change AddCircle.liftIco p 0 γ (x : AddCircle p) = γ x
      exact AddCircle.liftIco_coe_apply (a := 0) (x := x) hx
    have hFy : F (y : AddCircle p) = γ y := by
      change AddCircle.liftIco p 0 γ (y : AddCircle p) = γ y
      exact AddCircle.liftIco_coe_apply (a := 0) (x := y) hy
    have hγxy : γ x = γ y := by
      have hrep : F (x : AddCircle p) = F (y : AddCircle p) := by
        calc
          F (x : AddCircle p) = F a := congrArg F hcoeA
          _ = F b := hab
          _ = F (y : AddCircle p) := congrArg F hcoeB.symm
      exact hFx.symm.trans hrep |>.trans hFy
    have hproj : costaTorusProjection (z x) = costaTorusProjection (z y) := by
      simpa [γ] using congrArg Subtype.val hγxy
    obtain ⟨k, hshift⟩ := hcurveUnique x y (by simpa [z] using hproj)
    have hshiftP : x = y + (k : ℝ) * p := by simpa [p] using hshift
    have hperiodZero : (((k : ℝ) * p : ℝ) : AddCircle p) = 0 := by
      rw [← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero]
    have hquot : (x : AddCircle p) = (y : AddCircle p) := by
      calc
        (x : AddCircle p) = ((y + (k : ℝ) * p : ℝ) : AddCircle p) :=
          congrArg (fun r : ℝ => (r : AddCircle p)) hshiftP
        _ = (y : AddCircle p) + (((k : ℝ) * p : ℝ) : AddCircle p) :=
          AddCircle.coe_add p y ((k : ℝ) * p)
        _ = (y : AddCircle p) := by rw [hperiodZero, add_zero]
    have hxy : x = y := (AddCircle.coe_eq_coe_iff_of_mem_Ico hx hy).mp hquot
    calc
      a = (x : AddCircle p) := hcoeA.symm
      _ = (y : AddCircle p) := congrArg (fun r : ℝ => (r : AddCircle p)) hxy
      _ = b := hcoeB
  have hFhomeo : IsHomeomorph F :=
    (isHomeomorph_iff_continuous_bijective).2 ⟨hFcont, ⟨hFinj, hFsurj⟩⟩
  refine ⟨radius, hradius, hperiod, hfront, hcoord, hcoordperiod,
    hFhomeo.homeomorph, ?_⟩
  intro t ht
  have htLift : t ∈ Ico 0 (0 + p) := by simpa [p] using ht
  rw [IsHomeomorph.homeomorph_apply]
  change (AddCircle.liftIco p 0 γ (t : AddCircle p)).val = _
  rw [AddCircle.liftIco_coe_apply (a := 0) (x := t) htLift]

end SteklovLean.Costa
