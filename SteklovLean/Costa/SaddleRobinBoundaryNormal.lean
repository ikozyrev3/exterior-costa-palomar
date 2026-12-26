module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import SteklovLean.Costa.SaddleRescaledBoundaryConformalParam

@[expose] public section

/-! Unit normal direction and Holder tangent control along the actual rescaled
Costa boundary. -/

noncomputable section
namespace SteklovLean.Costa

open Filter Set
open scoped NNReal Topology ContDiff

set_option maxHeartbeats 3000000

def costaBoundaryUnitRotatedTangent (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  (‖f t‖⁻¹ : ℝ) • (Complex.I * f t)

lemma costaBoundary_unitRotatedTangent_norm
    (f : ℝ → ℂ) (hlower : ∀ t, (1 / 2 : ℝ) ≤ ‖f t‖) (t : ℝ) :
    ‖costaBoundaryUnitRotatedTangent f t‖ = 1 := by
  have ha : 0 < ‖f t‖ := lt_of_lt_of_le (by norm_num) (hlower t)
  simp [costaBoundaryUnitRotatedTangent, ha.ne']

lemma costaUnitRotatedTangent_dist_le
    (u v : ℂ) (hu : (1 / 2 : ℝ) ≤ ‖u‖) (hv : (1 / 2 : ℝ) ≤ ‖v‖) :
    ‖(‖u‖⁻¹ : ℝ) • (Complex.I * u) -
        (‖v‖⁻¹ : ℝ) • (Complex.I * v)‖ ≤ 4 * ‖u - v‖ := by
  let a := ‖u‖
  let b := ‖v‖
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) hu
  have hb : 0 < b := lt_of_lt_of_le (by norm_num) hv
  have haInv : a⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀' ha]
    nlinarith [hu]
  have hrecip : |a⁻¹ - b⁻¹| * b ≤ 2 * ‖u - v‖ := by
    rw [inv_sub_inv ha.ne' hb.ne']
    have hform : |(b - a) / (a * b)| * b = |b - a| * a⁻¹ := by
      rw [abs_div, abs_of_pos (mul_pos ha hb)]
      rw [div_eq_mul_inv, mul_inv_rev]
      calc
        |b - a| * (b⁻¹ * a⁻¹) * b = |b - a| * (b⁻¹ * b) * a⁻¹ := by ring
        _ = |b - a| * a⁻¹ := by simp [hb.ne']
    rw [hform]
    have hnorm : |b - a| ≤ ‖u - v‖ := by
      simpa [a, b, abs_sub_comm, norm_sub_rev] using
        (abs_norm_sub_norm_le u v)
    calc
      |b - a| * a⁻¹ ≤ ‖u - v‖ * a⁻¹ :=
        mul_le_mul_of_nonneg_right hnorm (inv_nonneg.mpr ha.le)
      _ ≤ ‖u - v‖ * 2 := mul_le_mul_of_nonneg_left haInv (norm_nonneg _)
      _ = 2 * ‖u - v‖ := by ring
  have hdecomp :
      (‖u‖⁻¹ : ℝ) • (Complex.I * u) - (‖v‖⁻¹ : ℝ) • (Complex.I * v) =
        (a⁻¹ : ℝ) • (Complex.I * (u - v)) +
          ((a⁻¹ - b⁻¹ : ℝ)) • (Complex.I * v) := by
    simp only [mul_sub, smul_sub, sub_smul]
    abel
  have hfirst :
      ‖(a⁻¹ : ℝ) • (Complex.I * (u - v))‖ ≤ 2 * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), norm_mul,
      Complex.norm_I, one_mul]
    exact mul_le_mul_of_nonneg_right haInv (norm_nonneg _)
  have hsecond :
      ‖((a⁻¹ - b⁻¹ : ℝ)) • (Complex.I * v)‖ ≤ 2 * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul]
    simpa [a, b] using hrecip
  calc
    _ = ‖(a⁻¹ : ℝ) • (Complex.I * (u - v)) +
          ((a⁻¹ - b⁻¹ : ℝ)) • (Complex.I * v)‖ := by
        simpa [a, b] using
          congrArg (fun z : ℂ => ‖z‖) hdecomp
    _ ≤ ‖(a⁻¹ : ℝ) • (Complex.I * (u - v))‖ +
          ‖((a⁻¹ - b⁻¹ : ℝ)) • (Complex.I * v)‖ := norm_add_le _ _
    _ ≤ 4 * ‖u - v‖ := by linarith

lemma costaBoundary_unitRotatedTangent_dist_le
    (f : ℝ → ℂ) (hlower : ∀ t, (1 / 2 : ℝ) ≤ ‖f t‖) (s t : ℝ) :
    dist (costaBoundaryUnitRotatedTangent f s)
      (costaBoundaryUnitRotatedTangent f t) ≤ 4 * dist (f s) (f t) := by
  rw [dist_eq_norm, dist_eq_norm]
  simpa [costaBoundaryUnitRotatedTangent] using
    costaUnitRotatedTangent_dist_le (f s) (f t) (hlower s) (hlower t)

lemma costaBoundary_unitRotatedTangent_holder
    (f : ℝ → ℂ) (hlower : ∀ t, (1 / 2 : ℝ) ≤ ‖f t‖)
    (α : NNReal) (_hα : α ≤ 1) (hholder : HolderWith (4 : NNReal) α f) :
    HolderWith (16 : NNReal) α (costaBoundaryUnitRotatedTangent f) := by
  apply compactHolderWith_of_dist_bound
  intro s t
  change dist (costaBoundaryUnitRotatedTangent f s)
      (costaBoundaryUnitRotatedTangent f t) ≤
    (16 : ℝ) * dist s t ^ (α : ℝ)
  have hft := hholder.dist_le s t
  change dist (f s) (f t) ≤ (4 : ℝ) * dist s t ^ (α : ℝ) at hft
  calc
    _ ≤ 4 * dist (f s) (f t) := costaBoundary_unitRotatedTangent_dist_le f hlower s t
    _ ≤ 16 * dist s t ^ (α : ℝ) := by nlinarith [hft]

lemma costaBoundary_innerPairing_perturbation
    (z w n m : ℂ) :
    |inner ℝ z n - inner ℝ w m| ≤
      ‖z - w‖ * ‖n‖ + ‖w‖ * ‖n - m‖ := by
  have hdecomp : inner ℝ z n - inner ℝ w m =
      inner ℝ (z - w) n + inner ℝ w (n - m) := by
    rw [inner_sub_left, inner_sub_right]
    ring
  calc
    |inner ℝ z n - inner ℝ w m| =
        |inner ℝ (z - w) n + inner ℝ w (n - m)| := by rw [hdecomp]
    _ ≤ |inner ℝ (z - w) n| + |inner ℝ w (n - m)| := abs_add_le _ _
    _ ≤ ‖z - w‖ * ‖n‖ + ‖w‖ * ‖n - m‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)

/-- In the plane, two unit normals to the same nonzero tangent agree once
both have negative pairing with the same radial vector. The radial signs
select the same one of the two possible unit normals. -/
lemma complex_unit_normals_eq_of_negative_radial_pairings
    (n m v x : ℂ) (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hv : v ≠ 0)
    (hnt : inner ℝ n v = 0) (hmt : inner ℝ m v = 0)
    (hnx : inner ℝ x n < 0) (hmx : inner ℝ x m < 0) :
    n = m := by
  have hn2 : n.re ^ 2 + n.im ^ 2 = 1 := by
    have h := RCLike.norm_sq_eq_def (z := n)
    rw [hn] at h
    norm_num at h
    nlinarith [h]
  have hm2 : m.re ^ 2 + m.im ^ 2 = 1 := by
    have h := RCLike.norm_sq_eq_def (z := m)
    rw [hm] at h
    norm_num at h
    nlinarith [h]
  have hv2 : v.re ^ 2 + v.im ^ 2 > 0 := by
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have h : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
      simpa [pow_two] using RCLike.norm_sq_eq_def (z := v)
    nlinarith [h, sq_pos_of_pos hvpos]
  have hnt' : n.re * v.re + n.im * v.im = 0 := by
    simpa [real_inner_eq_re_inner ℂ, RCLike.inner_apply, mul_comm] using hnt
  have hmt' : m.re * v.re + m.im * v.im = 0 := by
    simpa [real_inner_eq_re_inner ℂ, RCLike.inner_apply, mul_comm] using hmt
  have hdet : n.re * m.im - n.im * m.re = 0 := by
    by_cases hvr : v.re ≠ 0
    · have h1 := congrArg (fun r : ℝ => r * m.im) hnt'
      have h2 := congrArg (fun r : ℝ => r * n.im) hmt'
      have hprod : (n.re * m.im - n.im * m.re) * v.re = 0 := by
        nlinarith [h1, h2]
      exact (mul_eq_zero.mp hprod).resolve_right hvr
    · have hvi : v.im ≠ 0 := by
        intro hzero
        have hvr0 : v.re = 0 := by simpa using hvr
        nlinarith [hv2]
      have h1 := congrArg (fun r : ℝ => r * m.re) hnt'
      have h2 := congrArg (fun r : ℝ => r * n.re) hmt'
      have hprod : (n.re * m.im - n.im * m.re) * v.im = 0 := by
        nlinarith [h1, h2]
      exact (mul_eq_zero.mp hprod).resolve_right hvi
  let d : ℝ := n.re * m.re + n.im * m.im
  have hdSq : d ^ 2 = 1 := by
    have hiden : (n.re * m.re + n.im * m.im) ^ 2 +
        (n.re * m.im - n.im * m.re) ^ 2 =
        (n.re ^ 2 + n.im ^ 2) * (m.re ^ 2 + m.im ^ 2) := by ring
    simp only [d] at *
    rw [hdet, hn2, hm2] at hiden
    nlinarith [hiden]
  rcases sq_eq_one_iff.mp hdSq with hd | hd
  · change n.re * m.re + n.im * m.im = 1 at hd
    apply Complex.ext
    · nlinarith [hn2, hm2, hd, sq_nonneg (n.re - m.re), sq_nonneg (n.im - m.im)]
    · nlinarith [hn2, hm2, hd, sq_nonneg (n.re - m.re), sq_nonneg (n.im - m.im)]
  · change n.re * m.re + n.im * m.im = -1 at hd
    have hneg : n = -m := by
      apply Complex.ext
      · simp only [Complex.neg_re]
        nlinarith [hn2, hm2, hd, sq_nonneg (n.re + m.re), sq_nonneg (n.im + m.im)]
      · simp only [Complex.neg_im]
        nlinarith [hn2, hm2, hd, sq_nonneg (n.re + m.re), sq_nonneg (n.im + m.im)]
    have hmn : m = -n := by rw [hneg]; simp
    have hpair : inner ℝ x m = -inner ℝ x n := by rw [hmn, inner_neg_right]
    linarith

def saddleRescaledBoundaryArticleUnitNormal
    (ε : ℝ) (radius : ℝ → ℝ) (y : ℂ) (t : ℝ) : ℂ :=
  costaBoundaryUnitRotatedTangent
    (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) t

/-- The actual article-coordinate boundary has a smooth periodic parameter
with a uniformly nonzero tangent. Rotating and normalizing that tangent gives
an explicit unit normal direction; its unit length and the full graph-sphere
boundary equation are retained here. -/
theorem saddleRescaledSphereLevel_global_article_boundary_unit_normal
    (α : NNReal) (hα : α ≤ 1) :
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
          (∀ t : ℝ,
            (1 / 2 : ℝ) ≤
              ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖) ∧
          HolderWith (4 : NNReal) α
            (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) ∧
          (∀ t : ℝ,
            ‖saddleRescaledBoundaryArticleUnitNormal ε radius y t‖ = 1) ∧
          HolderWith (16 : NNReal) α
            (saddleRescaledBoundaryArticleUnitNormal ε radius y) := by
  obtain ⟨ε₀, hε₀, htangent⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_tangent_holder α hα
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  obtain ⟨radius, hradius, hperiod, hcurve, hcurvePeriod, hspec, htangentHolder⟩ :=
    htangent ε hε hεsmall y hy
  refine ⟨radius, hradius, hperiod, ?_, hcurve, hcurvePeriod,
    ?_, htangentHolder, ?_, ?_⟩
  · intro t
    obtain ⟨hradial, hchart, hsphere, _hspeed, _hsecond⟩ := hspec t
    exact ⟨hradial, hchart, hsphere⟩
  · intro t
    obtain ⟨_hradial, _hchart, _hsphere, hspeed, _hsecond⟩ := hspec t
    exact hspeed
  · intro t
    have hlower : ∀ s : ℝ, (1 / 2 : ℝ) ≤
        ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) s‖ := by
      intro s
      obtain ⟨_hradial, _hchart, _hsphere, hspeed, _hsecond⟩ := hspec s
      exact hspeed
    exact costaBoundary_unitRotatedTangent_norm
      (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y))
      hlower t
  · exact costaBoundary_unitRotatedTangent_holder
      (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y))
      (by
        intro s
        obtain ⟨_hradial, _hchart, _hsphere, hspeed, _hsecond⟩ := hspec s
        exact hspeed)
      α hα htangentHolder

set_option maxHeartbeats 3000000 in
/-- In the article coordinate, the unit normal selected by the increasing
angular parameter has strictly negative radial component relative to the
saddle center. This is the coordinate sign needed by the outward-conormal
adapter. The estimate uses C¹ closeness of the actual boundary to the unit
circle and does not replace the boundary by that model circle. -/
theorem saddleRescaledSphereLevel_global_article_boundary_unit_normal_radial_component_negative
    (α : NNReal) (hα : α ≤ 1) :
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
          (∀ t : ℝ,
            (1 / 2 : ℝ) ≤
              ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖) ∧
          HolderWith (4 : NNReal) α
            (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) ∧
          (∀ t : ℝ,
            ‖saddleRescaledBoundaryArticleUnitNormal ε radius y t‖ = 1) ∧
          HolderWith (16 : NNReal) α
            (saddleRescaledBoundaryArticleUnitNormal ε radius y) ∧
          (∀ t : ℝ,
            inner ℝ (saddleRescaledBoundaryArticleCoordinate ε radius y t)
              (saddleRescaledBoundaryArticleUnitNormal ε radius y t) < 0) := by
  obtain ⟨Kvalue, hKvalue, εvalue, hεvalue, hvalue⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_value_estimate
  obtain ⟨Kderiv, hKderiv, εderiv, hεderiv, hderiv⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_first_derivative_estimate
  obtain ⟨εroot, hεroot, hroot⟩ :=
    saddleRescaledSphereLevel_existsUnique_radial_root
  obtain ⟨εnormal, hεnormal, hnormal⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_unit_normal α hα
  let εsmall : ℝ := 1 / (Kvalue + 4 * Kderiv + 1)
  let ε₀ : ℝ := min εnormal (min εvalue (min εderiv (min εroot εsmall)))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀, εsmall]
    exact lt_min hεnormal (lt_min hεvalue
      (lt_min hεderiv (lt_min hεroot (by positivity))))
  have hεleNormal : ε₀ ≤ εnormal := by dsimp [ε₀]; exact min_le_left _ _
  have hεleValue : ε₀ ≤ εvalue := by
    dsimp [ε₀]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hεleDeriv : ε₀ ≤ εderiv := by
    dsimp [ε₀]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεleRoot : ε₀ ≤ εroot := by
    dsimp [ε₀]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hεleSmall : ε₀ ≤ εsmall := by
    dsimp [ε₀]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _)))
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall' y hy
  have hεnormal' : ε < εnormal := lt_of_lt_of_le hεsmall' hεleNormal
  have hεvalue' : ε < εvalue := lt_of_lt_of_le hεsmall' hεleValue
  have hεderiv' : ε < εderiv := lt_of_lt_of_le hεsmall' hεleDeriv
  have hεroot' : ε < εroot := lt_of_lt_of_le hεsmall' hεleRoot
  have hεlimit : ε < εsmall := lt_of_lt_of_le hεsmall' hεleSmall
  have hεmult : ε * (Kvalue + 4 * Kderiv + 1) < 1 := by
    exact (lt_div_iff₀ (by positivity)).mp (by simpa [εsmall] using hεlimit)
  have hεltone : ε < 1 := by nlinarith [hεmult, hKvalue, hKderiv]
  have hεsq : ε ^ 2 ≤ ε := by
    nlinarith [mul_nonneg hε.le (show 0 ≤ 1 - ε by linarith)]
  have hKε : (Kvalue + 4 * Kderiv) * ε < 1 := by
    nlinarith [hεmult, hKvalue, hKderiv]
  have herrorSmall : (Kvalue + 4 * Kderiv) * ε ^ 2 < 1 := by
    calc
      (Kvalue + 4 * Kderiv) * ε ^ 2 ≤
          (Kvalue + 4 * Kderiv) * ε :=
        mul_le_mul_of_nonneg_left hεsq (by positivity)
      _ < 1 := hKε
  obtain ⟨radius, hradius, hperiod, hspec, hcurve, hcurvePeriod,
      hspeed, htangentHolder, hunit, hnormalHolder⟩ :=
    hnormal ε hε hεnormal' y hy
  obtain ⟨radiusValue, hradiusValue, hperiodValue, hspecValue⟩ :=
    hvalue ε hε hεvalue' y hy
  obtain ⟨radiusDeriv, hradiusDeriv, hperiodDeriv, hcurveDeriv,
      hcurvePeriodDeriv, hspecDeriv⟩ := hderiv ε hε hεderiv' y hy
  have hrootEqAt (t : ℝ) (r : ℝ)
      (hr : r ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (r • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
        ‖ε • (r • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight (ε • (r • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2) :
      r = radius t := by
    have hdirection : ‖saddleUnitCircleDirection y t‖ = 1 :=
      saddleUnitCircleDirection_norm hy t
    obtain ⟨r₀, _hr₀, hunique⟩ := hroot ε hε hεroot' _ hdirection
    exact (hunique r hr).trans (hunique (radius t) (hspec t)).symm
  have hRadiusValue : radiusValue = radius := by
    funext t
    apply hrootEqAt t (radiusValue t)
    exact ⟨(hspecValue t).1, (hspecValue t).2.1, (hspecValue t).2.2.1⟩
  have hRadiusDeriv : radiusDeriv = radius := by
    funext t
    apply hrootEqAt t (radiusDeriv t)
    exact ⟨(hspecDeriv t).1, (hspecDeriv t).2.1, (hspecDeriv t).2.2.1⟩
  have hvalueBound (t : ℝ) :
      ‖saddleRescaledBoundaryArticleCoordinate ε radius y t -
          saddleUnitCircleDirection y t‖ ≤ Kvalue * ε ^ 2 := by
    simpa [hRadiusValue] using (hspecValue t).2.2.2
  have hderivBound (t : ℝ) :
      ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t -
          deriv (saddleUnitCircleDirection y) t‖ ≤ Kderiv * ε ^ 2 := by
    simpa [hRadiusDeriv] using (hspecDeriv t).2.2.2
  have hmodelDerivative (t : ℝ) :
      deriv (saddleUnitCircleDirection y) t =
        Complex.I * saddleUnitCircleDirection y t := by
    have hform : fderiv ℝ (saddleUnitCircleDirection y) t 1 =
        (Complex.I : ℂ) * saddleUnitCircleDirection y t := by
      rw [saddleUnitCircleDirection_fderiv_one]
      dsimp [saddleUnitCircleDirection]
      simp only [mul_add]
      ring_nf
      rw [Complex.I_sq]
      push_cast
      ring
    simpa only [fderiv_apply_one_eq_deriv] using hform
  have hmodelDerivativeNorm (t : ℝ) :
      ‖deriv (saddleUnitCircleDirection y) t‖ = 1 := by
    simpa only [fderiv_apply_one_eq_deriv] using
      saddleUnitCircleDirection_fderiv_one_norm hy t
  have hmodelNormal (t : ℝ) :
      costaBoundaryUnitRotatedTangent
          (deriv (saddleUnitCircleDirection y)) t =
        -saddleUnitCircleDirection y t := by
    rw [costaBoundaryUnitRotatedTangent, hmodelDerivativeNorm t,
      inv_one, one_smul, hmodelDerivative t]
    rw [← mul_assoc, Complex.I_mul_I]
    simp
  have hradialNorm (t : ℝ) : ‖saddleUnitCircleDirection y t‖ = 1 :=
    saddleUnitCircleDirection_norm hy t
  refine ⟨radius, hradius, hperiod, hspec, hcurve, hcurvePeriod,
    hspeed, htangentHolder, hunit, hnormalHolder, ?_⟩
  intro t
  have hactualNormalClose :
      ‖saddleRescaledBoundaryArticleUnitNormal ε radius y t -
          -saddleUnitCircleDirection y t‖ ≤ 4 * Kderiv * ε ^ 2 := by
    have hrotated := costaUnitRotatedTangent_dist_le
      (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t)
      (deriv (saddleUnitCircleDirection y) t)
      (hspeed t)
      (by rw [hmodelDerivativeNorm t]; norm_num)
    have hdist :
        dist (saddleRescaledBoundaryArticleUnitNormal ε radius y t)
            (costaBoundaryUnitRotatedTangent
              (deriv (saddleUnitCircleDirection y)) t) ≤
          4 * dist (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t)
            (deriv (saddleUnitCircleDirection y) t) := by
      rw [dist_eq_norm, dist_eq_norm]
      simpa [saddleRescaledBoundaryArticleUnitNormal,
        costaBoundaryUnitRotatedTangent] using hrotated
    calc
      _ = dist (saddleRescaledBoundaryArticleUnitNormal ε radius y t)
            (-saddleUnitCircleDirection y t) := by rw [dist_eq_norm]
      _ = dist (saddleRescaledBoundaryArticleUnitNormal ε radius y t)
            (costaBoundaryUnitRotatedTangent
              (deriv (saddleUnitCircleDirection y)) t) := by rw [hmodelNormal]
      _ ≤ 4 * dist (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t)
            (deriv (saddleUnitCircleDirection y) t) := hdist
      _ ≤ 4 * (Kderiv * ε ^ 2) := by
        rw [dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (hderivBound t) (by norm_num)
      _ = 4 * Kderiv * ε ^ 2 := by ring
  have hpair := costaBoundary_innerPairing_perturbation
    (saddleRescaledBoundaryArticleCoordinate ε radius y t)
    (saddleUnitCircleDirection y t)
    (saddleRescaledBoundaryArticleUnitNormal ε radius y t)
    (-saddleUnitCircleDirection y t)
  rw [hunit t, hradialNorm t] at hpair
  have hpairAbs :
      |inner ℝ (saddleRescaledBoundaryArticleCoordinate ε radius y t)
          (saddleRescaledBoundaryArticleUnitNormal ε radius y t) -
        inner ℝ (saddleUnitCircleDirection y t)
          (-saddleUnitCircleDirection y t)| < 1 := by
    calc
      _ ≤ Kvalue * ε ^ 2 + 4 * Kderiv * ε ^ 2 := by
        calc
          _ ≤ ‖saddleRescaledBoundaryArticleCoordinate ε radius y t -
              saddleUnitCircleDirection y t‖ * 1 +
              1 * ‖saddleRescaledBoundaryArticleUnitNormal ε radius y t -
                -saddleUnitCircleDirection y t‖ := hpair
          _ ≤ _ := by nlinarith [hvalueBound t, hactualNormalClose]
      _ = (Kvalue + 4 * Kderiv) * ε ^ 2 := by ring
      _ < 1 := herrorSmall
  have hmodelInner :
      inner ℝ (saddleUnitCircleDirection y t)
          (-saddleUnitCircleDirection y t) = -1 := by
    rw [inner_neg_right, inner_self_eq_norm_sq_to_K, hradialNorm t]
    norm_num
  have hdifferenceUpper :
      inner ℝ (saddleRescaledBoundaryArticleCoordinate ε radius y t)
          (saddleRescaledBoundaryArticleUnitNormal ε radius y t) -
        inner ℝ (saddleUnitCircleDirection y t)
          (-saddleUnitCircleDirection y t) < 1 :=
    lt_of_le_of_lt (le_abs_self _) hpairAbs
  rw [hmodelInner] at hdifferenceUpper
  linarith

end SteklovLean.Costa


