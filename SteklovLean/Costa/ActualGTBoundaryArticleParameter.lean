module

public import SteklovLean.Costa.PhysicalBoundaryGraphLocalization
public import SteklovLean.Costa.SaddleRescaledBoundaryConformalParam

@[expose] public section

/-! Every point of a sufficiently small actual Costa hole boundary is the
center of one of the global article-coordinate boundary curves. The proof
uses the actual graph-sphere equation and uniqueness of its radial root. -/

noncomputable section
namespace SteklovLean.Costa

open Set
open scoped Topology ContDiff

set_option maxHeartbeats 8000000

/-- The global article boundary parametrization is onto the actual physical
frontier, in the precise sense that every frontier point occurs at parameter
zero for a suitable unit direction. -/
theorem costaPhysicalHoleBoundary_exists_global_article_parameter
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ q : CostaParameterTorus,
        q ∈ frontier (costaPhysicalHoleDomain ε) →
        ∃ y : ℂ, ‖y‖ = 1 ∧
          ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
            (radius 0 ∈ Ioo (1 / 2) (3 / 2) ∧
              ε • (radius 0 • saddleUnitCircleDirection y 0) ∈
                saddleHorizontalChart.target ∧
              ‖ε • (radius 0 • saddleUnitCircleDirection y 0)‖ ^ 2 +
                saddleGraphHeight
                  (ε • (radius 0 • saddleUnitCircleDirection y 0)) ^ 2 = ε ^ 2) ∧
            q = costaTorusProjection
              (omega + ((ε / Real.pi : ℝ) : ℂ) *
                saddleRescaledBoundaryArticleCoordinate ε radius y 0) := by
  obtain ⟨εloc, hεloc, R, hR, hlocal⟩ :=
    costaPhysicalHoleBoundary_graph_localization hHM
  obtain ⟨K, hK, εrad, hεrad, hradial⟩ :=
    saddleGraphSphereBoundary_rescaled_radius_bound
  obtain ⟨εroot, hεroot, hroot⟩ :=
    saddleRescaledSphereLevel_existsUnique_radial_root
  obtain ⟨εparam, hεparam, hparam⟩ :=
    saddleRescaledSphereLevel_exists_global_smooth_article_boundary_parameter
  let εsmall := min εloc
    (min εrad (min (1 / (2 * K)) (min εroot εparam)))
  have hεsmall : 0 < εsmall := by
    dsimp [εsmall]
    exact lt_min hεloc
      (lt_min hεrad (lt_min (by positivity) (lt_min hεroot hεparam)))
  refine ⟨εsmall, hεsmall, ?_⟩
  intro ε hε hεlt q hq
  have hεloc' : ε < εloc := lt_of_lt_of_le hεlt (min_le_left _ _)
  have hεrad' : ε < εrad := lt_of_lt_of_le hεlt
    (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεratio : ε < 1 / (2 * K) := lt_of_lt_of_le hεlt
    (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hεroot' : ε < εroot := lt_of_lt_of_le hεlt
    (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hεparam' : ε < εparam := lt_of_lt_of_le hεlt
    (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  obtain ⟨z, hzball, hproj, hzreg, hzsource, hglobal, hnormal,
      hgraphSphere, hcoverNorm⟩ := hlocal ε hε hεloc' q hq
  let x : ℂ := saddleHorizontalCoordinate z
  have htarget : x ∈ saddleHorizontalChart.target := by
    change saddleHorizontalChart z ∈ saddleHorizontalChart.target
    rw [saddleHorizontalChart_coe]
    exact saddleHorizontalChart.map_source hzsource
  have hgraph : ‖x‖ ^ 2 + saddleGraphHeight x ^ 2 = ε ^ 2 := by
    simpa only [x] using hgraphSphere
  have hradialErr := hradial ε x htarget hε hεrad' hgraph
  have hxnorm : ‖x‖ ≤ ε := by
    apply (sq_le_sq₀ (norm_nonneg _) hε.le).1
    nlinarith [hgraph, sq_nonneg (saddleGraphHeight x)]
  have hxne : x ≠ 0 := by
    intro hx
    rw [hx, norm_zero, saddleGraphHeight_zero] at hgraph
    nlinarith [sq_pos_of_pos hε]
  let r : ℝ := ‖x‖ / ε
  have hrpos : 0 < r := by
    dsimp [r]
    exact div_pos (norm_pos_iff.mpr hxne) hε
  have hrle : r ≤ 1 := by
    dsimp [r]
    exact (div_le_one hε).2 hxnorm
  have hscaledNorm : ‖ε⁻¹ • x‖ = r := by
    change ‖((ε⁻¹ : ℝ) : ℂ) * x‖ = r
    dsimp [r]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hε)]
    field_simp
  have hradialErr' : |r ^ 2 - 1| ≤ K ^ 2 * ε ^ 2 := by
    simpa only [hscaledNorm] using hradialErr
  have hKε : K * ε < 1 / 2 := by
    have hKε' := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * K)).mp hεratio
    nlinarith
  have hradialSqLower : 3 / 4 < r ^ 2 := by
    have hlower := (abs_le.mp hradialErr').1
    have hsq : (K * ε) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      have hKεpos : 0 < K * ε := mul_pos hK hε
      calc
        (K * ε) ^ 2 = (K * ε) * (K * ε) := by ring
        _ < (1 / 2) * (K * ε) := mul_lt_mul_of_pos_right hKε hKεpos
        _ < (1 / 2) * (1 / 2) :=
          mul_lt_mul_of_pos_left hKε (by norm_num)
        _ = (1 / 2 : ℝ) ^ 2 := by ring
    nlinarith
  have hrhalf : 1 / 2 < r := by
    by_contra hn
    have hle : r ≤ 1 / 2 := le_of_not_gt hn
    nlinarith [sq_nonneg r, sq_nonneg (r - 1 / 2)]
  have hrange : r ∈ Ioo (1 / 2 : ℝ) (3 / 2 : ℝ) := by
    exact ⟨hrhalf, lt_of_le_of_lt hrle (by norm_num)⟩
  let y : ℂ := (‖x‖⁻¹ : ℝ) • x
  have hy : ‖y‖ = 1 := by
    change ‖((‖x‖⁻¹ : ℝ) : ℂ) * x‖ = 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hxne))]
    exact inv_mul_cancel₀ (ne_of_gt (norm_pos_iff.mpr hxne))
  have hscale : ε * r * ‖x‖⁻¹ = 1 := by
    dsimp [r]
    field_simp [ne_of_gt hε, ne_of_gt (norm_pos_iff.mpr hxne)]
  have hxpolar : ε • (r • y) = x := by
    calc
      ε • (r • y) = (ε * r * ‖x‖⁻¹) • x := by
        dsimp [y]
        push_cast
        ring
      _ = x := by rw [hscale, one_smul]
  have hdir0 : saddleUnitCircleDirection y 0 = y := by
    simp [saddleUnitCircleDirection]
  have hrootData :
      r ∈ Ioo (1 / 2 : ℝ) (3 / 2 : ℝ) ∧
        ε • (r • y) ∈ saddleHorizontalChart.target ∧
        ‖ε • (r • y)‖ ^ 2 +
          saddleGraphHeight (ε • (r • y)) ^ 2 = ε ^ 2 := by
    rw [hxpolar]
    exact ⟨hrange, htarget, hgraph⟩
  obtain ⟨rroot, hrroot, hunique⟩ := hroot ε hε hεroot' y hy
  have hrrootEq : r = rroot := hunique r hrootData
  obtain ⟨radius, hradius, hperiod, hspec, hcurve, hcurvePeriod, hlift⟩ :=
    hparam ε hε hεparam' y hy
  have hcurveData := hspec 0
  have hcurveRoot : radius 0 = rroot := by
    apply hunique (radius 0)
    simpa only [hdir0] using hcurveData
  have hradiusEq : radius 0 = r := hcurveRoot.trans hrrootEq.symm
  have hchartInv : saddleHorizontalChart.symm x = z := by
    have hz := saddleHorizontalChart.left_inv hzsource
    simpa only [saddleHorizontalChart_coe, x] using hz
  have hlift0 := hlift 0
  have hcurveLift :
      omega + ((ε / Real.pi : ℝ) : ℂ) *
          saddleRescaledBoundaryArticleCoordinate ε radius y 0 = z := by
    rw [hlift0.1, hdir0, hradiusEq, hxpolar, hchartInv]
  refine ⟨y, hy, radius, hradius, ?_, ?_⟩
  · rw [hcurveRoot]
    simpa [saddleUnitCircleDirection] using hrroot
  · calc
      q = costaTorusProjection z := hproj.symm
      _ = costaTorusProjection
          (omega + ((ε / Real.pi : ℝ) : ℂ) *
            saddleRescaledBoundaryArticleCoordinate ε radius y 0) := by
        rw [hcurveLift]

end SteklovLean.Costa
