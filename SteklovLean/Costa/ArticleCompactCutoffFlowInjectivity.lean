module

public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import SteklovLean.Costa.ArticleMeridianRayInjectivity
public import SteklovLean.Costa.ArticleWeightedSourceFlowInjectivity

@[expose] public section

/-! The compact-core meridian injectivity theorem applies to the actual
article cutoff flow on cores contained in its exact inner plateau. -/
noncomputable section
namespace SteklovLean.Costa

open Set
open Filter
open scoped ContDiff Topology NNReal


/-- Every point of the article's exact inner plateau stays on its initial
centered sphere, while an outer trajectory cannot cross the plateau sphere.
The second clause is the ODE barrier for the regularized outer flow. -/
theorem costaArticleCutoffFlowAmbientMap_norm_behavior
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) (x : CostaAmbient)
    (hx : x ≠ 0) (t : ℝ) :
    (‖x‖ ≤ 2 * ρ →
      ‖costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF t x‖ = ‖x‖) ∧
    (2 * ρ < ‖x‖ →
      2 * ρ < ‖costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF t x‖) := by
  constructor
  · intro hinner
    have hnormSq := costaSphericalMeridianPath_norm_sq x t hx
    have hnorm : ‖costaSphericalMeridianPath x t‖ = ‖x‖ := by
      nlinarith [hnormSq, norm_nonneg (costaSphericalMeridianPath x t), norm_nonneg x]
    simpa [costaArticleCutoffFlowAmbientMap, hx, costaArticleCutoffFlow, hinner] using hnorm
  · intro houter
    have hstay := costaArticleCutoffRegularizedFlow_stays_outside_inner_sphere
      ρ R hρ hgap normalExtension hF x houter t
    simpa [costaArticleCutoffFlowAmbientMap, hx, costaArticleCutoffFlow,
      not_le_of_gt houter] using hstay


/-- One chart radius works uniformly for the actual article variable-time
cutoff flow over every positive physical-hole size, article weight, and
actual weighted source. The source time is read on the closed physical-hole
carrier, so the result includes the physical boundary. -/
theorem exists_uniform_costaPhysicalHoleWeightedArticleFlow_injOn_small_saddle_chart
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (ε : ℝ) (hε : 0 < ε) (hεscale : ε < costaArticleScaleRadius hHM)
        (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
        Set.InjOn
          (costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
            ρ R hρ hgap normalExtension hF)
          {q : CostaArticleExteriorDomain ε |
            ∃ z : ℂ, z ∈ Metric.ball (0 : ℂ) δ ∧
              q.val.val = costaTorusProjection (saddleHorizontalChart.symm z)} := by
  obtain ⟨Rpath, hRpath, hpath⟩ :=
    exists_costaPhysicalHoleWeightedSaddleGraph_path_injOn_small_physical_region_uniform hHM
  obtain ⟨Rchart, hRchart, hchart⟩ :=
    exists_costaIndex_saddleGraph_chart_with_position_and_normal hHM
  obtain ⟨Rtheta, hRtheta, htheta⟩ :=
    saddleGraphSphereTheta_half_on_small_position
  have hη : 0 < min (2 * ρ) Rtheta :=
    lt_min (by linarith) hRtheta
  have hheight : ContinuousAt saddleGraphHeight 0 :=
    (contDiffAt_saddleGraphHeight 2).continuousAt
  have hposition : ContinuousAt saddleGraphEuclideanPosition 0 := by
    change ContinuousAt
      (fun z : ℂ ↦ graphAmbientEquiv (z, saddleGraphHeight z)) 0
    exact graphAmbientEquiv.continuous.continuousAt.comp
      (continuousAt_id.prodMk hheight)
  have hpositionZero : saddleGraphEuclideanPosition 0 = 0 := by
    simp [saddleGraphEuclideanPosition, saddleGraphHeight_zero,
      graphAmbientEquiv, graphLinearEquiv]
  have hpositionNormCont :
      ContinuousAt (fun z : ℂ ↦ ‖saddleGraphEuclideanPosition z‖) 0 :=
    continuous_norm.continuousAt.comp hposition
  have hpositionSmall : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ),
      ‖saddleGraphEuclideanPosition z‖ < min (2 * ρ) Rtheta := by
    have hvalue : ‖saddleGraphEuclideanPosition 0‖ < min (2 * ρ) Rtheta := by
      rw [hpositionZero]
      simpa using hη
    exact hpositionNormCont.eventually (Iio_mem_nhds hvalue)
  obtain ⟨Rposition, hRposition, hRpositionBall⟩ :=
    Metric.eventually_nhds_iff.mp hpositionSmall
  let δ := min Rchart (min Rpath Rposition)
  have hδ : 0 < δ := lt_min hRchart (lt_min hRpath hRposition)
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hεscale α u x hx y hy hflow
  rcases hx with ⟨z, hz, hxchart⟩
  rcases hy with ⟨w, hw, hychart⟩
  have hzChart : z ∈ Metric.ball (0 : ℂ) Rchart :=
    Metric.ball_subset_ball (min_le_left _ _) hz
  have hwChart : w ∈ Metric.ball (0 : ℂ) Rchart :=
    Metric.ball_subset_ball (min_le_left _ _) hw
  obtain ⟨hzDomain, hzRegular, hzPosition, hzNormal⟩ := hchart z hzChart
  obtain ⟨hwDomain, hwRegular, hwPosition, hwNormal⟩ := hchart w hwChart
  let qz : saddleGraphDomain := ⟨z, hzDomain⟩
  let qw : saddleGraphDomain := ⟨w, hwDomain⟩
  let pz := costaIndexSaddleGraphPoint qz hzRegular
  let pw := costaIndexSaddleGraphPoint qw hwRegular
  have hpz : pz = x.val := by
    apply Subtype.ext
    exact hxchart.symm
  have hpw : pw = y.val := by
    apply Subtype.ext
    exact hychart.symm
  have hzPositionSmall :
      ‖saddleGraphEuclideanPosition z‖ < min (2 * ρ) Rtheta := by
    apply hRpositionBall
    exact Metric.ball_subset_ball
      ((min_le_right _ _).trans (min_le_right _ _)) hz
  have hwPositionSmall :
      ‖saddleGraphEuclideanPosition w‖ < min (2 * ρ) Rtheta := by
    apply hRpositionBall
    exact Metric.ball_subset_ball
      ((min_le_right _ _).trans (min_le_right _ _)) hw
  have hzInner : ‖saddleGraphEuclideanPosition z‖ ≤ 2 * ρ :=
    (hzPositionSmall.trans_le (min_le_left _ _)).le
  have hwInner : ‖saddleGraphEuclideanPosition w‖ ≤ 2 * ρ :=
    (hwPositionSmall.trans_le (min_le_left _ _)).le
  have hzTheta : saddleGraphSphereTheta z ≠ 0 := by
    have hpositive := htheta z hzDomain.2.1
      (hzPositionSmall.trans_le (min_le_right _ _))
    exact ne_of_gt (lt_trans (by norm_num) hpositive)
  have hwTheta : saddleGraphSphereTheta w ≠ 0 := by
    have hpositive := htheta w hwDomain.2.1
      (hwPositionSmall.trans_le (min_le_right _ _))
    exact ne_of_gt (lt_trans (by norm_num) hpositive)
  have hzPhysical :
      costaTorusProjection (saddleHorizontalChart.symm z) ∈
        costaPhysicalHoleDomain ε := by
    have hxPhysical :=
      (costaPhysicalHoleDomain_regular_iff hHM ε hεscale x.val).mpr x.property
    rw [hxchart] at hxPhysical
    exact hxPhysical
  have hwPhysical :
      costaTorusProjection (saddleHorizontalChart.symm w) ∈
        costaPhysicalHoleDomain ε := by
    have hyPhysical :=
      (costaPhysicalHoleDomain_regular_iff hHM ε hεscale y.val).mpr y.property
    rw [hychart] at hyPhysical
    exact hyPhysical
  have hxArticleTime :
      costaArticleWeightedSourceTime hHM ε hε hεscale α u ρ R
        normalExtension x =
      costaPhysicalHoleWeightedSaddleGraphSourceTime hHM ε hε α u z := by
    let xz : CostaArticleExteriorDomain ε :=
      ⟨pz, (costaPhysicalHoleDomain_regular_iff hHM ε hεscale pz).mp hzPhysical⟩
    have hxz : xz = x := Subtype.ext hpz
    rw [← hxz]
    exact costaArticleWeightedSourceTime_eq_saddleGraphSourceTime_of_chart
      hHM ε hε hεscale α u ρ R hρ hgap normalExtension qz hzRegular
      hzPosition hzNormal hzPhysical hzInner
  have hyArticleTime :
      costaArticleWeightedSourceTime hHM ε hε hεscale α u ρ R
        normalExtension y =
      costaPhysicalHoleWeightedSaddleGraphSourceTime hHM ε hε α u w := by
    let yw : CostaArticleExteriorDomain ε :=
      ⟨pw, (costaPhysicalHoleDomain_regular_iff hHM ε hεscale pw).mp hwPhysical⟩
    have hyw : yw = y := Subtype.ext hpw
    rw [← hyw]
    exact costaArticleWeightedSourceTime_eq_saddleGraphSourceTime_of_chart
      hHM ε hε hεscale α u ρ R hρ hgap normalExtension qw hwRegular
      hwPosition hwNormal hwPhysical hwInner
  have hzPositionX : costaEuclideanTorusMap x.val =
      saddleGraphEuclideanPosition z := by
    rw [← hpz]
    exact hzPosition
  have hwPositionY : costaEuclideanTorusMap y.val =
      saddleGraphEuclideanPosition w := by
    rw [← hpw]
    exact hwPosition
  have hzPositionNe : saddleGraphEuclideanPosition z ≠ 0 := by
    intro hzero
    have hnorm : ε ≤ ‖costaEuclideanTorusMap x.val‖ := x.property
    rw [hzPositionX, hzero] at hnorm
    have : ε ≤ 0 := by simpa using hnorm
    linarith
  have hwPositionNe : saddleGraphEuclideanPosition w ≠ 0 := by
    intro hzero
    have hnorm : ε ≤ ‖costaEuclideanTorusMap y.val‖ := y.property
    rw [hwPositionY, hzero] at hnorm
    have : ε ≤ 0 := by simpa using hnorm
    linarith
  have hxFlowPath :
      costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
          ρ R hρ hgap normalExtension hF x =
        costaSphericalMeridianPath (saddleGraphEuclideanPosition z)
          (costaPhysicalHoleWeightedSaddleGraphSourceTime hHM ε hε α u z) := by
    rw [costaArticleWeightedSourceActualFlowMap, hxArticleTime, hzPositionX]
    simp [costaArticleCutoffFlowAmbientMap, hzPositionNe,
      costaArticleCutoffFlow, hzInner]
  have hyFlowPath :
      costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
          ρ R hρ hgap normalExtension hF y =
        costaSphericalMeridianPath (saddleGraphEuclideanPosition w)
          (costaPhysicalHoleWeightedSaddleGraphSourceTime hHM ε hε α u w) := by
    rw [costaArticleWeightedSourceActualFlowMap, hyArticleTime, hwPositionY]
    simp [costaArticleCutoffFlowAmbientMap, hwPositionNe,
      costaArticleCutoffFlow, hwInner]
  have hpathEq := hxFlowPath.symm.trans (hflow.trans hyFlowPath)
  have hzSmall : ‖qz.val‖ < Rpath := by
    change ‖z‖ < Rpath
    have hzBall := Metric.ball_subset_ball
      ((min_le_right _ _).trans (min_le_left _ _)) hz
    simpa [Metric.mem_ball, dist_eq_norm] using hzBall
  have hwSmall : ‖qw.val‖ < Rpath := by
    change ‖w‖ < Rpath
    have hwBall := Metric.ball_subset_ball
      ((min_le_right _ _).trans (min_le_left _ _)) hw
    simpa [Metric.mem_ball, dist_eq_norm] using hwBall
  have hgraphEq : qz = qw := hpath ε hε α u
    ⟨hzSmall, hzPhysical⟩ ⟨hwSmall, hwPhysical⟩ hpathEq
  have hzw : z = w := congrArg (fun q : saddleGraphDomain ↦ (q : ℂ)) hgraphEq
  apply Subtype.ext
  apply Subtype.ext
  calc
    x.val.val = costaTorusProjection (saddleHorizontalChart.symm z) := hxchart
    _ = costaTorusProjection (saddleHorizontalChart.symm w) := by rw [hzw]
    _ = y.val.val := hychart.symm


/-- One ambient-position radius makes the actual article variable-time
cutoff flow injective near the saddle for every positive physical-hole size,
article weight, and actual weighted source. The global small-sublevel
localization supplies the genuine quotient-chart representation, so this is
uniform on the actual torus exterior domain and includes its physical
boundary. -/
theorem exists_uniform_costaPhysicalHoleWeightedArticleFlow_injOn_near_saddle_position
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (ε : ℝ) (hε : 0 < ε)
        (hεscale : ε < costaArticleScaleRadius hHM) (α : ℝ≥0)
        (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
        Set.InjOn
          (costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
            ρ R hρ hgap normalExtension hF)
          {q : CostaArticleExteriorDomain ε |
            ‖costaEuclideanTorusMap q.val‖ ≤ δ} := by
  obtain ⟨δchart, hδchart, hchart⟩ :=
    exists_uniform_costaPhysicalHoleWeightedArticleFlow_injOn_small_saddle_chart
      hHM ρ R hρ hgap normalExtension hF
  let U : Set ℂ := Metric.ball (0 : ℂ) δchart ∩ saddleHorizontalChart.target
  let N : Set CostaParameterTorus :=
    costaTorusProjection '' (saddleHorizontalChart.symm '' U)
  have hsymmOpen : IsOpen (saddleHorizontalChart.symm '' U) :=
    saddleHorizontalChart.isOpen_image_symm_of_subset_target
      (Metric.isOpen_ball.inter saddleHorizontalChart.open_target) inter_subset_right
  have hNopen : IsOpen N :=
    isCoveringMap_costaTorusProjection.isOpenMap _ hsymmOpen
  have hzero : (0 : ℂ) ∈ U := by
    exact ⟨Metric.mem_ball_self hδchart, zero_mem_saddleHorizontalChart_target⟩
  have hbase : costaTorusProjection omega ∈ N := by
    change costaTorusProjection omega ∈
      costaTorusProjection '' (saddleHorizontalChart.symm '' U)
    refine ⟨omega, ?_, rfl⟩
    refine ⟨0, hzero, ?_⟩
    exact saddleHorizontalChart_symm_zero
  have hN : N ∈ 𝓝 (costaTorusProjection omega) := hNopen.mem_nhds hbase
  obtain ⟨δ, hδ, hlocal⟩ := costa_physical_sublevel_localization hHM hN
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hεscale α u q hq r hr hcollision
  have hqN : q.val.val ∈ N := hlocal q.val hq
  have hrN : r.val.val ∈ N := hlocal r.val hr
  rcases hqN with ⟨z, hz, hqz⟩
  rcases hz with ⟨w, hw, hzw⟩
  rcases hrN with ⟨z', hz', hrz'⟩
  rcases hz' with ⟨w', hw', hzw'⟩
  have hqchart : ∃ v : ℂ, v ∈ Metric.ball (0 : ℂ) δchart ∧
      q.val.val = costaTorusProjection (saddleHorizontalChart.symm v) := by
    refine ⟨w, hw.1, ?_⟩
    calc
      q.val.val = costaTorusProjection z := hqz.symm
      _ = costaTorusProjection (saddleHorizontalChart.symm w) := by rw [hzw.symm]
  have hrchart : ∃ v : ℂ, v ∈ Metric.ball (0 : ℂ) δchart ∧
      r.val.val = costaTorusProjection (saddleHorizontalChart.symm v) := by
    refine ⟨w', hw'.1, ?_⟩
    calc
      r.val.val = costaTorusProjection z' := hrz'.symm
      _ = costaTorusProjection (saddleHorizontalChart.symm w') := by rw [hzw'.symm]
  have hchartFlow := hchart ε hε hεscale α u
  exact hchartFlow hqchart hrchart hcollision


end SteklovLean.Costa
