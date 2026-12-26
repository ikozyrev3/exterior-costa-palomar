module

public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import SteklovLean.Costa.ArticleCutoffActualSpeed
public import SteklovLean.Costa.ArticleMeridianGraphReparametrization
public import SteklovLean.Costa.ArticleWeightedSourceProperness
public import SteklovLean.Costa.CostaIndexGraphCarrier
public import SteklovLean.Costa.SaddleGraphCutoffEnergyIntegral

@[expose] public section

/-! Injectivity of the actual weighted-source meridian deformation on a
small physical saddle annulus. The proof uses the exact flow invariants: the
ambient radius is preserved and the horizontal coordinate is multiplied by a
positive scalar. The Costa graph's ambient radius is strictly increasing on
each ray, so no convexity assumption on the punctured physical region is
needed. -/

noncomputable section
namespace SteklovLean.Costa

open Set
open scoped Topology NNReal

/-- The article's actual scalar source value read on saddle coordinates over
the closed physical-hole domain. Unlike the open-lift derivative reading,
this retains the source trace on the physical boundary. -/
def costaPhysicalHoleWeightedSaddleGraphSourceValue
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (z : ℂ) : ℝ := by
  classical
  exact if hz : costaTorusProjection (saddleHorizontalChart.symm z) ∈
      costaPhysicalHoleDomain ε then
    costaPhysicalHoleWeightedSourceValue hHM ε hε α u
      ⟨costaTorusProjection (saddleHorizontalChart.symm z), hz⟩
  else 0

/-- The exact article meridian time obtained from the actual source trace and
the Costa graph's normal-speed factor. -/
def costaPhysicalHoleWeightedSaddleGraphSourceTime
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (z : ℂ) : ℝ :=
  costaPhysicalHoleWeightedSaddleGraphSourceValue hHM ε hε α u z /
    saddleGraphSphereTheta z

/-- One actual quotient-chart radius carries both the exact graph position
and its oriented graph normal. The normal statement is derived from the Costa
Gauss normal, not postulated as a chart hypothesis. -/
theorem exists_costaIndex_saddleGraph_chart_with_position_and_normal
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ R : ℝ, 0 < R ∧ ∀ q : ℂ, q ∈ Metric.ball (0 : ℂ) R →
      ∃ hq : q ∈ saddleGraphDomain,
      ∃ hz : saddleHorizontalChart.symm q ∈ costaRegularParameters,
        costaEuclideanTorusMap (costaIndexSaddleGraphPoint ⟨q, hq⟩ hz) =
            saddleGraphEuclideanPosition q ∧
        costaUnitNormal (costaIndexSaddleGraphPoint ⟨q, hq⟩ hz) =
            graphUnitNormal (fderiv ℝ saddleGraphHeight q) := by
  obtain ⟨Rchart, hRchart, hchart⟩ :=
    exists_costaIndex_saddleGraph_chart_identification
  have hnormal : ∀ᶠ z : ℂ in 𝓝 omega,
      graphUnitNormal (fderiv ℝ saddleGraphHeight (saddleHorizontalCoordinate z)) =
        costaGaussNormal z := costaGraphUnitNormal_eq_GaussNormal_eventually
  have hinverse : ContinuousAt (saddleHorizontalChart.symm : ℂ → ℂ) 0 :=
    saddleHorizontalChart.continuousAt_symm zero_mem_saddleHorizontalChart_target
  have hnormalQ : ∀ᶠ q : ℂ in 𝓝 (0 : ℂ),
      graphUnitNormal
          (fderiv ℝ saddleGraphHeight
            (saddleHorizontalCoordinate (saddleHorizontalChart.symm q))) =
        costaGaussNormal (saddleHorizontalChart.symm q) := by
    exact hinverse.tendsto.eventually (by
      change ∀ᶠ z : ℂ in 𝓝 (saddleHorizontalChart.symm 0),
        graphUnitNormal (fderiv ℝ saddleGraphHeight (saddleHorizontalCoordinate z)) =
          costaGaussNormal z
      rw [saddleHorizontalChart_symm_zero]
      exact hnormal)
  obtain ⟨Rnormal, hRnormal, hRnormalBall⟩ :=
    Metric.eventually_nhds_iff.mp hnormalQ
  let R := min Rchart Rnormal
  have hR : 0 < R := lt_min hRchart hRnormal
  refine ⟨R, hR, ?_⟩
  intro q hq
  have hqchart : q ∈ Metric.ball (0 : ℂ) Rchart :=
    Metric.ball_subset_ball (min_le_left _ _) hq
  have hqnormal : q ∈ Metric.ball (0 : ℂ) Rnormal :=
    Metric.ball_subset_ball (min_le_right _ _) hq
  obtain ⟨hqdom, hzreg, _hglobal, hmap⟩ := hchart q hqchart
  let p := costaIndexSaddleGraphPoint ⟨q, hqdom⟩ hzreg
  have hcoordinate : saddleHorizontalCoordinate (saddleHorizontalChart.symm q) = q := by
    rw [← saddleHorizontalChart_coe]
    exact saddleHorizontalChart.right_inv hqdom.2.1
  have hgraphPosition : saddleGraphC2Immersion.toFun ⟨q, hqdom⟩ =
      saddleGraphEuclideanPosition q := by
    rw [saddleGraphC2Immersion_eq_costaIndexSaddleGraphAmbientReading]
    simp [saddleGraphEuclideanPosition, costaIndexSaddleGraphAmbientReading,
      costaIndexSaddleGraphReading, costaAmbientCoordinates,
      graphAmbientEquiv, graphLinearEquiv]
  have hposition : costaEuclideanTorusMap p =
      saddleGraphEuclideanPosition q := hmap.trans hgraphPosition
  have hcover : costaEuclideanCover (saddleHorizontalChart.symm q) =
      costaEuclideanTorusMap p := by
    change costaEuclideanCover (saddleHorizontalChart.symm q) =
      costaEuclideanTorusMap
        ⟨costaTorusProjection (saddleHorizontalChart.symm q),
          (mem_costaRegularTorusDomain _).mpr hzreg⟩
    exact (costaEuclideanTorusMap_lift hzreg).symm
  have hunit := costaUnitNormal_eq_costaGaussNormal_of_cover
    hHM p (saddleHorizontalChart.symm q) hzreg hcover
  have hgraphGauss := hRnormalBall hqnormal
  rw [hcoordinate] at hgraphGauss
  exact ⟨hqdom, hzreg, hposition, hunit.trans hgraphGauss.symm⟩

/-- On a genuine saddle-graph chart, the article's variable time is exactly
the actual closed-carrier source trace divided by the graph normal speed.
The cutoff field is identified with its meridian field on the full inner
plateau; all carrier and normal identifications are explicit. -/
theorem costaArticleWeightedSourceTime_eq_saddleGraphSourceTime_of_chart
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient) (q : saddleGraphDomain)
    (hzreg : saddleHorizontalChart.symm q.val ∈ costaRegularParameters)
    (hposition : costaEuclideanTorusMap (costaIndexSaddleGraphPoint q hzreg) =
      saddleGraphEuclideanPosition q.val)
    (hnormal : costaUnitNormal (costaIndexSaddleGraphPoint q hzreg) =
      graphUnitNormal (fderiv ℝ saddleGraphHeight q.val))
    (hphysical : costaTorusProjection (saddleHorizontalChart.symm q.val) ∈
      costaPhysicalHoleDomain ε)
    (hinner : ‖saddleGraphEuclideanPosition q.val‖ ≤ 2 * ρ) :
    costaArticleWeightedSourceTime hHM ε hε hεscale α u ρ R normalExtension
      ⟨costaIndexSaddleGraphPoint q hzreg,
        (costaPhysicalHoleDomain_regular_iff hHM ε hεscale
          (costaIndexSaddleGraphPoint q hzreg)).mp hphysical⟩ =
      costaPhysicalHoleWeightedSaddleGraphSourceTime hHM ε hε α u q.val := by
  let p := costaIndexSaddleGraphPoint q hzreg
  let qext : CostaArticleExteriorDomain ε :=
    ⟨p, (costaPhysicalHoleDomain_regular_iff hHM ε hεscale p).mp hphysical⟩
  have hsourceCarrier :
      costaArticleExteriorSourceCarrierPoint hHM ε hεscale qext =
        (⟨costaTorusProjection (saddleHorizontalChart.symm q.val), hphysical⟩ :
          CostaPhysicalHoleCarrier ε) := by
    apply Subtype.ext
    rfl
  have hsource :
      costaPhysicalHoleWeightedSourceValue hHM ε hε α u
          (costaArticleExteriorSourceCarrierPoint hHM ε hεscale qext) =
        costaPhysicalHoleWeightedSaddleGraphSourceValue hHM ε hε α u q.val := by
    rw [hsourceCarrier]
    simp [costaPhysicalHoleWeightedSaddleGraphSourceValue, hphysical]
  have hnormalSpeed :
      inner ℝ
          (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
            (costaEuclideanTorusMap p))
          (costaUnitNormal p) = saddleGraphSphereTheta q.val := by
    rw [hposition,
      costaArticleCutoffField_eq_meridian ρ R hρ hgap normalExtension
        costaArticleEndLabel _ hinner,
      costaSphericalMeridianField_saddleGraphPosition,
      hnormal, real_inner_comm]
    rfl
  change costaPhysicalHoleWeightedSourceValue hHM ε hε α u
      (costaArticleExteriorSourceCarrierPoint hHM ε hεscale qext) /
        inner ℝ
          (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
            (costaEuclideanTorusMap p)) (costaUnitNormal p) = _
  rw [hsource, hnormalSpeed]
  rfl

/-- One geometric graph radius works uniformly over the hole scale, source
weight, and every actual weighted source. The source-dependent Costa meridian
map is injective on the full physical-hole domain, including its boundary,
inside that saddle disk. The actual source carrier and closed physical domain
are retained in the statement. -/
theorem exists_costaPhysicalHoleWeightedSaddleGraph_path_injOn_small_physical_region_uniform
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ R : ℝ, 0 < R ∧
      ∀ (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
        (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          Set.InjOn
            (fun q : saddleGraphDomain =>
              costaSphericalMeridianPath (saddleGraphEuclideanPosition q.val)
                (costaPhysicalHoleWeightedSaddleGraphSourceTime hHM ε hε α u q.val))
            {q : saddleGraphDomain |
              ‖q.val‖ < R ∧
                costaTorusProjection (saddleHorizontalChart.symm q.val) ∈
                  costaPhysicalHoleDomain ε} := by
  obtain ⟨R, hR, hlocal⟩ := costaIndex_saddleGraph_small_slope_height_bounds
  refine ⟨R, hR, ?_⟩
  intro ε hε α u
  let Φ : saddleGraphDomain → GraphAmbient := fun q =>
    costaSphericalMeridianPath (saddleGraphEuclideanPosition q.val)
      (costaPhysicalHoleWeightedSaddleGraphSourceTime hHM ε hε α u q.val)
  have hstrict := costaIndex_saddleGraph_ambientRadius_strictMonoOn_ray hlocal
  intro q hq w hw heq
  change Φ q = Φ w at heq
  rcases hq with ⟨hqsmall, hqphysical⟩
  rcases hw with ⟨hwsmall, hwphysical⟩
  have hq0 : q.val ≠ 0 := by
    intro hzero
    have hmem := hqphysical
    have hmem' : costaTorusProjection omega ∈ costaPhysicalHoleDomain ε := by
      simpa [hzero, saddleHorizontalChart_symm_zero] using hmem
    exact costaPhysicalHoleDomain_saddle_not_mem ε hε hmem'
  have hw0 : w.val ≠ 0 := by
    intro hzero
    have hmem := hwphysical
    have hmem' : costaTorusProjection omega ∈ costaPhysicalHoleDomain ε := by
      simpa [hzero, saddleHorizontalChart_symm_zero] using hmem
    exact costaPhysicalHoleDomain_saddle_not_mem ε hε hmem'
  let xq : GraphAmbient := saddleGraphEuclideanPosition q.val
  let xw : GraphAmbient := saddleGraphEuclideanPosition w.val
  let tq := costaPhysicalHoleWeightedSaddleGraphSourceTime hHM ε hε α u q.val
  let tw := costaPhysicalHoleWeightedSaddleGraphSourceTime hHM ε hε α u w.val
  have hxq : xq ≠ 0 := by
    exact saddleGraphEuclideanPosition_ne_zero q.val hq0
  have hxw : xw ≠ 0 := by
    exact saddleGraphEuclideanPosition_ne_zero w.val hw0
  have hpositionQ : (graphAmbientEquiv.symm xq).1 = q.val := by
    simp [xq, saddleGraphEuclideanPosition]
  have hpositionW : (graphAmbientEquiv.symm xw).1 = w.val := by
    simp [xw, saddleGraphEuclideanPosition]
  have hhorizontal := congrArg
    (fun y : GraphAmbient => (graphAmbientEquiv.symm y).1) heq
  rw [costaSphericalMeridianPath_graphHorizontal,
    costaSphericalMeridianPath_graphHorizontal] at hhorizontal
  rw [hpositionQ, hpositionW] at hhorizontal
  let scaleQ := costaMeridianHorizontalScale xq tq
  let scaleW := costaMeridianHorizontalScale xw tw
  have hscaleQ : 0 < scaleQ := by
    have hden := costaMeridianDenominator_pos xq hxq tq
    have hxnorm : 0 < ‖xq‖ := norm_pos_iff.mpr hxq
    dsimp [scaleQ, costaMeridianHorizontalScale]
    exact div_pos (by positivity) hden
  have hscaleW : 0 < scaleW := by
    have hden := costaMeridianDenominator_pos xw hxw tw
    have hwnorm : 0 < ‖xw‖ := norm_pos_iff.mpr hxw
    dsimp [scaleW, costaMeridianHorizontalScale]
    exact div_pos (by positivity) hden
  have hhorizontal' : scaleQ • q.val = scaleW • w.val := by
    simpa [scaleQ, scaleW, tq, tw, xq, xw] using hhorizontal
  let c : ℝ := scaleQ / scaleW
  have hc : 0 < c := div_pos hscaleQ hscaleW
  have hcollinear : w.val = c • q.val := by
    have hmul := congrArg (fun z : ℂ => (scaleW⁻¹ : ℝ) • z) hhorizontal'
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hscaleW.ne', one_smul] at hmul
    calc
      w.val = (scaleW⁻¹ * scaleQ) • q.val := hmul.symm
      _ = c • q.val := by
        congr 1
        dsimp [c]
        rw [div_eq_mul_inv, mul_comm]
  let rQ : ℝ := ‖q.val‖
  let rW : ℝ := ‖w.val‖
  have hrq : 0 < rQ := by exact norm_pos_iff.mpr hq0
  have hrw : 0 < rW := by exact norm_pos_iff.mpr hw0
  let e : ℂ := (rQ⁻¹ : ℝ) • q.val
  have he : ‖e‖ = 1 := by
    calc
      ‖e‖ = ‖(rQ⁻¹ : ℝ) • q.val‖ := rfl
      _ = |rQ⁻¹| * ‖q.val‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = rQ⁻¹ * rQ := by rw [abs_of_pos (inv_pos.mpr hrq)]
      _ = 1 := inv_mul_cancel₀ hrq.ne'
  have hqdecomp : q.val = rQ • e := by
    calc
      q.val = (1 : ℝ) • q.val := by simp
      _ = (rQ * rQ⁻¹) • q.val := by rw [mul_inv_cancel₀ hrq.ne']
      _ = rQ • (rQ⁻¹ • q.val) := by rw [← smul_smul]
      _ = rQ • e := by rfl
  have hrad : rW = c * rQ := by
    calc
      rW = ‖w.val‖ := rfl
      _ = ‖c • q.val‖ := by rw [hcollinear]
      _ = |c| * ‖q.val‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = c * rQ := by rw [abs_of_pos hc]
  have hwdecomp : w.val = rW • e := by
    calc
      w.val = c • q.val := hcollinear
      _ = c • (rQ • e) := by rw [hqdecomp]
      _ = (c * rQ) • e := by rw [smul_smul]
      _ = rW • e := by rw [hrad]
  have houtnormsq := congrArg (fun y : GraphAmbient => ‖y‖ ^ 2) heq
  rw [costaSphericalMeridianPath_norm_sq xq tq hxq,
    costaSphericalMeridianPath_norm_sq xw tw hxw] at houtnormsq
  have hgraphnorm : ‖xq‖ = ‖xw‖ := by
    nlinarith [norm_nonneg xq, norm_nonneg xw]
  have hgraphnorm' :
      ‖saddleGraphEuclideanPosition (rQ • e)‖ =
        ‖saddleGraphEuclideanPosition (rW • e)‖ := by
    calc
      ‖saddleGraphEuclideanPosition (rQ • e)‖ = ‖xq‖ := by
        rw [← hqdecomp]
      _ = ‖xw‖ := hgraphnorm
      _ = ‖saddleGraphEuclideanPosition (rW • e)‖ := by
        rw [← hwdecomp]
  have hradius : rQ = rW := by
    apply (hstrict e he).injOn ⟨hrq, by simpa [rQ] using hqsmall⟩
      ⟨hrw, by simpa [rW] using hwsmall⟩
    exact hgraphnorm'
  have hval : q.val = w.val := by
    rw [hqdecomp, hwdecomp, hradius]
  exact Subtype.ext hval


end SteklovLean.Costa
