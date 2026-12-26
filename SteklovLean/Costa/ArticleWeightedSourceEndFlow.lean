module

public import SteklovLean.Costa.ArticleCutoffActualSpeed
public import SteklovLean.Costa.ArticleEndSourceTrace
public import SteklovLean.Costa.ArticleWeightedSourceProperness

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option maxHeartbeats 1600000

/-! The actual article flow with time u/θ agrees on each of the three
actual Costa ends with the source-shifted graph in the article. -/
noncomputable section
namespace SteklovLean.Costa

open Set
open scoped Topology RealInnerProductSpace ContDiff NNReal

/-- The point of the punctured physical exterior represented by an actual
regular Weierstrass parameter on an end. -/
def costaArticleExteriorGraphPoint
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hεscale : ε < costaArticleScaleRadius hHM)
    (z : ℂ) (hzreg : z ∈ costaRegularParameters)
    (hdomain : costaTorusProjection z ∈ costaPhysicalHoleDomain ε) :
    CostaArticleExteriorDomain ε := by
  let q : costaRegularTorusOpen :=
    ⟨costaTorusProjection z, (mem_costaRegularTorusDomain z).mpr hzreg⟩
  exact ⟨q, (costaPhysicalHoleDomain_regular_iff hHM ε hεscale q).mp
    (by simpa [q] using hdomain)⟩

theorem costaArticleExteriorGraphPoint_position
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hεscale : ε < costaArticleScaleRadius hHM)
    (z : ℂ) (hzreg : z ∈ costaRegularParameters)
    (hdomain : costaTorusProjection z ∈ costaPhysicalHoleDomain ε) :
    costaEuclideanTorusMap
      (costaArticleExteriorGraphPoint hHM ε hεscale z hzreg hdomain).val =
        costaEuclideanCover z := by
  exact costaEuclideanTorusMap_lift hzreg

theorem costaArticleWeightedSourceTime_eq_trace_div
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (ρ R : ℝ) (normalExtension : CostaAmbient → CostaAmbient)
    (z : ℂ) (γ : ℂ → ℂ) (hzreg : γ z ∈ costaRegularParameters)
    (hdomain : costaTorusProjection (γ z) ∈ costaPhysicalHoleDomain ε)
    (hfield : costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
      (costaEuclideanCover (γ z)) =
        costaArticleEndVelocity costaArticleEndLabel (costaEuclideanCover (γ z)))
    (θ : ℝ)
    (hθ : inner ℝ
      (costaArticleEndVelocity costaArticleEndLabel (costaEuclideanCover (γ z)))
      (costaGaussNormal (γ z)) = θ) :
    costaArticleWeightedSourceTime hHM ε hε hεscale α u
      ρ R normalExtension
      (costaArticleExteriorGraphPoint hHM ε hεscale (γ z) hzreg hdomain) =
        costaArticlePhysicalHoleSourceTrace hHM ε hε α u γ z / θ := by
  let q := costaArticleExteriorGraphPoint hHM ε hεscale (γ z) hzreg hdomain
  have hcarrier : costaArticleExteriorSourceCarrierPoint hHM ε hεscale q =
      ⟨costaTorusProjection (γ z), hdomain⟩ := by
    apply Subtype.ext
    rfl
  have hcover : costaEuclideanCover (γ z) = costaEuclideanTorusMap q.val := by
    exact (costaArticleExteriorGraphPoint_position hHM ε hεscale
      (γ z) hzreg hdomain).symm
  change costaPhysicalHoleWeightedSourceValue hHM ε hε α u
      (costaArticleExteriorSourceCarrierPoint hHM ε hεscale q) /
    inner ℝ
      (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
        (costaEuclideanTorusMap q.val))
      (costaUnitNormal q.val) =
    costaArticlePhysicalHoleSourceTrace hHM ε hε α u γ z / θ
  rw [hcarrier,
    costaArticlePhysicalHoleSourceTrace_of_mem hHM ε hε α u γ z hdomain,
    hcover.symm, hfield,
    costaUnitNormal_eq_costaGaussNormal_of_cover hHM q.val (γ z) hzreg hcover,
    hθ]

private lemma costaEndPlaneCoordinate_pair (w : ℂ) :
    costaEndPlaneCoordinate (WithLp.toLp 2 ![w.re, w.im]) = w := by
  apply Complex.ext <;> simp [costaEndPlaneCoordinate]

lemma costaEndGraphPoint_planar_pair (w : ℂ) :
    costaEndGraphPoint costaPlanarEndHeight (WithLp.toLp 2 ![w.re, w.im]) =
      WithLp.toLp 2 ![w.re, w.im, costaPlanarGraphHeight w] := by
  ext j
  fin_cases j <;> simp [costaEndGraphPoint, costaPlanarEndHeight,
    costaEndPlaneCoordinate_pair]

lemma costaEndGraphPoint_lower_pair (w : ℂ) :
    costaEndGraphPoint costaLowerEndHeight (WithLp.toLp 2 ![w.re, w.im]) =
      WithLp.toLp 2 ![w.re, w.im, costaHalfGraphHeight w] := by
  ext j
  fin_cases j <;> simp [costaEndGraphPoint, costaLowerEndHeight,
    costaEndPlaneCoordinate_pair]

lemma costaEndGraphPoint_upper_pair (w : ℂ) :
    costaEndGraphPoint costaUpperEndHeight (WithLp.toLp 2 ![w.re, w.im]) =
      WithLp.toLp 2 ![w.re, w.im, costaUpperGraphHeight w] := by
  ext j
  fin_cases j <;> simp [costaEndGraphPoint, costaUpperEndHeight,
    costaEndPlaneCoordinate_pair]

theorem exists_costaArticleEndGraphParameter_labels :
    ∃ T : ℝ, 0 < T ∧ ∀ w : ℂ, T ≤ ‖w‖ →
      costaArticleEndLabel (costaEuclideanCover (costaPlanarGraphParameter w)) = -1 ∧
      costaArticleEndLabel (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement w)) = 1 ∧
      costaArticleEndLabel (costaEuclideanCover (costaUpperGraphParameter w)) = 1 := by
  obtain ⟨Rl, hRl, hlabels⟩ := exists_costaArticleEndLabel_actual_tails
  obtain ⟨Rt, hRt, htails⟩ := exists_costaArticleEndGraph_theta_gt_three_quarters
  let T := max Rl Rt
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨T, hT, ?_⟩
  intro w hw
  have hwlabel : Rl ≤ ‖w‖ := (le_max_left _ _).trans hw
  have hwtail : Rt ≤ ‖w‖ := (le_max_right _ _).trans hw
  obtain ⟨_, hppos, _, _, hlpos, _, _, huPos, _⟩ := htails w hwtail
  let x : CostaEndPlane := WithLp.toLp 2 ![w.re, w.im]
  have hxcoord : costaEndPlaneCoordinate x = w := by
    simpa [x] using costaEndPlaneCoordinate_pair w
  have hxnorm : ‖x‖ = ‖w‖ := by
    have h := costaEndPlaneCoordinate.norm_map x
    rw [hxcoord] at h
    exact h.symm
  have hlabelData := hlabels x (by rw [hxnorm]; exact hwlabel)
  have hgraphP : costaEndGraphPoint costaPlanarEndHeight x =
      WithLp.toLp 2 ![w.re, w.im, costaPlanarGraphHeight w] := by
    simpa [x] using costaEndGraphPoint_planar_pair w
  have hgraphL : costaEndGraphPoint costaLowerEndHeight x =
      WithLp.toLp 2 ![w.re, w.im, costaHalfGraphHeight w] := by
    simpa [x] using costaEndGraphPoint_lower_pair w
  have hgraphU : costaEndGraphPoint costaUpperEndHeight x =
      WithLp.toLp 2 ![w.re, w.im, costaUpperGraphHeight w] := by
    simpa [x] using costaEndGraphPoint_upper_pair w
  have hcoverP : costaEuclideanCover (costaPlanarGraphParameter w) =
      costaEndGraphPoint costaPlanarEndHeight x := hppos.trans hgraphP.symm
  have hcoverL : costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement w) =
      costaEndGraphPoint costaLowerEndHeight x := hlpos.trans hgraphL.symm
  have hcoverU : costaEuclideanCover (costaUpperGraphParameter w) =
      costaEndGraphPoint costaUpperEndHeight x := huPos.trans hgraphU.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hcoverP]
    exact hlabelData.2.1
  · rw [hcoverL]
    exact hlabelData.2.2.2.1
  · rw [hcoverU]
    exact hlabelData.2.2.2.2.2

/-- Exact graph representation of the article variable-time flow on all three
actual Costa ends beyond a prescribed horizontal radius. -/
def costaArticleWeightedSourceFlowRepresentsShiftedEndGraphs
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) (T : ℝ) : Prop :=
  ∀ w : ℂ, T ≤ ‖w‖ →
    ∃ qP qL qU : CostaArticleExteriorDomain ε,
      costaEuclideanTorusMap qP.val =
        costaEuclideanCover (costaPlanarGraphParameter w) ∧
      costaEuclideanTorusMap qL.val =
        costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement w) ∧
      costaEuclideanTorusMap qU.val =
        costaEuclideanCover (costaUpperGraphParameter w) ∧
      costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
        (costaArticleWeightedSourceTime hHM ε hε hεscale α u
          ρ R normalExtension qP) (costaEuclideanTorusMap qP.val) =
        costaEndGraphPoint
          (fun x => costaPlanarEndHeight x -
            costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaPlanarGraphParameter
              (costaEndPlaneCoordinate x) /
            costaArticlePlanarEndTheta (costaEndPlaneCoordinate x))
          (costaEndPlaneCoordinate.symm w) ∧
      costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
        (costaArticleWeightedSourceTime hHM ε hε hεscale α u
          ρ R normalExtension qL) (costaEuclideanTorusMap qL.val) =
        costaEndGraphPoint
          (fun x => costaLowerEndHeight x +
            costaArticlePhysicalHoleSourceTrace hHM ε hε α u
              (fun z => 1 / 2 + costaHalfGraphDisplacement z)
              (costaEndPlaneCoordinate x) /
            costaArticleLowerEndTheta (costaEndPlaneCoordinate x))
          (costaEndPlaneCoordinate.symm w) ∧
      costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
        (costaArticleWeightedSourceTime hHM ε hε hεscale α u
          ρ R normalExtension qU) (costaEuclideanTorusMap qU.val) =
        costaEndGraphPoint
          (fun x => costaUpperEndHeight x +
            costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaUpperGraphParameter
              (costaEndPlaneCoordinate x) /
            costaArticleUpperEndTheta (costaEndPlaneCoordinate x))
          (costaEndPlaneCoordinate.symm w)

/-- A common horizontal threshold represents the actual article flow as the
three source-shifted Costa end graphs for every hole below one fixed scale and
every actual weighted source satisfying the `C ε` bound. The same threshold
also works for the uniform pairwise-separation radius. -/
theorem exists_costaArticleWeightedSourceFlow_actual_end_graphs_uniform
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (C : ℝ) (hC : 0 < C)
    (εbar : ℝ) (hεbarSmall : εbar ≤ 1 / (8 * C))
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension)
    (hspeed : ∀ q : costaRegularTorusOpen,
      (1 / 2 : ℝ) ≤ inner ℝ
        (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
          (costaEuclideanTorusMap q)) (costaUnitNormal q)) :
    ∃ T : ℝ, 0 < T ∧ ∃ D : ℝ, 0 < D ∧
      ∀ (ε : ℝ) (hε : 0 < ε)
        (hεscale : ε < costaArticleScaleRadius hHM)
        (hεsmall : ε < εbar) (α : ℝ≥0)
        (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
        ‖u‖ ≤ C * ε →
          costaArticleWeightedSourceFlowRepresentsShiftedEndGraphs hHM ε hε
            hεscale α u ρ R hρ hgap normalExtension hF T ∧
          costaArticleWeightedSourceEndGraphsDisjointOn hHM ε hε α u D := by
  obtain ⟨Rm, hRm, hsource⟩ :=
    exists_costaArticlePhysicalHoleSourceEndTraceBounds_uniform hHM C εbar
  obtain ⟨Rf, hRf, _, hfields⟩ :=
    exists_costaArticleCutoffField_theta_on_actual_end_graphs
      ρ R hρ hgap normalExtension
  obtain ⟨Rflow, hRflow, hflows⟩ :=
    exists_costaArticleCutoffFlow_regular_end_translations
      ρ R hρ hgap normalExtension hF
  obtain ⟨Rl, hRl, hlabels⟩ := exists_costaArticleEndGraphParameter_labels
  have hεbarSmall3 : εbar ≤ 3 / (8 * C) := by
    calc
      εbar ≤ 1 / (8 * C) := hεbarSmall
      _ ≤ 3 / (8 * C) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨D, hD, hdisjoint⟩ :=
    exists_costaArticleWeightedSourceEndGraphs_pairwise_disjoint_uniform
      hHM C hC εbar hεbarSmall3
  let T := max (max Rm Rf) (max Rflow Rl)
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨T, hT, D, hD, ?_⟩
  intro ε hε hεscale hεsmall α u hnorm
  have hdisjointHere := hdisjoint ε hε hεscale hεsmall α u hnorm
  have hflowRep : costaArticleWeightedSourceFlowRepresentsShiftedEndGraphs
      hHM ε hε hεscale α u ρ R hρ hgap normalExtension hF T := by
    change ∀ w : ℂ, T ≤ ‖w‖ →
      ∃ qP qL qU : CostaArticleExteriorDomain ε,
        costaEuclideanTorusMap qP.val =
          costaEuclideanCover (costaPlanarGraphParameter w) ∧
        costaEuclideanTorusMap qL.val =
          costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement w) ∧
        costaEuclideanTorusMap qU.val =
          costaEuclideanCover (costaUpperGraphParameter w) ∧
        costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
          (costaArticleWeightedSourceTime hHM ε hε hεscale α u
            ρ R normalExtension qP) (costaEuclideanTorusMap qP.val) =
          costaEndGraphPoint
            (fun x => costaPlanarEndHeight x -
              costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaPlanarGraphParameter
                (costaEndPlaneCoordinate x) /
              costaArticlePlanarEndTheta (costaEndPlaneCoordinate x))
            (costaEndPlaneCoordinate.symm w) ∧
        costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
          (costaArticleWeightedSourceTime hHM ε hε hεscale α u
            ρ R normalExtension qL) (costaEuclideanTorusMap qL.val) =
          costaEndGraphPoint
            (fun x => costaLowerEndHeight x +
              costaArticlePhysicalHoleSourceTrace hHM ε hε α u
                (fun z => 1 / 2 + costaHalfGraphDisplacement z)
                (costaEndPlaneCoordinate x) /
              costaArticleLowerEndTheta (costaEndPlaneCoordinate x))
            (costaEndPlaneCoordinate.symm w) ∧
        costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
          (costaArticleWeightedSourceTime hHM ε hε hεscale α u
            ρ R normalExtension qU) (costaEuclideanTorusMap qU.val) =
          costaEndGraphPoint
            (fun x => costaUpperEndHeight x +
              costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaUpperGraphParameter
                (costaEndPlaneCoordinate x) /
              costaArticleUpperEndTheta (costaEndPlaneCoordinate x))
            (costaEndPlaneCoordinate.symm w)
    intro w hw
    have hwM : Rm ≤ ‖w‖ := (le_max_left _ _).trans ((le_max_left _ _).trans hw)
    have hwF : Rf ≤ ‖w‖ := (le_max_right _ _).trans ((le_max_left _ _).trans hw)
    have hwFlow : Rflow ≤ ‖w‖ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hw)
    have hwLabel : Rl ≤ ‖w‖ := (le_max_right _ _).trans ((le_max_right _ _).trans hw)
    obtain ⟨⟨hdomainP, hdomainL, hdomainU⟩, _⟩ :=
      hsource ε hε hεscale hεsmall.le α u hnorm w hwM
    obtain ⟨hfieldP, hregP, hposP, hthetaP, hfieldL, hregL, hposL, hthetaL,
      hfieldU, hregU, hposU, hthetaU⟩ := hfields w hwF
    obtain ⟨hlabelP, hlabelL, hlabelU⟩ := hlabels w hwLabel
    let zP := costaPlanarGraphParameter w
    let zL := (1 / 2 : ℂ) + costaHalfGraphDisplacement w
    let zU := costaUpperGraphParameter w
    let qP := costaArticleExteriorGraphPoint hHM ε hεscale zP hregP hdomainP
    let qL := costaArticleExteriorGraphPoint hHM ε hεscale zL hregL hdomainL
    let qU := costaArticleExteriorGraphPoint hHM ε hεscale zU hregU hdomainU
    have hpairP : inner ℝ
        (costaArticleEndVelocity costaArticleEndLabel
          (costaEuclideanCover (costaPlanarGraphParameter w)))
        (costaGaussNormal (costaPlanarGraphParameter w)) =
          costaArticlePlanarEndTheta w := by
      change inner ℝ
        (costaArticleEndLabel
          (costaEuclideanCover (costaPlanarGraphParameter w)) • costaVerticalUnitDirection)
        (costaGaussNormal (costaPlanarGraphParameter w)) = _
      rw [hlabelP]
      simp [costaArticlePlanarEndTheta]
    have hpairL : inner ℝ
        (costaArticleEndVelocity costaArticleEndLabel
          (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement w)))
        (costaGaussNormal (1 / 2 + costaHalfGraphDisplacement w)) =
          costaArticleLowerEndTheta w := by
      change inner ℝ
        (costaArticleEndLabel
          (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement w)) •
            costaVerticalUnitDirection)
        (costaGaussNormal (1 / 2 + costaHalfGraphDisplacement w)) = _
      rw [hlabelL]
      simp [costaArticleLowerEndTheta]
    have hpairU : inner ℝ
        (costaArticleEndVelocity costaArticleEndLabel
          (costaEuclideanCover (costaUpperGraphParameter w)))
        (costaGaussNormal (costaUpperGraphParameter w)) =
          costaArticleUpperEndTheta w := by
      change inner ℝ
        (costaArticleEndLabel
          (costaEuclideanCover (costaUpperGraphParameter w)) • costaVerticalUnitDirection)
        (costaGaussNormal (costaUpperGraphParameter w)) = _
      rw [hlabelU]
      simp [costaArticleUpperEndTheta]
    have htimeP := costaArticleWeightedSourceTime_eq_trace_div
      hHM ε hε hεscale α u ρ R normalExtension w costaPlanarGraphParameter
      hregP hdomainP hfieldP (costaArticlePlanarEndTheta w) hpairP
    have htimeL := costaArticleWeightedSourceTime_eq_trace_div
      hHM ε hε hεscale α u ρ R normalExtension w
      (fun z => 1 / 2 + costaHalfGraphDisplacement z) hregL hdomainL hfieldL
      (costaArticleLowerEndTheta w) hpairL
    have htimeU := costaArticleWeightedSourceTime_eq_trace_div
      hHM ε hε hεscale α u ρ R normalExtension w costaUpperGraphParameter
      hregU hdomainU hfieldU (costaArticleUpperEndTheta w) hpairU
    have htimePq :
        costaArticleWeightedSourceTime hHM ε hε hεscale α u
          ρ R normalExtension qP =
          costaArticlePhysicalHoleSourceTrace hHM ε hε α u
            costaPlanarGraphParameter w / costaArticlePlanarEndTheta w := by
      simpa [qP, zP] using htimeP
    have htimeLq :
        costaArticleWeightedSourceTime hHM ε hε hεscale α u
          ρ R normalExtension qL =
          costaArticlePhysicalHoleSourceTrace hHM ε hε α u
            (fun z => 1 / 2 + costaHalfGraphDisplacement z) w /
            costaArticleLowerEndTheta w := by
      simpa [qL, zL] using htimeL
    have htimeUq :
        costaArticleWeightedSourceTime hHM ε hε hεscale α u
          ρ R normalExtension qU =
          costaArticlePhysicalHoleSourceTrace hHM ε hε α u
            costaUpperGraphParameter w / costaArticleUpperEndTheta w := by
      simpa [qU, zU] using htimeU
    have htimeBound (q : CostaArticleExteriorDomain ε) :
        |costaArticleWeightedSourceTime hHM ε hε hεscale α u
          ρ R normalExtension q| ≤ 1 / 4 := by
      have habs := costaArticleWeightedSourceTime_abs_le hHM ε hε hεscale α u
        ρ R normalExtension hspeed C hC.le hnorm q
      have hw := costaArticleSaddleWeight_le_one hHM
        (costaArticleExteriorSourceCarrierPoint hHM ε hεscale q).val
      have hCε : 0 ≤ C * ε := mul_nonneg hC.le hε.le
      have hw' : costaPhysicalHoleWeight hHM ε
          (costaArticleExteriorSourceCarrierPoint hHM ε hεscale q) ≤ 1 := by
        simpa [costaPhysicalHoleWeight] using hw
      have hweighted := mul_le_mul_of_nonneg_right hw' hCε
      have hεsmall' : ε < 1 / (8 * C) := lt_of_lt_of_le hεsmall hεbarSmall
      have hscaled : ε * (8 * C) < 1 :=
        (lt_div_iff₀ (by positivity : 0 < 8 * C)).mp hεsmall'
      have hsmall' : 2 * (C * ε) < 1 / 4 := by nlinarith [hscaled]
      have hsmall : 2 * (costaPhysicalHoleWeight hHM ε
          (costaArticleExteriorSourceCarrierPoint hHM ε hεscale q) * (C * ε)) < 1 / 4 := by
        exact lt_of_le_of_lt (by nlinarith [hweighted]) hsmall'
      exact habs.trans (le_of_lt hsmall)
    have htimePsmall := htimeBound qP
    have htimeLsmall := htimeBound qL
    have htimeUsmall := htimeBound qU
    obtain ⟨hflowP, _, _, _, _, _⟩ :=
      hflows w hwFlow
        (costaArticleWeightedSourceTime hHM ε hε hεscale α u
          ρ R normalExtension qP) htimePsmall
    obtain ⟨_, hflowL, _, _, _, _⟩ :=
      hflows w hwFlow
        (costaArticleWeightedSourceTime hHM ε hε hεscale α u
          ρ R normalExtension qL) htimeLsmall
    obtain ⟨_, _, hflowU, _, _, _⟩ :=
      hflows w hwFlow
        (costaArticleWeightedSourceTime hHM ε hε hεscale α u
          ρ R normalExtension qU) htimeUsmall
    refine ⟨qP, qL, qU,
      costaArticleExteriorGraphPoint_position hHM ε hεscale zP hregP hdomainP,
      costaArticleExteriorGraphPoint_position hHM ε hεscale zL hregL hdomainL,
      costaArticleExteriorGraphPoint_position hHM ε hεscale zU hregU hdomainU,
      ?_, ?_, ?_⟩
    · calc
        costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
            (costaArticleWeightedSourceTime hHM ε hε hεscale α u
              ρ R normalExtension qP) (costaEuclideanTorusMap qP.val) =
          costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
            (costaArticleWeightedSourceTime hHM ε hε hεscale α u
              ρ R normalExtension qP) (costaEuclideanCover zP) := by
                rw [costaArticleExteriorGraphPoint_position hHM ε hεscale zP hregP hdomainP]
        _ = costaEndGraphPoint
              (fun x => costaPlanarEndHeight x -
                costaArticleWeightedSourceTime hHM ε hε hεscale α u
                  ρ R normalExtension qP)
              (costaEndPlaneCoordinate.symm w) := by
                simpa [zP] using hflowP
        _ = _ := by
              ext j
              fin_cases j <;>
                simp [costaEndGraphPoint, costaEndPlaneCoordinate.apply_symm_apply,
                  htimePq]
    · calc
        costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
            (costaArticleWeightedSourceTime hHM ε hε hεscale α u
              ρ R normalExtension qL) (costaEuclideanTorusMap qL.val) =
          costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
            (costaArticleWeightedSourceTime hHM ε hε hεscale α u
              ρ R normalExtension qL) (costaEuclideanCover zL) := by
                rw [costaArticleExteriorGraphPoint_position hHM ε hεscale zL hregL hdomainL]
        _ = costaEndGraphPoint
              (fun x => costaLowerEndHeight x +
                costaArticleWeightedSourceTime hHM ε hε hεscale α u
                  ρ R normalExtension qL)
              (costaEndPlaneCoordinate.symm w) := by
                simpa [zL] using hflowL
        _ = _ := by
              ext j
              fin_cases j <;>
                simp [costaEndGraphPoint, costaEndPlaneCoordinate.apply_symm_apply,
                  htimeLq]
    · calc
        costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
            (costaArticleWeightedSourceTime hHM ε hε hεscale α u
              ρ R normalExtension qU) (costaEuclideanTorusMap qU.val) =
          costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
            (costaArticleWeightedSourceTime hHM ε hε hεscale α u
              ρ R normalExtension qU) (costaEuclideanCover zU) := by
                rw [costaArticleExteriorGraphPoint_position hHM ε hεscale zU hregU hdomainU]
        _ = costaEndGraphPoint
              (fun x => costaUpperEndHeight x +
                costaArticleWeightedSourceTime hHM ε hε hεscale α u
                  ρ R normalExtension qU)
              (costaEndPlaneCoordinate.symm w) := by
                simpa [zU] using hflowU
        _ = _ := by
              ext j
              fin_cases j <;>
                simp [costaEndGraphPoint, costaEndPlaneCoordinate.apply_symm_apply,
                  htimeUq]
  exact ⟨hflowRep, hdisjointHere⟩

/-- On one common tail, the actual article flow with time u/θ takes each
actual Costa end to precisely its source-shifted graph. The three source-shifted
graphs are pairwise disjoint on a (possibly larger) common tail. -/
theorem exists_costaArticleWeightedSourceFlow_actual_end_graphs
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (C : ℝ) (hC : 0 < C) (hεsmall : ε < 1 / (8 * C))
    (hnorm : ‖u‖ ≤ C * ε)
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension)
    (hspeed : ∀ q : costaRegularTorusOpen,
      (1 / 2 : ℝ) ≤ inner ℝ
        (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
          (costaEuclideanTorusMap q)) (costaUnitNormal q)) :
    ∃ T : ℝ, 0 < T ∧
      (∀ w : ℂ, T ≤ ‖w‖ →
        ∃ qP qL qU : CostaArticleExteriorDomain ε,
          costaEuclideanTorusMap qP.val =
            costaEuclideanCover (costaPlanarGraphParameter w) ∧
          costaEuclideanTorusMap qL.val =
            costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement w) ∧
          costaEuclideanTorusMap qU.val =
            costaEuclideanCover (costaUpperGraphParameter w) ∧
          costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
            (costaArticleWeightedSourceTime hHM ε hε hεscale α u
              ρ R normalExtension qP) (costaEuclideanTorusMap qP.val) =
            costaEndGraphPoint
              (fun x => costaPlanarEndHeight x -
                costaArticlePhysicalHoleSourceTrace hHM ε hε α u
                  costaPlanarGraphParameter (costaEndPlaneCoordinate x) /
                costaArticlePlanarEndTheta (costaEndPlaneCoordinate x))
              (costaEndPlaneCoordinate.symm w) ∧
          costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
            (costaArticleWeightedSourceTime hHM ε hε hεscale α u
              ρ R normalExtension qL) (costaEuclideanTorusMap qL.val) =
            costaEndGraphPoint
              (fun x => costaLowerEndHeight x +
                costaArticlePhysicalHoleSourceTrace hHM ε hε α u
                  (fun z => 1 / 2 + costaHalfGraphDisplacement z)
                  (costaEndPlaneCoordinate x) /
                costaArticleLowerEndTheta (costaEndPlaneCoordinate x))
              (costaEndPlaneCoordinate.symm w) ∧
          costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
            (costaArticleWeightedSourceTime hHM ε hε hεscale α u
              ρ R normalExtension qU) (costaEuclideanTorusMap qU.val) =
            costaEndGraphPoint
              (fun x => costaUpperEndHeight x +
                costaArticlePhysicalHoleSourceTrace hHM ε hε α u
                  costaUpperGraphParameter (costaEndPlaneCoordinate x) /
                costaArticleUpperEndTheta (costaEndPlaneCoordinate x))
              (costaEndPlaneCoordinate.symm w)) ∧
      (∃ D : ℝ, 0 < D ∧
        Disjoint
          (costaEndGraphPoint (fun x => costaPlanarEndHeight x -
            costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaPlanarGraphParameter
              (costaEndPlaneCoordinate x) /
            costaArticlePlanarEndTheta (costaEndPlaneCoordinate x)) ''
              {x : CostaEndPlane | D ≤ ‖x‖})
          (costaEndGraphPoint (fun x => costaLowerEndHeight x +
            costaArticlePhysicalHoleSourceTrace hHM ε hε α u
              (fun z => 1 / 2 + costaHalfGraphDisplacement z)
              (costaEndPlaneCoordinate x) /
            costaArticleLowerEndTheta (costaEndPlaneCoordinate x)) ''
              {x : CostaEndPlane | D ≤ ‖x‖}) ∧
        Disjoint
          (costaEndGraphPoint (fun x => costaPlanarEndHeight x -
            costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaPlanarGraphParameter
              (costaEndPlaneCoordinate x) /
            costaArticlePlanarEndTheta (costaEndPlaneCoordinate x)) ''
              {x : CostaEndPlane | D ≤ ‖x‖})
          (costaEndGraphPoint (fun x => costaUpperEndHeight x +
            costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaUpperGraphParameter
              (costaEndPlaneCoordinate x) /
            costaArticleUpperEndTheta (costaEndPlaneCoordinate x)) ''
              {x : CostaEndPlane | D ≤ ‖x‖}) ∧
        Disjoint
          (costaEndGraphPoint (fun x => costaLowerEndHeight x +
            costaArticlePhysicalHoleSourceTrace hHM ε hε α u
              (fun z => 1 / 2 + costaHalfGraphDisplacement z)
              (costaEndPlaneCoordinate x) /
            costaArticleLowerEndTheta (costaEndPlaneCoordinate x)) ''
              {x : CostaEndPlane | D ≤ ‖x‖})
          (costaEndGraphPoint (fun x => costaUpperEndHeight x +
            costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaUpperGraphParameter
              (costaEndPlaneCoordinate x) /
            costaArticleUpperEndTheta (costaEndPlaneCoordinate x)) ''
              {x : CostaEndPlane | D ≤ ‖x‖})) := by
  obtain ⟨T, hT, D, hD, huniform⟩ :=
    exists_costaArticleWeightedSourceFlow_actual_end_graphs_uniform
      hHM C hC (1 / (8 * C)) le_rfl
      ρ R hρ hgap normalExtension hF hspeed
  have hdata := huniform ε hε hεscale hεsmall α u hnorm
  refine ⟨T, hT, ?_, ⟨D, hD, ?_⟩⟩
  · simpa [costaArticleWeightedSourceFlowRepresentsShiftedEndGraphs] using hdata.1
  · simpa [costaArticleWeightedSourceEndGraphsDisjointOn] using hdata.2


end SteklovLean.Costa
