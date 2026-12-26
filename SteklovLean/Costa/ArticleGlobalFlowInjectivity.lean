module

public import SteklovLean.Costa.ArticleCompactCutoffFlowInjectivity
public import SteklovLean.Costa.ArticleNormalChartTransversality

@[expose] public section

set_option maxHeartbeats 5000000

/-! Global injectivity of the actual weighted-source cutoff flow by gluing the
uniform saddle, compact-middle, and three-end results. -/
noncomputable section
namespace SteklovLean.Costa

open Set
open scoped Topology RealInnerProductSpace NNReal ContDiff

/-- Fixed-field compact-core injection also covers the empty core, where the
restricted-domain statement is vacuous. -/
theorem exists_costaArticleWeightedSourceFlow_injOn_on_compact_core_of_fixed_field_allow_empty
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (K : Set costaRegularTorusOpen) (hK : IsCompact K)
    (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hKr₀ : ∀ q ∈ K, r₀ ≤ ‖costaEuclideanTorusMap q‖)
    (C : ℝ) (hC : 0 ≤ C)
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension)
    (hspeed : ∀ q : costaRegularTorusOpen,
      (1 / 2 : ℝ) ≤ inner ℝ
        (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
          (costaEuclideanTorusMap q)) (costaUnitNormal q)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ r₀ ∧
      ∃ hε₀scale : ε₀ ≤ costaArticleScaleRadius hHM,
        ∀ ε (hε : 0 < ε) (hεsmall : ε < ε₀) (α : ℝ≥0)
          (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          ‖u‖ ≤ C * ε →
          Set.InjOn
            (costaArticleWeightedSourceActualFlowMap hHM ε hε
              (lt_of_lt_of_le hεsmall hε₀scale) α u
              ρ R hρ hgap normalExtension hF)
            {q : CostaArticleExteriorDomain ε | q.val ∈ K} := by
  by_cases hKne : K.Nonempty
  · obtain ⟨ε₀, hε₀, hε₀r, hε₀scale, hinj⟩ :=
      exists_costaArticleWeightedSourceFlow_injOn_on_compact_core_of_fixed_field
        hHM K hK hKne r₀ hr₀ hKr₀ C hC ρ R hρ hgap normalExtension hF hspeed
    exact ⟨ε₀, hε₀, hε₀r, hε₀scale, hinj⟩
  · let ε₀ := min r₀ (costaArticleScaleRadius hHM)
    have hscale : 0 < costaArticleScaleRadius hHM := costaArticleScaleRadius_pos hHM
    have hε₀ : 0 < ε₀ := lt_min hr₀ hscale
    have hε₀r : ε₀ ≤ r₀ := min_le_left _ _
    have hε₀scale : ε₀ ≤ costaArticleScaleRadius hHM := min_le_right _ _
    refine ⟨ε₀, hε₀, hε₀r, hε₀scale, ?_⟩
    intro ε hε hεsmall α u hnorm q hq r hr hcollision
    exact (hKne ⟨q.val, hq⟩).elim

/-- For every actual weighted source satisfying the article `C ε` estimate,
the actual variable-time cutoff flow is globally injective once the hole is
small enough. The proof glues a uniform saddle sublevel, a compact annulus
away from the saddle, and the uniform three-end tails. All pieces use the
same prescribed cutoff field and its explicit positive normal-speed bound. -/
theorem exists_costaArticleWeightedSourceActualFlowMap_injective_global_of_fixed_field
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (C : ℝ) (hC : 0 < C)
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension)
    (hspeed : ∀ q : costaRegularTorusOpen,
      (1 / 2 : ℝ) ≤ inner ℝ
        (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
          (costaEuclideanTorusMap q)) (costaUnitNormal q)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ε₀ ≤ costaArticleScaleRadius hHM ∧
      ε₀ ≤ 1 / (8 * C) ∧
      ∀ ε (hε : 0 < ε) (hεscale : ε < costaArticleScaleRadius hHM)
        (_hεsmall : ε < ε₀) (α : ℝ≥0)
        (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
        ‖u‖ ≤ C * ε →
        Function.Injective
          (costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
            ρ R hρ hgap normalExtension hF) := by
  obtain ⟨δnear, hδnear, hnear⟩ :=
    exists_uniform_costaPhysicalHoleWeightedArticleFlow_injOn_near_saddle_position
      hHM ρ R hρ hgap normalExtension hF
  obtain ⟨Ktail, hKtail, S, hS, hinjTail⟩ :=
    exists_costaArticleWeightedSourceActualFlowMap_injective_at_infinity_uniform
      hHM C hC (1 / (8 * C)) (le_rfl) ρ R hρ hgap normalExtension hF hspeed
  obtain ⟨Ksource, hKsource, hsource⟩ :=
    exists_costa_compact_core_source_recovery S
  let Kcore : Set costaRegularTorusOpen := Ktail ∪ Ksource
  have hKcore : IsCompact Kcore := hKtail.union hKsource
  obtain ⟨Mraw, hMraw⟩ := hKcore.exists_bound_of_continuousOn
    (continuous_norm.comp contMDiff_costaEuclideanTorusMap.continuous).continuousOn
  let M : ℝ := max Mraw 0
  have hMnonneg : 0 ≤ M := by dsimp [M]; exact le_max_right _ _
  have hMcore (q : costaRegularTorusOpen) (hq : q ∈ Kcore) :
      ‖costaEuclideanTorusMap q‖ ≤ M := by
    dsimp [M]
    have h := hMraw q hq
    have h' : |‖costaEuclideanTorusMap q‖| ≤ Mraw := by
      simpa only [Function.comp_apply, Real.norm_eq_abs] using h
    rw [abs_of_nonneg (norm_nonneg _)] at h'
    exact h'.trans (le_max_left Mraw 0)
  let rNear : ℝ := min δnear (ρ / 2)
  have hrNear : 0 < rNear := lt_min hδnear (by positivity)
  have hrNearDelta : rNear ≤ δnear := min_le_left _ _
  have hrNearRho : rNear ≤ ρ / 2 := min_le_right _ _
  let L : ℝ := max (M + 1) (max S (max ρ rNear))
  have hLM : M + 1 ≤ L := by dsimp [L]; exact le_max_left _ _
  have hLS : S ≤ L := by
    dsimp [L]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hLrho : ρ ≤ L := by
    dsimp [L]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  let A : Set CostaAmbient := {x | rNear ≤ ‖x‖ ∧ ‖x‖ ≤ L}
  have hAclosed : IsClosed A := by
    change IsClosed ({x : CostaAmbient | rNear ≤ ‖x‖} ∩
      {x : CostaAmbient | ‖x‖ ≤ L})
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hAsub : A ⊆ Metric.closedBall (0 : CostaAmbient) L := by
    intro x hx
    change dist x 0 ≤ L
    simpa only [dist_zero_right] using hx.2
  have hAcompact : IsCompact A :=
    (isCompact_closedBall (0 : CostaAmbient) L).of_isClosed_subset hAclosed hAsub
  let Kmid : Set costaRegularTorusOpen := costaEuclideanTorusMap ⁻¹' A
  have hKmid : IsCompact Kmid :=
    isCompact_costaEuclideanTorusMap_preimage hAcompact
  have hKmidlower (q : costaRegularTorusOpen) (hq : q ∈ Kmid) :
      rNear ≤ ‖costaEuclideanTorusMap q‖ := by
    have hqA : costaEuclideanTorusMap q ∈ A := hq
    change rNear ≤ ‖costaEuclideanTorusMap q‖ ∧
      ‖costaEuclideanTorusMap q‖ ≤ L at hqA
    exact hqA.1
  have hKmidupper (q : costaRegularTorusOpen) (hq : q ∈ Kmid) :
      ‖costaEuclideanTorusMap q‖ ≤ L := by
    have hqA : costaEuclideanTorusMap q ∈ A := hq
    change rNear ≤ ‖costaEuclideanTorusMap q‖ ∧
      ‖costaEuclideanTorusMap q‖ ≤ L at hqA
    exact hqA.2
  obtain ⟨εmid, hεmid, hεmidr, hεmidscale, hinjMid⟩ :=
    exists_costaArticleWeightedSourceFlow_injOn_on_compact_core_of_fixed_field_allow_empty
      hHM Kmid hKmid rNear hrNear hKmidlower C hC.le
      ρ R hρ hgap normalExtension hF hspeed

  obtain ⟨B, hB, hflowLipschitz⟩ :=
    costaArticleCutoffFlowAmbientMap_time_distance_bound
      ρ R hρ hgap normalExtension hF
  let D : ℝ := 6 * B * costaArticleScaleRadius hHM * C
  have hBpos : 0 < B := lt_of_lt_of_le (by norm_num) hB
  have hscale : 0 < costaArticleScaleRadius hHM := costaArticleScaleRadius_pos hHM
  have hD : 0 < D := by
    dsimp [D]
    positivity
  let εdisp : ℝ := 1 / (2 * D)
  have hεdisp : 0 < εdisp := by dsimp [εdisp]; positivity
  let εbar : ℝ := 1 / (8 * C)
  have hεbar : 0 < εbar := by dsimp [εbar]; positivity
  let ε₀ : ℝ := min εmid (min εdisp εbar)
  have hε₀ : 0 < ε₀ := lt_min hεmid (lt_min hεdisp hεbar)
  have hε₀mid : ε₀ ≤ εmid := min_le_left _ _
  have hε₀disp : ε₀ ≤ εdisp :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hε₀bar : ε₀ ≤ εbar :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hε₀scale : ε₀ ≤ costaArticleScaleRadius hHM :=
    hε₀mid.trans hεmidscale

  refine ⟨ε₀, hε₀, hε₀scale, ?_, ?_⟩
  · exact hε₀bar
  · intro ε hε hεscale hεsmall α u hnorm
    have hεmid' : ε < εmid := lt_of_lt_of_le hεsmall hε₀mid
    have hεbar' : ε < εbar := lt_of_lt_of_le hεsmall hε₀bar
    have hεdisp' : ε < εdisp := lt_of_lt_of_le hεsmall hε₀disp
    have hDε : D * ε < 1 / 2 := by
      dsimp [εdisp] at hεdisp'
      have hmul : ε * (2 * D) < 1 :=
        (lt_div_iff₀ (by positivity : 0 < 2 * D)).mp hεdisp'
      dsimp [D]
      nlinarith

    have hdisplacement (q : CostaArticleExteriorDomain ε) :
        dist
          (costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
            ρ R hρ hgap normalExtension hF q)
          (costaEuclideanTorusMap q.val) ≤ D * ε := by
      let x := costaEuclideanTorusMap q.val
      let t := costaArticleWeightedSourceTime hHM ε hε hεscale α u
        ρ R normalExtension q
      have hx : x ≠ 0 := by
        intro hx0
        have hqε := q.property
        change ε ≤ ‖x‖ at hqε
        rw [hx0, norm_zero] at hqε
        exact (not_le_of_gt hε) hqε
      have hzero : costaArticleCutoffFlowAmbientMap ρ R hρ hgap
          normalExtension hF 0 x = x :=
        costaArticleCutoffFlowAmbientMap_zero ρ R hρ hgap normalExtension hF x
      have htime := costaArticleWeightedSourceTime_abs_le hHM ε hε hεscale α u
        ρ R normalExtension hspeed C hC.le hnorm q
      have hweight := costaPhysicalHoleWeight_upper_bound hHM ε
        (costaArticleExteriorSourceCarrierPoint hHM ε hεscale q)
      have hCε : 0 ≤ C * ε := mul_nonneg hC.le hε.le
      have htime' : |t| ≤ 2 * (3 * costaArticleScaleRadius hHM * (C * ε)) := by
        dsimp [t]
        calc
          _ ≤ 2 * (costaPhysicalHoleWeight hHM ε
              (costaArticleExteriorSourceCarrierPoint hHM ε hεscale q) * (C * ε)) := htime
          _ ≤ 2 * (3 * costaArticleScaleRadius hHM * (C * ε)) := by
            nlinarith [mul_le_mul_of_nonneg_right hweight hCε]
      calc
        dist
            (costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
              ρ R hρ hgap normalExtension hF q) x =
          dist (costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF t x)
            (costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF 0 x) := by
              simp [costaArticleWeightedSourceActualFlowMap, t, x, hzero]
        _ ≤ B * |t - 0| := hflowLipschitz x t 0
        _ ≤ B * (2 * (3 * costaArticleScaleRadius hHM * (C * ε))) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          simpa using htime'
        _ = D * ε := by dsimp [D]; ring

    have hnearε := hnear ε hε hεscale α u
    have hmidε := hinjMid ε hε hεmid' α u hnorm

    have htailData (q : CostaArticleExteriorDomain ε) (hq : q.val ∉ Kcore) :
        q.val ∉ Ktail ∧ S ≤ ‖costaTorusHorizontalPosition q.val.val‖ := by
      have hqt : q.val ∉ Ktail := by
        intro hqmem
        exact hq (Or.inl hqmem)
      have hqs : q.val ∉ Ksource := by
        intro hqmem
        exact hq (Or.inr hqmem)
      obtain ⟨hSq, _, _⟩ := hsource q.val hqs
      exact ⟨hqt, hSq⟩

    have htailInj (q r : CostaArticleExteriorDomain ε)
        (hq : q.val ∉ Kcore) (hr : r.val ∉ Kcore)
        (heq : costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
          ρ R hρ hgap normalExtension hF q =
          costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
            ρ R hρ hgap normalExtension hF r) : q = r := by
      obtain ⟨hqtail, hqS⟩ := htailData q hq
      obtain ⟨hrtail, hrS⟩ := htailData r hr
      exact hinjTail ε hε hεscale hεbar' α u hnorm q r hqtail hrtail hqS hrS heq

    have hcoreFar_disjoint (q r : CostaArticleExteriorDomain ε)
        (hqcore : q.val ∈ Kcore) (hrfar : L < ‖costaEuclideanTorusMap r.val‖) :
        costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
            ρ R hρ hgap normalExtension hF q ≠
          costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
            ρ R hρ hgap normalExtension hF r := by
      have hqdisp := hdisplacement q
      have hrdisp := hdisplacement r
      have hqupper :
          ‖costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
              ρ R hρ hgap normalExtension hF q‖ < M + 1 / 2 := by
        have htriangle :
            ‖costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
                ρ R hρ hgap normalExtension hF q‖ ≤
              ‖costaEuclideanTorusMap q.val‖ +
                dist (costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
                  ρ R hρ hgap normalExtension hF q) (costaEuclideanTorusMap q.val) := by
          have hdecomp :
              costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
                  ρ R hρ hgap normalExtension hF q =
                costaEuclideanTorusMap q.val +
                  (costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
                    ρ R hρ hgap normalExtension hF q - costaEuclideanTorusMap q.val) := by
            abel
          rw [hdecomp]
          simpa [dist_eq_norm] using norm_add_le (costaEuclideanTorusMap q.val)
            (costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
              ρ R hρ hgap normalExtension hF q - costaEuclideanTorusMap q.val)
        have hqM := hMcore q.val hqcore
        linarith
      have hrLower :
          M + 1 / 2 <
            ‖costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
                ρ R hρ hgap normalExtension hF r‖ := by
        have htriangle :
            ‖costaEuclideanTorusMap r.val‖ ≤
              ‖costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
                  ρ R hρ hgap normalExtension hF r‖ +
                dist (costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
                  ρ R hρ hgap normalExtension hF r) (costaEuclideanTorusMap r.val) := by
          have hdecomp :
              costaEuclideanTorusMap r.val =
                costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
                    ρ R hρ hgap normalExtension hF r +
                  (costaEuclideanTorusMap r.val -
                    costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
                      ρ R hρ hgap normalExtension hF r) := by
            abel
          calc
            _ = ‖costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
                  ρ R hρ hgap normalExtension hF r +
                (costaEuclideanTorusMap r.val -
                  costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
                    ρ R hρ hgap normalExtension hF r)‖ := congrArg norm hdecomp
            _ ≤ ‖costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
                  ρ R hρ hgap normalExtension hF r‖ +
                ‖costaEuclideanTorusMap r.val -
                  costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
                    ρ R hρ hgap normalExtension hF r‖ := norm_add_le _ _
            _ = ‖costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
                  ρ R hρ hgap normalExtension hF r‖ +
                dist (costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
                  ρ R hρ hgap normalExtension hF r) (costaEuclideanTorusMap r.val) := by
                  rw [dist_eq_norm, norm_sub_rev]
        have hL := hLM
        linarith
      intro heq
      have hnormeq := congrArg (fun x : CostaAmbient => ‖x‖) heq
      rw [hnormeq] at hqupper
      linarith

    have hcrossNear (q r : CostaArticleExteriorDomain ε)
        (hq : ‖costaEuclideanTorusMap q.val‖ ≤ rNear)
        (hr : rNear < ‖costaEuclideanTorusMap r.val‖)
        (heq : costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
          ρ R hρ hgap normalExtension hF q =
          costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
            ρ R hρ hgap normalExtension hF r) : False := by
      let xq := costaEuclideanTorusMap q.val
      let xr := costaEuclideanTorusMap r.val
      let tq := costaArticleWeightedSourceTime hHM ε hε hεscale α u
        ρ R normalExtension q
      let tr := costaArticleWeightedSourceTime hHM ε hε hεscale α u
        ρ R normalExtension r
      have hxq : xq ≠ 0 := by
        intro hx
        have hqε := q.property
        change ε ≤ ‖xq‖ at hqε
        rw [hx, norm_zero] at hqε
        exact (not_le_of_gt hε) hqε
      have hxr : xr ≠ 0 := by
        intro hx
        have hrε := r.property
        change ε ≤ ‖xr‖ at hrε
        rw [hx, norm_zero] at hrε
        exact (not_le_of_gt hε) hrε
      have hqInner : ‖xq‖ ≤ 2 * ρ := by
        dsimp [xq]
        exact (hq.trans hrNearRho).trans (by linarith)
      have hqFlowNorm :
          ‖costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
              ρ R hρ hgap normalExtension hF q‖ = ‖xq‖ := by
        have h := (costaArticleCutoffFlowAmbientMap_norm_behavior
          ρ R hρ hgap normalExtension hF xq hxq tq).1 hqInner
        simpa [costaArticleWeightedSourceActualFlowMap, xq, tq] using h
      have heqNorm := congrArg (fun x : CostaAmbient => ‖x‖) heq
      by_cases hrInner : ‖xr‖ ≤ 2 * ρ
      · have hrFlowNorm :
            ‖costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
                ρ R hρ hgap normalExtension hF r‖ = ‖xr‖ := by
          have h := (costaArticleCutoffFlowAmbientMap_norm_behavior
            ρ R hρ hgap normalExtension hF xr hxr tr).1 hrInner
          simpa [costaArticleWeightedSourceActualFlowMap, xr, tr] using h
        rw [hqFlowNorm, hrFlowNorm] at heqNorm
        have hqsmall : ‖xq‖ ≤ rNear := hq
        have hrlarge : rNear < ‖xr‖ := hr
        linarith
      · have hrFlowOuter :
            2 * ρ < ‖costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
                ρ R hρ hgap normalExtension hF r‖ := by
          have h := (costaArticleCutoffFlowAmbientMap_norm_behavior
            ρ R hρ hgap normalExtension hF xr hxr tr).2 (lt_of_not_ge hrInner)
          simpa [costaArticleWeightedSourceActualFlowMap, xr, tr] using h
        rw [hqFlowNorm] at heqNorm
        have hqsmall : ‖xq‖ ≤ rNear := hq
        have hrNear2 : rNear < 2 * ρ := by
          calc
            rNear ≤ ρ / 2 := hrNearRho
            _ < 2 * ρ := by linarith
        linarith

    intro q r heq
    let pq : ℝ := ‖costaEuclideanTorusMap q.val‖
    let pr : ℝ := ‖costaEuclideanTorusMap r.val‖
    by_cases hqSmall : pq ≤ rNear
    · by_cases hrSmall : pr ≤ rNear
      · have hqNear : ‖costaEuclideanTorusMap q.val‖ ≤ δnear := by
          calc
            _ ≤ rNear := by simpa [pq] using hqSmall
            _ ≤ δnear := hrNearDelta
        have hrNear : ‖costaEuclideanTorusMap r.val‖ ≤ δnear := by
          calc
            _ ≤ rNear := by simpa [pr] using hrSmall
            _ ≤ δnear := hrNearDelta
        exact hnearε hqNear hrNear heq
      · exact (hcrossNear q r (by simpa [pq] using hqSmall)
          (lt_of_not_ge (by simpa [pr] using hrSmall)) heq).elim
    · by_cases hrSmall : pr ≤ rNear
      · exact (hcrossNear r q (by simpa [pr] using hrSmall)
          (lt_of_not_ge (by simpa [pq] using hqSmall)) heq.symm).elim
      · by_cases hqL : pq ≤ L
        · by_cases hrL : pr ≤ L
          · have hqmid : q.val ∈ Kmid := by
              change rNear ≤ ‖costaEuclideanTorusMap q.val‖ ∧
                ‖costaEuclideanTorusMap q.val‖ ≤ L
              exact ⟨le_of_lt (lt_of_not_ge (by simpa [pq] using hqSmall)),
                by simpa [pq] using hqL⟩
            have hrmid : r.val ∈ Kmid := by
              change rNear ≤ ‖costaEuclideanTorusMap r.val‖ ∧
                ‖costaEuclideanTorusMap r.val‖ ≤ L
              exact ⟨le_of_lt (lt_of_not_ge (by simpa [pr] using hrSmall)),
                by simpa [pr] using hrL⟩
            exact hmidε (by simpa using hqmid) (by simpa using hrmid) heq
          · have hrfar : L < pr := lt_of_not_ge hrL
            have hrnotcore : r.val ∉ Kcore := by
              intro hrcore
              have hbound := hMcore r.val hrcore
              dsimp [pr] at hrfar
              linarith
            by_cases hqcore : q.val ∈ Kcore
            · have hne := hcoreFar_disjoint q r hqcore (by simpa [pr] using hrfar)
              exact (hne heq).elim
            · exact htailInj q r hqcore hrnotcore heq
        · have hqfar : L < pq := lt_of_not_ge hqL
          have hqnotcore : q.val ∉ Kcore := by
            intro hqcore
            have hbound := hMcore q.val hqcore
            dsimp [pq] at hqfar
            linarith
          by_cases hrcore : r.val ∈ Kcore
          · have hne := hcoreFar_disjoint r q hrcore (by simpa [pq] using hqfar)
            exact (hne heq.symm).elim
          · exact htailInj q r hqnotcore hrcore heq


end SteklovLean.Costa
