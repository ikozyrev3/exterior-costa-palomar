module

public import SteklovLean.Costa.ActualGTRobinDerivativeTransport
public import SteklovLean.Costa.ExternalObliqueSchauder
public import SteklovLean.Costa.SaddleBoundaryArticleOutwardAdapter

@[expose] public section

/-! The article's complex covering lift determines a curve in the actual
physical-hole frontier.  In the induced flat boundary metric, its speed is
exactly the norm of the derivative of that lift. -/

noncomputable section
namespace SteklovLean.Costa

open Filter Manifold Metric Set
open scoped ContDiff Manifold Topology Bundle

lemma costaActualTorusProjection_lipschitz :
    LipschitzWith 1 costaTorusProjection := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  change ‖((z : CostaParameterTorus) - (w : CostaParameterTorus))‖ ≤ ‖z - w‖
  rw [← QuotientAddGroup.mk_sub]
  exact QuotientAddGroup.norm_mk_le_norm

lemma costaActualRobin_inner_deriv
    {γ : ℝ → ℂ} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) (u : ℂ) :
    deriv (fun s : ℝ => innerSL ℝ u (γ s)) t =
      innerSL ℝ u (deriv γ t) := by
  have h := (innerSL ℝ u).hasFDerivAt.comp t hγ.hasFDerivAt
  have hd := h.hasDerivAt.deriv
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    fderiv_apply_one_eq_deriv] using hd

/-- Turn a smooth complex curve whose quotient projection lies on the genuine
physical-hole frontier into a curve with values in the physical frontier
subtype. -/
def costaPhysicalHoleFrontierCurve (ε : ℝ) (z : ℝ → ℂ)
    (hfront : ∀ s : ℝ,
      costaTorusProjection (z s) ∈ frontier (costaPhysicalHoleDomain ε)) :
    ℝ → CostaPhysicalHoleBoundary ε :=
  fun s => ⟨costaTorusProjection (z s), hfront s⟩

/-- A lifted smooth curve on the physical frontier is a smooth curve in the
actual boundary manifold.  The proof uses the physical level chart supplied
by the boundary atlas and keeps the frontier membership pointwise explicit. -/
lemma contMDiffAt_costaPhysicalHoleFrontierCurve
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (hερ : ε < costaBoundaryAtlasRadius hHM)
    (z : ℝ → ℂ) (hz : ContDiff ℝ ∞ z)
    (hfront : ∀ s : ℝ,
      costaTorusProjection (z s) ∈ frontier (costaPhysicalHoleDomain ε))
    (t : ℝ) :
    letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
      costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
      costaPhysicalBoundary_isManifold hHM ε hε hερ
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (costaPhysicalHoleFrontierCurve ε z hfront) t := by
  letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundary_isManifold hHM ε hε hερ
  let q := costaPhysicalHoleFrontierCurve ε z hfront
  let q₀ := q t
  let c := costaPhysicalBoundaryChart hHM ε hε hερ q₀
  let d := costaBoundaryAmbientFrame hHM ε hε hερ q₀
  have hqchart := (costaBoundaryFrame_properties hHM ε hε hερ q₀).1
  have hqsource : q₀.val ∈ d.source := by
    change q₀.val ∈ d.source at hqchart
    exact hqchart
  have hzM : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ z t :=
    contMDiffAt_iff_contDiffAt.mpr hz.contDiffAt
  have hπz : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞
      (fun s => costaTorusProjection (z s)) t := by
    simpa only [Function.comp_def] using
      (contMDiff_costaTorusProjection (z t)).comp t hzM
  have hcoordPair : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun s => d (costaTorusProjection (z s))) t := by
    have hdAt : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ d q₀.val :=
      (costaBoundaryFrame_properties hHM ε hε hερ q₀).2.2.1.contMDiffAt
        (d.open_source.mem_nhds hqsource)
    simpa only [Function.comp_def] using hdAt.comp t hπz
  have hcoord : ContDiffAt ℝ ∞
      (fun s => (d (costaTorusProjection (z s))).2) t := by
    have hpair := contMDiffAt_iff_contDiffAt.mp hcoordPair
    exact contDiff_snd.contDiffAt.comp t hpair
  have hqcont : ContinuousAt q t := by
    have hval : Continuous (fun s => costaTorusProjection (z s)) :=
      (contMDiff_costaTorusProjection.continuous.comp hz.continuous)
    exact (hval.subtype_mk hfront).continuousAt
  have hnear : ∀ᶠ s : ℝ in 𝓝 t, q s ∈ c.source :=
    hqcont.eventually (c.open_source.mem_nhds hqchart)
  have hcoordEq :
      (extChartAt 𝓘(ℝ, ℝ) q₀ ∘ q ∘ (extChartAt 𝓘(ℝ, ℝ) t).symm) =ᶠ[𝓝 t]
        (fun s => (d (costaTorusProjection (z s))).2) := by
    filter_upwards [hnear] with s hs
    have hdomain : (extChartAt 𝓘(ℝ, ℝ) t).symm s = s := by
      rfl
    have hchart : extChartAt 𝓘(ℝ, ℝ) q₀ (q s) = c (q s) := by
      change (c.extend 𝓘(ℝ, ℝ)) (q s) = c (q s)
      rw [OpenPartialHomeomorph.extend_coe]
      simp only [modelWithCornersSelf_coe, Function.comp_apply, id_eq]
    have hcoordValue : c (q s) = (d (costaTorusProjection (z s))).2 := by
      rfl
    change extChartAt 𝓘(ℝ, ℝ) q₀ (q ((extChartAt 𝓘(ℝ, ℝ) t).symm s)) = _
    rw [hdomain, hchart]
    exact hcoordValue
  have hchartCoord : ContDiffAt ℝ ∞
      (extChartAt 𝓘(ℝ, ℝ) q₀ ∘ q ∘ (extChartAt 𝓘(ℝ, ℝ) t).symm) t :=
    hcoord.congr_of_eventuallyEq hcoordEq.symm
  apply contMDiffAt_iff.mpr
  refine ⟨hqcont, ?_⟩
  simpa [q, q₀, costaPhysicalHoleFrontierCurve, extChartAt_self_apply,
    chartAt_self_eq] using
    hchartCoord.contDiffWithinAt

/-- The norm of the actual induced-flat boundary tangent of the subtype
curve is the speed of its complex covering lift.  This is the geometric speed
bridge needed before applying the article's Robin derivative transport. -/
theorem costaPhysicalHoleFrontierCurve_speed_eq_lift_deriv_norm
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (hερ : ε < costaBoundaryAtlasRadius hHM)
    (z : ℝ → ℂ) (hz : ContDiff ℝ ∞ z)
    (hfront : ∀ s : ℝ,
      costaTorusProjection (z s) ∈ frontier (costaPhysicalHoleDomain ε))
    (t : ℝ) :
    letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
      costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
      costaPhysicalBoundary_isManifold hHM ε hε hερ
    letI := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
    ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (costaPhysicalHoleFrontierCurve ε z hfront) t 1‖ = ‖deriv z t‖ := by
  letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundary_isManifold hHM ε hε hερ
  letI := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
  let q := costaPhysicalHoleFrontierCurve ε z hfront
  let q₀ := q t
  obtain ⟨p, hp, hproj⟩ := isLocalHomeomorph_costaTorusProjection (z t)
  have hpz : p (z t) = q₀.val := by
    change p (z t) = costaTorusProjection (z t)
    exact congrFun hproj.symm (z t)
  have htarget : q₀.val ∈ p.target := hpz ▸ p.map_source hp
  let L : CostaPhysicalHoleBoundary ε → ℂ := fun r => p.symm r.val
  have hL : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ L q₀ := by
    have hInv := contMDiffAt_costa_cover_inverse p hproj.symm q₀.val htarget
    have hinc := (contMDiff_costaPhysicalBoundary_inclusion hHM ε hε hερ) q₀
    simpa only [L, Function.comp_def] using hInv.comp q₀ hinc
  have hprojNear : ∀ᶠ r : CostaPhysicalHoleBoundary ε in 𝓝 q₀,
      costaTorusProjection (L r) = r.val := by
    have hnear := continuousAt_subtype_val.eventually (p.open_target.mem_nhds htarget)
    filter_upwards [hnear] with r hr
    calc
      costaTorusProjection (p.symm r.val) = p (p.symm r.val) := by rw [hproj]
      _ = r.val := p.right_inv hr
  have hqdiff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q t :=
    (contMDiffAt_costaPhysicalHoleFrontierCurve hHM ε hε hερ z hz hfront t).mdifferentiableAt
      (by simp)
  have hspeed := costaBoundaryFlat_lift_curve_speed hHM ε hε hερ q L t
    hqdiff hL hprojNear
  have hLiftEq : (L ∘ q) =ᶠ[𝓝 t] z := by
    have hnear := hz.continuous.continuousAt.eventually
      (p.open_source.mem_nhds hp)
    filter_upwards [hnear] with s hs
    calc
      p.symm (costaTorusProjection (z s)) = p.symm (p (z s)) := by rw [hproj]
      _ = z s := p.left_inv hs
  have hderivEq : deriv (L ∘ q) t = deriv z t := hLiftEq.deriv_eq
  have hnormDeriv : ∀ f : ℝ → ℂ,
      ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) f t 1‖ = ‖deriv f t‖ := by
    intro f
    rw [mfderiv_eq_fderiv, norm_tangentSpace_vectorSpace]
    exact congrArg norm (fderiv_apply_one_eq_deriv (f := f) (x := t))
  calc
    ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q t 1‖ =
        ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (L ∘ q) t 1‖ := hspeed.symm
    _ = ‖deriv (L ∘ q) t‖ := hnormDeriv (L ∘ q)
    _ = ‖deriv z t‖ := congrArg norm hderivEq


/-- The article parameter has the positive orientation of the canonical unit
tangent on the actual physical-hole frontier. Consequently, pulling back any
`C¹` scalar boundary datum along the genuine subtype curve satisfies the exact
arclength chain rule, with speed measured in the induced flat metric. -/
theorem costaPhysicalHoleBoundary_article_curve_arclength_chain_rule
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ > 0, ∀ ε : ℝ, (hε : 0 < ε) → (hεsmall : ε < ε₀) →
      ∀ y : ℂ, ‖y‖ = 1 →
        ∃ hεnormal : ε < costaBoundaryNormalRadius hHM,
          letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
            costaPhysicalBoundaryChartedSpace hHM ε hε
              (hεnormal.trans_le (costaBoundaryNormalRadius_le hHM))
          letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
            costaPhysicalBoundary_isManifold hHM ε hε
              (hεnormal.trans_le (costaBoundaryNormalRadius_le hHM))
          ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
            (∀ t : ℝ,
              radius t ∈ Ioo (1 / 2) (3 / 2) ∧
                ε • (radius t • saddleUnitCircleDirection y t) ∈
                  saddleHorizontalChart.target ∧
                ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
                  saddleGraphHeight (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 =
                    ε ^ 2) ∧
            ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
            ∃ hfront : ∀ s : ℝ,
              costaTorusProjection
                (omega + ((ε / Real.pi : ℝ) : ℂ) *
                  saddleRescaledBoundaryArticleCoordinate ε radius y s) ∈
                frontier (costaPhysicalHoleDomain ε),
              (∀ s : ℝ,
                saddleRescaledBoundaryArticleUnitNormal ε radius y s =
                  costaBoundaryFlatOutwardNormal ε
                    (costaPhysicalHoleFrontierCurve ε
                      (fun t => omega + ((ε / Real.pi : ℝ) : ℂ) *
                        saddleRescaledBoundaryArticleCoordinate ε radius y t)
                      hfront s)) ∧
              ∀ f : CostaPhysicalHoleBoundary ε → ℝ,
                ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f →
                ∀ s : ℝ,
                  deriv (fun t => f
                    (costaPhysicalHoleFrontierCurve ε
                      (fun u => omega + ((ε / Real.pi : ℝ) : ℂ) *
                        saddleRescaledBoundaryArticleCoordinate ε radius y u)
                      hfront t)) s =
                    costaBoundaryArclengthDerivative hHM ε hε hεnormal f
                      (costaPhysicalHoleFrontierCurve ε
                        (fun u => omega + ((ε / Real.pi : ℝ) : ℂ) *
                          saddleRescaledBoundaryArticleCoordinate ε radius y u)
                        hfront s) *
                      ‖deriv (fun u => omega + ((ε / Real.pi : ℝ) : ℂ) *
                        saddleRescaledBoundaryArticleCoordinate ε radius y u) s‖ := by
  obtain ⟨εraw, hεraw, harticle⟩ :=
    costaPhysicalHoleBoundary_article_level_derivative_negative hHM
  let ε₀ := min εraw (costaBoundaryNormalRadius hHM)
  have hε₀ : 0 < ε₀ := lt_min hεraw (costaBoundaryNormalRadius_pos hHM)
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  have hεraw' : ε < εraw := hεsmall.trans_le (min_le_left _ _)
  have hεnormal : ε < costaBoundaryNormalRadius hHM :=
    hεsmall.trans_le (min_le_right _ _)
  let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  obtain ⟨radius, hradius, _hperiod, hspec, hcurve, hspeed, hboundary⟩ :=
    harticle ε hε hεraw' y hy
  let γ : ℝ → ℂ := saddleRescaledBoundaryArticleCoordinate ε radius y
  let z : ℝ → ℂ := fun t => omega + ((ε / Real.pi : ℝ) : ℂ) * γ t
  have hz : ContDiff ℝ ∞ z := by
    dsimp [z, γ]
    fun_prop
  have hfront : ∀ s : ℝ,
      costaTorusProjection (z s) ∈ frontier (costaPhysicalHoleDomain ε) := by
    intro s
    obtain ⟨q, hq, _hnormal, _hlevel⟩ := hboundary s
    rw [← hq]
    exact q.property
  let q : ℝ → CostaPhysicalHoleBoundary ε :=
    costaPhysicalHoleFrontierCurve ε z hfront
  have hnormalArticle : ∀ s : ℝ,
      saddleRescaledBoundaryArticleUnitNormal ε radius y s =
        costaBoundaryFlatOutwardNormal ε (q s) := by
    intro s
    obtain ⟨qArticle, hqArticle, hnormal, _hlevel⟩ := hboundary s
    have hqEq : qArticle = q s := by
      apply Subtype.ext
      exact hqArticle
    rw [hqEq] at hnormal
    exact hnormal
  refine ⟨hεnormal, ?_⟩
  refine ⟨radius, hradius, hspec, hcurve, hfront, hnormalArticle, ?_⟩
  intro f hf s
  have hqmdiff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q s :=
    (contMDiffAt_costaPhysicalHoleFrontierCurve hHM ε hε hεatlas
      z hz hfront s).mdifferentiableAt (by simp)
  have hfmdiff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f (q s) :=
    hf.mdifferentiableAt (by norm_num)
  have hchain := mvfderiv_comp_apply (f := q) s hfmdiff hqmdiff (1 : ℝ)
  have hderivComp : deriv (f ∘ q) s = mvfderiv 𝓘(ℝ, ℝ)
      (f ∘ q) s 1 := by
    rw [mvfderiv, mfderiv_eq_fderiv]
    exact (fderiv_apply_one_eq_deriv (f := f ∘ q) (x := s)).symm
  have hTangent : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q s 1 =
      ‖deriv z s‖ • costaBoundaryCanonicalTangent hHM ε hε hεnormal (q s) := by
    obtain ⟨p, hp, hproj⟩ := isLocalHomeomorph_costaTorusProjection (z s)
    have hpz : p (z s) = (q s).val := by
      change p (z s) = costaTorusProjection (z s)
      exact congrFun hproj.symm (z s)
    have htarget : (q s).val ∈ p.target := hpz ▸ p.map_source hp
    let L : CostaPhysicalHoleBoundary ε → ℂ := fun r => p.symm r.val
    have hL : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ L (q s) := by
      have hInv := contMDiffAt_costa_cover_inverse p hproj.symm (q s).val htarget
      have hinc := (contMDiff_costaPhysicalBoundary_inclusion hHM ε hε hεatlas) (q s)
      simpa only [L, Function.comp_def] using hInv.comp (q s) hinc
    have hprojNear : ∀ᶠ r : CostaPhysicalHoleBoundary ε in 𝓝 (q s),
        costaTorusProjection (L r) = r.val := by
      have hnear := continuousAt_subtype_val.eventually
        (p.open_target.mem_nhds htarget)
      filter_upwards [hnear] with r hr
      calc
        costaTorusProjection (p.symm r.val) = p (p.symm r.val) := by rw [hproj]
        _ = r.val := p.right_inv hr
    have hLiftEq : (L ∘ q) =ᶠ[𝓝 s] z := by
      have hnear := hz.continuous.continuousAt.eventually (p.open_source.mem_nhds hp)
      filter_upwards [hnear] with u hu
      calc
        p.symm (costaTorusProjection (z u)) = p.symm (p (z u)) := by rw [hproj]
        _ = z u := p.left_inv hu
    have hLiftDeriv : deriv (L ∘ q) s = deriv z s := hLiftEq.deriv_eq
    have hqdiff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q s := hqmdiff
    have hcompL := mfderiv_comp_apply (g := L) s
      (hL.mdifferentiableAt (by simp)) hqdiff (1 : ℝ)
    have hLiftMFDeriv' : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
        (L ∘ q) s 1 = deriv (L ∘ q) s := by
      rw [mfderiv_eq_fderiv]
      exact fderiv_apply_one_eq_deriv (f := L ∘ q) (x := s)
    have hLiftMFDeriv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) L (q s)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q s 1) = deriv z s := by
      exact hcompL.symm.trans (hLiftMFDeriv'.trans hLiftDeriv)
    have hflatCurve : costaBoundaryFlatDifferential hHM ε hε hεatlas (q s)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q s 1) = deriv z s := by
      rw [costaBoundaryFlatDifferential_eq_lift hHM ε hε hεatlas
        (q s) L hL hprojNear]
      exact hLiftMFDeriv
    have hγspeed : 0 < ‖deriv γ s‖ :=
      lt_of_lt_of_le (by norm_num) (hspeed s)
    have ha : 0 < ε / Real.pi := div_pos hε Real.pi_pos
    have hderivz : deriv z s = (ε / Real.pi) • deriv γ s := by
      dsimp [z, γ]
      rw [deriv_const_add, deriv_const_mul_field]
    have hnormz : ‖deriv z s‖ = (ε / Real.pi) * ‖deriv γ s‖ := by
      rw [hderivz, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    obtain ⟨qArticle, hqArticle, hnormal, _hlevel⟩ := hboundary s
    have hqEq : qArticle = q s := by
      apply Subtype.ext
      exact hqArticle
    have hnormal' : saddleRescaledBoundaryArticleUnitNormal ε radius y s =
        costaBoundaryFlatOutwardNormal ε (q s) := by
      rw [← hqEq]
      exact hnormal
    have hnormalFlat : (‖deriv γ s‖⁻¹ : ℝ) •
        (Complex.I * deriv γ s) = Complex.I *
          complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε (q s)) := by
      change (‖deriv γ s‖⁻¹ : ℝ) • (Complex.I * deriv γ s) =
        Complex.I * complexCovectorUnitTangent
          (costaBoundaryFlatLevelCovector ε (q s)) at hnormal'
      exact hnormal'
    have hunit : (‖deriv γ s‖⁻¹ : ℝ) • deriv γ s =
        complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε (q s)) := by
      have hrotate := congrArg (fun w : ℂ => -Complex.I * w) hnormalFlat
      simpa [smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using hrotate
    have hγdirection : deriv γ s = ‖deriv γ s‖ •
        complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε (q s)) := by
      calc
        deriv γ s = ‖deriv γ s‖ • ((‖deriv γ s‖⁻¹ : ℝ) • deriv γ s) := by
          rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hγspeed), one_smul]
        _ = _ := congrArg (fun w : ℂ => ‖deriv γ s‖ • w) hunit
    have hzdirection : deriv z s = ‖deriv z s‖ •
        complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε (q s)) := by
      calc
        deriv z s = (ε / Real.pi) • deriv γ s := hderivz
        _ = (ε / Real.pi) • (‖deriv γ s‖ •
              complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε (q s))) :=
          congrArg (fun w : ℂ => (ε / Real.pi) • w) hγdirection
        _ = ((ε / Real.pi) * ‖deriv γ s‖) •
              complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε (q s)) := by
          rw [smul_smul]
        _ = ‖deriv z s‖ •
              complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε (q s)) :=
          congrArg (fun r : ℝ => r •
            complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε (q s)))
            hnormz.symm
    have hflatTangent : costaBoundaryFlatDifferential hHM ε hε hεatlas (q s)
        (‖deriv z s‖ • costaBoundaryCanonicalTangent hHM ε hε hεnormal (q s)) =
          deriv z s := by
      calc
        _ = ‖deriv z s‖ • costaBoundaryFlatDifferential hHM ε hε hεatlas (q s)
            (costaBoundaryCanonicalTangent hHM ε hε hεnormal (q s)) := by
          rw [map_smul]
        _ = ‖deriv z s‖ • complexCovectorUnitTangent
              (costaBoundaryFlatLevelCovector ε (q s)) := by
          rw [costaBoundaryCanonicalTangent_flat_image hHM ε hε hεnormal]
        _ = deriv z s := hzdirection.symm
    exact costaBoundaryFlatDifferential_injective hHM ε hε hεatlas (q s)
      (hflatCurve.trans hflatTangent.symm)
  change deriv (f ∘ q) s = _
  have hchain' : deriv (f ∘ q) s =
      mvfderiv 𝓘(ℝ, ℝ) f (q s)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q s 1) := hderivComp.trans hchain
  rw [hchain', hTangent, map_smul]
  change ‖deriv z s‖ *
      mvfderiv 𝓘(ℝ, ℝ) f (q s)
        (costaBoundaryCanonicalTangent hHM ε hε hεnormal (q s)) =
      mvfderiv 𝓘(ℝ, ℝ) f (q s)
      (costaBoundaryCanonicalTangent hHM ε hε hεnormal (q s)) * ‖deriv z s‖
  ring

/-- A global scaled Holder seminorm for the actual arclength derivative
transfers to any `2 * epsilon`-Lipschitz curve in the physical boundary
metric with the exact `epsilon^(1+alpha)` scale. This supplies the pairwise
derivative hypothesis for Robin transport without replacing the physical
metric by a chart coordinate metric. -/
theorem costaActualRobinBoundaryData_derivative_transport_of_holder_norm
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (hερ : ε < costaBoundaryNormalRadius hHM)
    (I : Set ℝ) (α : NNReal) (hα : α ≤ 1) (N A L H : ℝ)
    (hN : 0 ≤ N) (hA : 0 ≤ A)
    (f : CostaPhysicalHoleBoundary ε → ℝ)
    (q : ℝ → CostaPhysicalHoleBoundary ε)
    (speed : ℝ → ℝ) (b : ℝ → ℝ)
    (hDsup : ∀ x ∈ I, ε * abs
      (costaBoundaryArclengthDerivative hHM ε hε hερ f (q x)) ≤ N)
    (hDholder : MemHolder α
      (costaBoundaryArclengthDerivative hHM ε hε hερ f))
    (hDholderScaled : ε ^ (1 + (α : ℝ)) *
      (nnHolderNorm α (costaBoundaryArclengthDerivative hHM ε hε hερ f) : ℝ) ≤ A)
    (hqLip : LipschitzWith (Real.toNNReal (2 * ε)) q)
    (hspeed : ∀ x ∈ I, |speed x| ≤ L * ε)
    (hspeedHolder : ∀ x ∈ I, ∀ y ∈ I,
      |speed x - speed y| ≤ H * ε * |x - y| ^ (α : ℝ))
    (hchain : ∀ x ∈ I,
      deriv b x = costaBoundaryArclengthDerivative hHM ε hε hερ f (q x) * speed x) :
    (∀ x ∈ I, |deriv b x| ≤ L * N) ∧
    (∀ x ∈ I, ∀ y ∈ I,
      |deriv b x - deriv b y| ≤ (L * (2 * A) + N * H) *
        |x - y| ^ (α : ℝ)) := by
  have hαreal : (α : ℝ) ≤ 1 := by exact_mod_cast hα
  have h2pow : (2 : ℝ) ^ (α : ℝ) ≤ 2 := by
    calc
      (2 : ℝ) ^ (α : ℝ) ≤ 2 ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hαreal
      _ = 2 := by norm_num
  have hM : 0 ≤
      (nnHolderNorm α (costaBoundaryArclengthDerivative hHM ε hε hερ f) : ℝ) :=
    NNReal.coe_nonneg _
  have hcoeff : ε *
      (nnHolderNorm α (costaBoundaryArclengthDerivative hHM ε hε hερ f) : ℝ) *
      (2 * ε) ^ (α : ℝ) ≤ 2 * A := by
    have hfactor : (2 * ε) ^ (α : ℝ) ≤ 2 * ε ^ (α : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hε.le]
      exact mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hε.le _)
    calc
      _ ≤ ε *
          (nnHolderNorm α (costaBoundaryArclengthDerivative hHM ε hε hερ f) : ℝ) *
          (2 * ε ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left hfactor (mul_nonneg hε.le hM)
      _ = 2 * (ε ^ (1 + (α : ℝ)) *
          (nnHolderNorm α (costaBoundaryArclengthDerivative hHM ε hε hερ f) : ℝ)) := by
        rw [Real.rpow_add hε]
        simp only [Real.rpow_one]
        ring
      _ ≤ 2 * A := mul_le_mul_of_nonneg_left hDholderScaled (by norm_num)
  have hDpair : ∀ x ∈ I, ∀ y ∈ I,
      ε * abs (costaBoundaryArclengthDerivative hHM ε hε hερ f (q x) -
        costaBoundaryArclengthDerivative hHM ε hε hερ f (q y)) ≤
        (2 * A) * |x - y| ^ (α : ℝ) := by
    intro x _hx y _hy
    let D := costaBoundaryArclengthDerivative hHM ε hε hερ f
    have hDxy : abs (D (q x) - D (q y)) ≤
        (nnHolderNorm α D : ℝ) * dist (q x) (q y) ^ (α : ℝ) := by
      simpa only [Real.dist_eq] using hDholder.holderWith.dist_le (q x) (q y)
    have hqdist : dist (q x) (q y) ≤ 2 * ε * dist x y := by
      simpa only [Real.coe_toNNReal (2 * ε) (by positivity)] using
        hqLip.dist_le_mul x y
    have hpow : dist (q x) (q y) ^ (α : ℝ) ≤
        (2 * ε * dist x y) ^ (α : ℝ) :=
      Real.rpow_le_rpow dist_nonneg hqdist (by exact_mod_cast α.coe_nonneg)
    have hdistFactor : (2 * ε * dist x y) ^ (α : ℝ) ≤
        (2 * ε) ^ (α : ℝ) * dist x y ^ (α : ℝ) := by
      rw [Real.mul_rpow (by positivity) dist_nonneg]
    have hdistNonneg : 0 ≤ dist x y ^ (α : ℝ) :=
      Real.rpow_nonneg dist_nonneg _
    calc
      ε * abs (D (q x) - D (q y)) ≤
          ε * ((nnHolderNorm α D : ℝ) * dist (q x) (q y) ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left hDxy hε.le
      _ ≤ ε * ((nnHolderNorm α D : ℝ) *
          ((2 * ε * dist x y) ^ (α : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpow hM) hε.le
      _ ≤ ε * ((nnHolderNorm α D : ℝ) *
          ((2 * ε) ^ (α : ℝ) * dist x y ^ (α : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hdistFactor hM) hε.le
      _ = (ε * (nnHolderNorm α D : ℝ) * (2 * ε) ^ (α : ℝ)) *
          dist x y ^ (α : ℝ) := by ring
      _ ≤ (2 * A) * |x - y| ^ (α : ℝ) := by
        rw [Real.dist_eq]
        exact mul_le_mul_of_nonneg_right hcoeff hdistNonneg
  exact costaActualRobinBoundaryData_derivative_transport
    hHM ε hε hερ I α N (2 * A) L H hN
    (mul_nonneg (by norm_num) hA) f q speed b
    hDsup hDpair hspeed hspeedHolder hchain

lemma costaHolderWith_norm
    {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
    (C α : NNReal) (f : X → E) (hf : HolderWith C α f) :
    HolderWith C α (fun x => ‖f x‖) := by
  apply compactHolderWith_of_dist_bound
  intro x y
  change dist (‖f x‖) (‖f y‖) ≤ (C : ℝ) * dist x y ^ (α : ℝ)
  calc
    dist (‖f x‖) (‖f y‖) = |‖f x‖ - ‖f y‖| := Real.dist_eq _ _
    _ ≤ ‖f x - f y‖ := abs_norm_sub_norm_le _ _
    _ = dist (f x) (f y) := (dist_eq_norm _ _).symm
    _ ≤ (C : ℝ) * dist x y ^ (α : ℝ) := hf.dist_le x y

/-- The norm of the physical covering-lift speed inherits the article
parameter's Holder tangent bound, with the exact `epsilon / pi` scale. -/
theorem costaActualArticleLift_speed_holderWith
    (ε : ℝ) (hε : 0 < ε) (γ : ℝ → ℂ)
    (α : NNReal) (hγderiv : HolderWith (4 : NNReal) α (deriv γ)) :
    HolderWith (Real.toNNReal (ε / Real.pi) * (4 : NNReal)) α
      (fun s : ℝ => ‖deriv (fun t : ℝ =>
        omega + ((ε / Real.pi : ℝ) : ℂ) * γ t) s‖) := by
  let a : ℝ := ε / Real.pi
  let z : ℝ → ℂ := fun t => omega + ((ε / Real.pi : ℝ) : ℂ) * γ t
  have ha : 0 < a := by dsimp [a]; exact div_pos hε Real.pi_pos
  have hderiv (s : ℝ) : deriv z s = a • deriv γ s := by
    dsimp [z, a]
    rw [deriv_const_add, deriv_const_mul_field]
  have hnorm (s : ℝ) : ‖deriv z s‖ = a * ‖deriv γ s‖ := by
    rw [hderiv, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  have hscaleLip : LipschitzWith (Real.toNNReal a)
      (fun r : ℝ => a * r) := by
    apply LipschitzWith.of_dist_le_mul
    intro r s
    rw [Real.dist_eq, Real.dist_eq]
    calc
      |a * r - a * s| = a * |r - s| := by
        rw [← mul_sub, abs_mul, abs_of_pos ha]
      _ ≤ (Real.toNNReal a : ℝ) * |r - s| := by
        rw [Real.coe_toNNReal a ha.le]
  have hnormHolder := costaHolderWith_norm (4 : NNReal) α (deriv γ) hγderiv
  have hscaled : HolderWith (Real.toNNReal a * (4 : NNReal)) α
      (fun s : ℝ => a * ‖deriv γ s‖) := by
    have h := hscaleLip.holderWith.comp hnormHolder
    simpa [Function.comp_def, mul_one, one_mul, Real.rpow_one] using h
  have hspeedEq : (fun s : ℝ => ‖deriv z s‖) =
      (fun s : ℝ => a * ‖deriv γ s‖) := funext hnorm
  rw [hspeedEq]
  simpa [a] using hscaled

/-- On the same actual physical-frontier curve used by the arclength chain
rule, the article's Holder tangent estimate yields a Holder speed modulus,
and its uniform coordinate speed estimate yields the exact physical
`2 * epsilon / pi` upper bound. The independently produced article families
are identified pointwise by uniqueness of the geometric radial root. -/
theorem costaPhysicalHoleBoundary_article_curve_speed_controls
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (α : NNReal) (hα : α ≤ 1) :
    ∃ ε₀ > 0, ∀ ε : ℝ, (hε : 0 < ε) → (hεsmall : ε < ε₀) →
      ∀ y : ℂ, ‖y‖ = 1 →
        ∃ hεnormal : ε < costaBoundaryNormalRadius hHM,
          letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
            costaPhysicalBoundaryChartedSpace hHM ε hε
              (hεnormal.trans_le (costaBoundaryNormalRadius_le hHM))
          letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
            costaPhysicalBoundary_isManifold hHM ε hε
              (hεnormal.trans_le (costaBoundaryNormalRadius_le hHM))
          ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
            (∀ t : ℝ,
              radius t ∈ Ioo (1 / 2) (3 / 2) ∧
                ε • (radius t • saddleUnitCircleDirection y t) ∈
                  saddleHorizontalChart.target ∧
                ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
                  saddleGraphHeight (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 =
                    ε ^ 2) ∧
            ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
            ∃ hfront : ∀ s : ℝ,
              costaTorusProjection
                (omega + ((ε / Real.pi : ℝ) : ℂ) *
                  saddleRescaledBoundaryArticleCoordinate ε radius y s) ∈
                frontier (costaPhysicalHoleDomain ε),
              (∀ s : ℝ,
                saddleRescaledBoundaryArticleUnitNormal ε radius y s =
                  costaBoundaryFlatOutwardNormal ε
                    (costaPhysicalHoleFrontierCurve ε
                      (fun t => omega + ((ε / Real.pi : ℝ) : ℂ) *
                        saddleRescaledBoundaryArticleCoordinate ε radius y t)
                      hfront s)) ∧
              LipschitzWith (Real.toNNReal (2 * ε))
                (costaPhysicalHoleFrontierCurve ε
                  (fun t => omega + ((ε / Real.pi : ℝ) : ℂ) *
                    saddleRescaledBoundaryArticleCoordinate ε radius y t)
                  hfront) ∧
              (∀ f : CostaPhysicalHoleBoundary ε → ℝ,
                ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f →
                ∀ s : ℝ,
                  deriv (fun t => f
                    (costaPhysicalHoleFrontierCurve ε
                      (fun u => omega + ((ε / Real.pi : ℝ) : ℂ) *
                        saddleRescaledBoundaryArticleCoordinate ε radius y u)
                      hfront t)) s =
                    costaBoundaryArclengthDerivative hHM ε hε hεnormal f
                      (costaPhysicalHoleFrontierCurve ε
                        (fun u => omega + ((ε / Real.pi : ℝ) : ℂ) *
                          saddleRescaledBoundaryArticleCoordinate ε radius y u)
                        hfront s) *
                      ‖deriv (fun u => omega + ((ε / Real.pi : ℝ) : ℂ) *
                        saddleRescaledBoundaryArticleCoordinate ε radius y u) s‖) ∧
              HolderWith (Real.toNNReal (ε / Real.pi) * (4 : NNReal)) α
                (fun s : ℝ => ‖deriv (fun t => omega +
                  ((ε / Real.pi : ℝ) : ℂ) *
                    saddleRescaledBoundaryArticleCoordinate ε radius y t) s‖) ∧
              (∀ s : ℝ,
                ‖deriv (fun t => omega + ((ε / Real.pi : ℝ) : ℂ) *
                  saddleRescaledBoundaryArticleCoordinate ε radius y t) s‖ ≤
                    2 * (ε / Real.pi)) := by
  obtain ⟨εchain, hεchain, hchain⟩ :=
    costaPhysicalHoleBoundary_article_curve_arclength_chain_rule hHM
  obtain ⟨εnormal, hεnormal, hnormal⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_unit_normal α hα
  obtain ⟨εspeed, hεspeed, hspeed⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_speed_upper_bound
  obtain ⟨εroot, hεroot, hroot⟩ :=
    saddleRescaledSphereLevel_existsUnique_radial_root
  let ε₀ : ℝ := min εchain (min εnormal (min εspeed εroot))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hεchain (lt_min hεnormal (lt_min hεspeed hεroot))
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  have hεchain' : ε < εchain := hεsmall.trans_le (by
    dsimp [ε₀]
    exact min_le_left _ _)
  have hεnormal' : ε < εnormal := hεsmall.trans_le (by
    dsimp [ε₀]
    exact le_trans (min_le_right _ _) (min_le_left _ _))
  have hεspeed' : ε < εspeed := hεsmall.trans_le (by
    dsimp [ε₀]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hεroot' : ε < εroot := hεsmall.trans_le (by
    dsimp [ε₀]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  obtain ⟨hεnormalBound, radius, hradius, hspec, hcurve, hfront,
      hnormalArticle, hchain'⟩ :=
    hchain ε hε hεchain' y hy
  obtain ⟨radiusN, _hradiusN, _hperiodN, hspecN, hcurveN, _hcurvePeriodN,
      _hspeedLowerN, hderivHolderN, _hunitN, _hnormalHolderN⟩ :=
    hnormal ε hε hεnormal' y hy
  obtain ⟨radiusS, _hradiusS, hcurveS, hspecS, hspeedS⟩ :=
    hspeed ε hε hεspeed' y hy
  have hradiusN (t : ℝ) : radiusN t = radius t := by
    obtain ⟨_r₀, _hr₀, hunique⟩ :=
      hroot ε hε hεroot' (saddleUnitCircleDirection y t)
        (saddleUnitCircleDirection_norm hy t)
    exact (hunique (radiusN t) (hspecN t)).trans
      (hunique (radius t) (hspec t)).symm
  have hradiusS (t : ℝ) : radiusS t = radius t := by
    obtain ⟨_r₀, _hr₀, hunique⟩ :=
      hroot ε hε hεroot' (saddleUnitCircleDirection y t)
        (saddleUnitCircleDirection_norm hy t)
    exact (hunique (radiusS t) (hspecS t)).trans
      (hunique (radius t) (hspec t)).symm
  let γ : ℝ → ℂ := saddleRescaledBoundaryArticleCoordinate ε radius y
  have hcurveNEq :
      saddleRescaledBoundaryArticleCoordinate ε radiusN y = γ := by
    funext t
    simp [γ, saddleRescaledBoundaryArticleCoordinate, hradiusN t]
  have hcurveSEq :
      saddleRescaledBoundaryArticleCoordinate ε radiusS y = γ := by
    funext t
    simp [γ, saddleRescaledBoundaryArticleCoordinate, hradiusS t]
  have hderivCurveNEq := congrArg deriv hcurveNEq
  have hderivHolder : HolderWith (4 : NNReal) α (deriv γ) := by
    simpa only [hderivCurveNEq] using hderivHolderN
  have hphysicalSpeedHolder := costaActualArticleLift_speed_holderWith
    ε hε γ α hderivHolder
  have hspeedArticle (s : ℝ) : ‖deriv γ s‖ ≤ 2 := by
    have hderivEq := congrArg deriv hcurveSEq
    exact hderivEq ▸ hspeedS s
  have ha : 0 < ε / Real.pi := div_pos hε Real.pi_pos
  have hliftDeriv (s : ℝ) :
      deriv (fun t : ℝ => omega + ((ε / Real.pi : ℝ) : ℂ) * γ t) s =
        (ε / Real.pi) • deriv γ s := by
    rw [deriv_const_add, deriv_const_mul_field]
    simp
  have hphysicalSpeed (s : ℝ) :
      ‖deriv (fun t : ℝ => omega + ((ε / Real.pi : ℝ) : ℂ) * γ t) s‖ ≤
        2 * (ε / Real.pi) := by
    rw [hliftDeriv, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    calc
      (ε / Real.pi) * ‖deriv γ s‖ ≤ (ε / Real.pi) * 2 :=
        mul_le_mul_of_nonneg_left (hspeedArticle s) ha.le
      _ = 2 * (ε / Real.pi) := by ring
  let z : ℝ → ℂ := fun t => omega + ((ε / Real.pi : ℝ) : ℂ) * γ t
  have hz : ContDiff ℝ ∞ z := by
    dsimp [z, γ]
    fun_prop
  have hzDiff : Differentiable ℝ z := hz.differentiable (by norm_num)
  have hratio : ε / Real.pi ≤ ε := by
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith [Real.pi_gt_three, hε]
  have hzSpeed (s : ℝ) : ‖deriv z s‖ ≤ 2 * ε := by
    calc
      ‖deriv z s‖ ≤ 2 * (ε / Real.pi) := by simpa [z, γ] using hphysicalSpeed s
      _ ≤ 2 * ε := mul_le_mul_of_nonneg_left hratio (by norm_num)
  have hzLip : LipschitzWith (Real.toNNReal (2 * ε)) z := by
    apply lipschitzWith_of_nnnorm_deriv_le hzDiff
    intro s
    rw [← NNReal.coe_le_coe, coe_nnnorm,
      Real.coe_toNNReal (2 * ε) (by positivity)]
    exact hzSpeed s
  have hzProjectionLip :
      LipschitzWith (Real.toNNReal (2 * ε)) (fun s => costaTorusProjection (z s)) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    calc
      dist (costaTorusProjection (z s)) (costaTorusProjection (z t)) ≤
          dist (z s) (z t) := by
        simpa only [NNReal.coe_one, one_mul] using
          costaActualTorusProjection_lipschitz.dist_le_mul (z s) (z t)
      _ ≤ (Real.toNNReal (2 * ε) : ℝ) * dist s t := hzLip.dist_le_mul s t
  let q : ℝ → CostaPhysicalHoleBoundary ε :=
    costaPhysicalHoleFrontierCurve ε z hfront
  have hqLip : LipschitzWith (Real.toNNReal (2 * ε)) q := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    change dist (costaTorusProjection (z s)) (costaTorusProjection (z t)) ≤ _
    exact hzProjectionLip.dist_le_mul s t
  refine ⟨hεnormalBound, ?_⟩
  refine ⟨radius, hradius, hspec, hcurve, hfront, hnormalArticle, hqLip, ?_⟩
  refine ⟨?_, ?_⟩
  · simpa [γ] using hchain'
  · refine ⟨?_, ?_⟩
    · simpa [γ] using hphysicalSpeedHolder
    · intro s
      simpa [γ] using hphysicalSpeed s


/-- Reparametrizing a Holder-controlled article derivative by the genuine
tangent-projection chart preserves a quantitative Holder estimate. The chart
inverse is 2-Lipschitz on the fixed central interval, its forward derivative
is at least `1/2`, and its derivative Holder modulus follows from the actual
curve derivative modulus. For article bounds `2R` and `8R`, the resulting
flattened derivative bounds are `4R` and `160R`. -/
theorem costaActualRobinBoundaryData_tangent_chart_derivative_transport
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2)
    (t₀ : ℝ) (hspeed₀ : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (α : NNReal) (hα : α ≤ 1)
    (hγderivHolder : ∀ s t : ℝ,
      ‖deriv γ s - deriv γ t‖ ≤ 4 * |s - t| ^ (α : ℝ))
    (b : ℝ → ℝ) (hb : ContDiff ℝ 1 b)
    (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbderiv : ∀ t : ℝ, |deriv b t| ≤ M)
    (hbderivHolder : ∀ s t : ℝ,
      |deriv b s - deriv b t| ≤ K * |s - t| ^ (α : ℝ)) :
    (∀ x ∈ closedBall 0 (1 / 32 : ℝ),
      |deriv (fun x => b (c.parameterChart.symm x)) x| ≤ 2 * M) ∧
    (∀ x ∈ closedBall 0 (1 / 32 : ℝ),
      ∀ y ∈ closedBall 0 (1 / 32 : ℝ),
        |deriv (fun x => b (c.parameterChart.symm x)) x -
          deriv (fun x => b (c.parameterChart.symm x)) y| ≤
            (4 * K + 64 * M) * |x - y| ^ (α : ℝ)) := by
  let v : ℝ := ‖deriv γ t₀‖
  let u : ℂ := v⁻¹ • deriv γ t₀
  let p : ℝ → ℝ := costaBoundaryTangentProjection γ t₀
  have hvpos : 0 < v := by dsimp [v]; linarith
  have hvInv : v⁻¹ ≤ 2 := by
    calc
      v⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
        (inv_le_inv₀ hvpos (by norm_num)).2 (by simpa [v] using hspeed₀)
      _ = 2 := by norm_num
  have hu : ‖u‖ = 1 := by
    change ‖(v⁻¹ : ℝ) • deriv γ t₀‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos)]
    dsimp [v]
    field_simp [ne_of_gt hvpos]
  have hγdiff : Differentiable ℝ γ := hγ.differentiable (by norm_num)
  have hpderiv (t : ℝ) :
      deriv p t = v⁻¹ * inner ℝ u (deriv γ t) := by
    change deriv (fun s : ℝ => v⁻¹ *
      (innerSL ℝ u (γ s) - innerSL ℝ u (γ t₀))) t = _
    rw [deriv_const_mul_field, deriv_sub_const,
      costaActualRobin_inner_deriv (hγdiff t) u,
      innerSL_apply_apply]
  have hpdiff (s t : ℝ) :
      |deriv p s - deriv p t| ≤ 8 * |s - t| ^ (α : ℝ) := by
    rw [hpderiv s, hpderiv t, ← mul_sub, ← inner_sub_right]
    have hinner := abs_real_inner_le_norm u (deriv γ s - deriv γ t)
    calc
      |v⁻¹ * inner ℝ u (deriv γ s - deriv γ t)| =
          v⁻¹ * |inner ℝ u (deriv γ s - deriv γ t)| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hvpos)]
      _ ≤ v⁻¹ * (‖u‖ * ‖deriv γ s - deriv γ t‖) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = v⁻¹ * ‖deriv γ s - deriv γ t‖ := by rw [hu]; ring
      _ ≤ 2 * ‖deriv γ s - deriv γ t‖ :=
        mul_le_mul_of_nonneg_right hvInv (norm_nonneg _)
      _ ≤ 2 * (4 * |s - t| ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left (hγderivHolder s t) (by norm_num)
      _ = 8 * |s - t| ^ (α : ℝ) := by ring
  have htwoPow : (2 : ℝ) ^ (α : ℝ) ≤ 2 := by
    calc
      (2 : ℝ) ^ (α : ℝ) ≤ 2 ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hα)
      _ = 2 := by norm_num
  have hinvLip : LipschitzOnWith 2 c.parameterChart.symm
      (closedBall 0 (1 / 32 : ℝ)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact c.parameter_inverse_dist_le_two γ hγ hsecond t₀ hspeed₀ hx hy
  have hpChartHolder : ∀ x ∈ closedBall 0 (1 / 32 : ℝ),
      ∀ y ∈ closedBall 0 (1 / 32 : ℝ),
        |deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x) -
          deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm y)| ≤
            16 * |x - y| ^ (α : ℝ) := by
    intro x hx y hy
    have hparamX : deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x) =
        deriv p (c.parameterChart.symm x) :=
      congrArg (fun g : ℝ → ℝ => deriv g (c.parameterChart.symm x))
        c.parameter_formula
    have hparamY : deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm y) =
        deriv p (c.parameterChart.symm y) :=
      congrArg (fun g : ℝ → ℝ => deriv g (c.parameterChart.symm y))
        c.parameter_formula
    have hdist : |c.parameterChart.symm x - c.parameterChart.symm y| ≤
        2 * |x - y| := by
      have h := hinvLip.dist_le_mul x hx y hy
      simpa only [Real.dist_eq, NNReal.coe_ofNat] using h
    have hpow : |c.parameterChart.symm x - c.parameterChart.symm y| ^
          (α : ℝ) ≤ (2 * |x - y|) ^ (α : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) hdist (by exact_mod_cast α.coe_nonneg)
    have hfactor : (2 * |x - y|) ^ (α : ℝ) ≤
        2 * |x - y| ^ (α : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (abs_nonneg _)]
      calc
        2 ^ (α : ℝ) * |x - y| ^ (α : ℝ) ≤
            2 * |x - y| ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right htwoPow
            (Real.rpow_nonneg (abs_nonneg _) _)
        _ = 2 * |x - y| ^ (α : ℝ) := rfl
    rw [hparamX, hparamY]
    calc
      |deriv p (c.parameterChart.symm x) -
          deriv p (c.parameterChart.symm y)| ≤
          8 * |c.parameterChart.symm x - c.parameterChart.symm y| ^ (α : ℝ) :=
        hpdiff _ _
      _ ≤ 8 * ((2 * |x - y|) ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ ≤ 8 * (2 * |x - y| ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left hfactor (by norm_num)
      _ = 16 * |x - y| ^ (α : ℝ) := by ring
  have hchartLower : ∀ x ∈ closedBall 0 (1 / 32 : ℝ),
      (1 / 2 : ℝ) ≤ deriv (c.parameterChart : ℝ → ℝ)
        (c.parameterChart.symm x) :=
    c.parameter_deriv_ge_half γ hγ hsecond t₀ hspeed₀
  let F : ℝ → ℝ := fun x => b (c.parameterChart.symm x)
  have hFderiv (x : ℝ) (hx : x ∈ closedBall 0 (1 / 32 : ℝ)) :
      deriv F x = deriv b (c.parameterChart.symm x) *
        (deriv (c.parameterChart : ℝ → ℝ)
          (c.parameterChart.symm x))⁻¹ := by
    let t : ℝ := c.parameterChart.symm x
    have hxtarget : x ∈ c.parameterChart.target := c.target_uniform_radius hx
    have htsource : t ∈ c.parameterChart.source := by
      dsimp [t]
      exact c.parameterChart.map_target hxtarget
    have hparameterAt : ContDiffAt ℝ ∞ (c.parameterChart : ℝ → ℝ) t :=
      (c.parameter_smooth t htsource).contDiffAt
        (c.parameterChart.open_source.mem_nhds htsource)
    have hparameter : HasDerivAt (c.parameterChart : ℝ → ℝ)
        (deriv (c.parameterChart : ℝ → ℝ) t) t :=
      (hparameterAt.differentiableAt (by simp)).hasDerivAt
    have hparameterLower : (1 / 2 : ℝ) ≤ deriv (c.parameterChart : ℝ → ℝ) t := by
      simpa [t] using hchartLower x hx
    have hinverse : HasDerivAt c.parameterChart.symm
        (deriv (c.parameterChart : ℝ → ℝ) t)⁻¹ x :=
      c.parameterChart.hasDerivAt_symm hxtarget
        (ne_of_gt (by linarith :
          0 < deriv (c.parameterChart : ℝ → ℝ) t)) hparameter
    have hbAt : HasDerivAt b (deriv b t) t :=
      (hb.differentiable (by norm_num) t).hasDerivAt
    have hcomp := hbAt.comp x hinverse
    change deriv (b ∘ c.parameterChart.symm) x = _
    simpa [t] using hcomp.deriv
  have hInvAbs (x : ℝ) (hx : x ∈ closedBall 0 (1 / 32 : ℝ)) :
      |(deriv (c.parameterChart : ℝ → ℝ)
          (c.parameterChart.symm x))⁻¹| ≤ 2 := by
    have hp : 0 < deriv (c.parameterChart : ℝ → ℝ)
        (c.parameterChart.symm x) := lt_of_lt_of_le (by norm_num) (hchartLower x hx)
    rw [abs_of_pos (inv_pos.mpr hp)]
    calc
      (deriv (c.parameterChart : ℝ → ℝ)
          (c.parameterChart.symm x))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
        (inv_le_inv₀ hp (by norm_num)).2 (hchartLower x hx)
      _ = 2 := by norm_num
  have hInvDiff (x : ℝ) (hx : x ∈ closedBall 0 (1 / 32 : ℝ))
      (y : ℝ) (hy : y ∈ closedBall 0 (1 / 32 : ℝ)) :
      |(deriv (c.parameterChart : ℝ → ℝ)
          (c.parameterChart.symm x))⁻¹ -
        (deriv (c.parameterChart : ℝ → ℝ)
          (c.parameterChart.symm y))⁻¹| ≤ 64 * |x - y| ^ (α : ℝ) := by
    let px := deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x)
    let py := deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm y)
    have hpx : (1 / 2 : ℝ) ≤ px := by simpa [px] using hchartLower x hx
    have hpy : (1 / 2 : ℝ) ≤ py := by simpa [py] using hchartLower y hy
    have hpxpos : 0 < px := by linarith
    have hpypos : 0 < py := by linarith
    have hproduct : (1 / 4 : ℝ) ≤ px * py := by
      calc
        (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
        _ ≤ px * py := mul_le_mul hpx hpy (by norm_num) (by linarith)
    have hinvEq : |px⁻¹ - py⁻¹| = |px - py| / (px * py) := by
      calc
        |px⁻¹ - py⁻¹| = |(py - px) / (px * py)| := by
          congr 1
          field_simp [ne_of_gt hpxpos, ne_of_gt hpypos]
        _ = |px - py| / (px * py) := by
          rw [abs_div, abs_of_pos (mul_pos hpxpos hpypos), abs_sub_comm]
    have hnum : |px - py| ≤ 16 * |x - y| ^ (α : ℝ) := by
      simpa [px, py] using hpChartHolder x hx y hy
    calc
      _ = |px⁻¹ - py⁻¹| := rfl
      _ = |px - py| / (px * py) := hinvEq
      _ = |px - py| * (px * py)⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ 4 * |px - py| := by
        have hinvProduct : (px * py)⁻¹ ≤ 4 := by
          calc
            (px * py)⁻¹ ≤ (1 / 4 : ℝ)⁻¹ :=
              (inv_le_inv₀ (mul_pos hpxpos hpypos) (by norm_num)).2 hproduct
            _ = 4 := by norm_num
        calc
          |px - py| * (px * py)⁻¹ ≤ |px - py| * 4 :=
            mul_le_mul_of_nonneg_left hinvProduct (abs_nonneg _)
          _ = 4 * |px - py| := by ring
      _ ≤ 64 * |x - y| ^ (α : ℝ) := by nlinarith [hnum]
  have hFbound (x : ℝ) (hx : x ∈ closedBall 0 (1 / 32 : ℝ)) :
      |deriv F x| ≤ 2 * M := by
    rw [hFderiv x hx, abs_mul]
    calc
      |deriv b (c.parameterChart.symm x)| *
          |(deriv (c.parameterChart : ℝ → ℝ)
            (c.parameterChart.symm x))⁻¹| ≤ M * 2 :=
        mul_le_mul (hbderiv _) (hInvAbs x hx) (abs_nonneg _) hM
      _ = 2 * M := by ring
  have hFholder (x : ℝ) (hx : x ∈ closedBall 0 (1 / 32 : ℝ))
      (y : ℝ) (hy : y ∈ closedBall 0 (1 / 32 : ℝ)) :
      |deriv F x - deriv F y| ≤
        (4 * K + 64 * M) * |x - y| ^ (α : ℝ) := by
    rw [hFderiv x hx, hFderiv y hy]
    let gx := deriv b (c.parameterChart.symm x)
    let gy := deriv b (c.parameterChart.symm y)
    let ix := (deriv (c.parameterChart : ℝ → ℝ)
      (c.parameterChart.symm x))⁻¹
    let iy := (deriv (c.parameterChart : ℝ → ℝ)
      (c.parameterChart.symm y))⁻¹
    have hdist : |c.parameterChart.symm x - c.parameterChart.symm y| ≤
        2 * |x - y| := by
      have h := hinvLip.dist_le_mul x hx y hy
      simpa only [Real.dist_eq, NNReal.coe_ofNat] using h
    have hpow : |c.parameterChart.symm x - c.parameterChart.symm y| ^
          (α : ℝ) ≤ (2 * |x - y|) ^ (α : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) hdist (by exact_mod_cast α.coe_nonneg)
    have hfactor : (2 * |x - y|) ^ (α : ℝ) ≤
        2 * |x - y| ^ (α : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (abs_nonneg _)]
      calc
        2 ^ (α : ℝ) * |x - y| ^ (α : ℝ) ≤
            2 * |x - y| ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right htwoPow
            (Real.rpow_nonneg (abs_nonneg _) _)
        _ = 2 * |x - y| ^ (α : ℝ) := rfl
    have hgxgy : |gx - gy| ≤ 2 * K * |x - y| ^ (α : ℝ) := by
      calc
        |gx - gy| ≤ K * |c.parameterChart.symm x -
            c.parameterChart.symm y| ^ (α : ℝ) := hbderivHolder _ _
        _ ≤ K * (2 * |x - y|) ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_left hpow hK
        _ ≤ K * (2 * |x - y| ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left hfactor hK
        _ = 2 * K * |x - y| ^ (α : ℝ) := by ring
    have hprod : gx * ix - gy * iy = (gx - gy) * ix + gy * (ix - iy) := by ring
    have hsplit : |gx * ix - gy * iy| ≤
        |gx - gy| * |ix| + |gy| * |ix - iy| := by
      rw [hprod]
      calc
        |(gx - gy) * ix + gy * (ix - iy)| ≤
            |(gx - gy) * ix| + |gy * (ix - iy)| := abs_add_le _ _
        _ = |gx - gy| * |ix| + |gy| * |ix - iy| := by rw [abs_mul, abs_mul]
    have h2K : 0 ≤ 2 * K := mul_nonneg (by norm_num) hK
    have hcoefNonneg : 0 ≤ (2 * K) * |x - y| ^ (α : ℝ) :=
      mul_nonneg h2K (Real.rpow_nonneg (abs_nonneg _) _)
    have hterm₁ : |gx - gy| * |ix| ≤
        (2 * K * |x - y| ^ (α : ℝ)) * 2 :=
      mul_le_mul hgxgy (hInvAbs x hx) (abs_nonneg _) hcoefNonneg
    have hterm₂ : |gy| * |ix - iy| ≤
        M * (64 * |x - y| ^ (α : ℝ)) :=
      mul_le_mul (hbderiv (c.parameterChart.symm y)) (hInvDiff x hx y hy)
        (abs_nonneg _) hM
    calc
      |gx * ix - gy * iy| ≤
          |gx - gy| * |ix| + |gy| * |ix - iy| := hsplit
      _ ≤
          (2 * K * |x - y| ^ (α : ℝ)) * 2 +
            M * (64 * |x - y| ^ (α : ℝ)) := add_le_add hterm₁ hterm₂
      _ = (4 * K + 64 * M) * |x - y| ^ (α : ℝ) := by ring
  refine ⟨?_, ?_⟩
  · intro x hx
    exact hFbound x hx
  · intro x hx y hy
    exact hFholder x hx y hy


end SteklovLean.Costa
