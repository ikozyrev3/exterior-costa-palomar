module

public import SteklovLean.Costa.ArticleBoundaryMeasureGlue
public import SteklovLean.Costa.PhysicalHoleRadialFrontierGraph

@[expose] public section

/-! Global polar parametrization and canonical arclength measure on the
actual Costa physical-hole boundary. -/

noncomputable section
set_option linter.style.haveILetI false
namespace SteklovLean.Costa

open MeasureTheory Set Manifold
open scoped ContDiff Topology ENNReal

lemma costaPolarUnitDirection_period (θ : ℝ) :
    costaPolarUnitDirection (θ + 2 * Real.pi) = costaPolarUnitDirection θ := by
  simp [costaPolarUnitDirection, Real.cos_add_two_pi, Real.sin_add_two_pi]


/-- The exact saddle-centered polar curve induces a circle homeomorphism onto
the actual physical frontier for every sufficiently small level. -/
theorem costaPhysicalHoleBoundary_globalPolarRadius_circle_homeomorph
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
        (∀ θ : ℝ, radius (θ + 2 * Real.pi) = radius θ) ∧
        (∀ θ : ℝ,
          costaTorusProjection
            (omega + radius θ • costaPolarUnitDirection θ) ∈
              frontier (costaPhysicalHoleDomain ε)) ∧
        (∀ θ : ℝ,
          radius θ ∈ Ioo 0 costaEuclideanPositionSqRadialRadius ∧
          ‖costaEuclideanCover
            (omega + radius θ • costaPolarUnitDirection θ)‖ = ε) ∧
        ∃ e : AddCircle (2 * Real.pi) ≃ₜ CostaPhysicalHoleBoundary ε,
          ∀ t : ℝ, t ∈ Ico 0 (2 * Real.pi) →
            (e (t : AddCircle (2 * Real.pi))).val =
              costaTorusProjection
                (omega + radius t • costaPolarUnitDirection t) := by
  obtain ⟨R, εpolar, hR, hεpolar, hRrad, hRquarter,
      _hεfrontier, hpolar⟩ :=
    costaPhysicalHoleBoundary_exists_global_smooth_polar_radius hHM
  obtain ⟨εarticle, hεarticle, harticle⟩ :=
    costaPhysicalHoleBoundary_global_article_curve_eq_implies_period hHM
  have hinverseContinuous : ContinuousAt
      (saddleHorizontalChart.symm : ℂ → ℂ) 0 :=
    saddleHorizontalChart.continuousAt_symm zero_mem_saddleHorizontalChart_target
  have htargetBall : Metric.ball omega R ∈
      𝓝 ((saddleHorizontalChart.symm : ℂ → ℂ) 0) := by
    rw [saddleHorizontalChart_symm_zero]
    exact Metric.ball_mem_nhds omega hR
  have hinverseNear : ∀ᶠ x : ℂ in 𝓝 (0 : ℂ),
      saddleHorizontalChart.symm x ∈ Metric.ball omega R :=
    hinverseContinuous.eventually htargetBall
  obtain ⟨δ, hδ, hδinverse⟩ := Metric.eventually_nhds_iff.mp hinverseNear
  let ε₀ := min (min εpolar εarticle) (δ / 2)
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min (lt_min hεpolar hεarticle) (by positivity)
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall
  have hεpa : ε < min εpolar εarticle :=
    lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεpolarSmall : ε < εpolar := hεpa.trans_le (min_le_left _ _)
  have hεarticleSmall : ε < εarticle := hεpa.trans_le (min_le_right _ _)
  have hεδ : ε < δ / 2 := hεsmall.trans_le (min_le_right _ _)
  obtain ⟨polarRadius, hpolarRadius, hpolarPeriod, hpolarSpec⟩ :=
    hpolar ε hε hεpolarSmall
  obtain ⟨articleRadius, _harticleRadius, _harticlePeriod, harticleLevel,
      _harticleCoordinate, _harticleCoordinatePeriod, harticleLift,
      harticleFront, harticleCoverage, _harticleBall, _harticleUnique⟩ :=
    harticle ε hε hεarticleSmall
  let p : ℝ := 2 * Real.pi
  letI : Fact (0 < p) := ⟨by dsimp [p]; positivity⟩
  let z : ℝ → ℂ := fun θ =>
    omega + polarRadius θ • costaPolarUnitDirection θ
  have hz : ContDiff ℝ ∞ z := by
    dsimp [z]
    have hdirection : ContDiff ℝ ∞ costaPolarUnitDirection :=
      contDiff_iff_contDiffAt.mpr costaPolarUnitDirection_contDiffAt
    exact contDiff_const.add (hpolarRadius.smul hdirection)
  have hzperiod : ∀ θ : ℝ, z (θ + p) = z θ := by
    intro θ
    dsimp [z, p]
    rw [hpolarPeriod θ, costaPolarUnitDirection_period]
  have hfront : ∀ θ : ℝ,
      costaTorusProjection (z θ) ∈ frontier (costaPhysicalHoleDomain ε) := by
    intro θ
    exact (hpolarSpec θ).1.2.2.2
  let γ : ℝ → CostaPhysicalHoleBoundary ε :=
    fun θ => ⟨costaTorusProjection (z θ), hfront θ⟩
  have hzcont : Continuous z := hz.continuous
  have hγcont : Continuous γ := by
    dsimp [γ]
    exact (isCoveringMap_costaTorusProjection.continuous.comp hzcont).subtype_mk hfront
  have hγperiod : ∀ θ : ℝ, γ (θ + p) = γ θ := by
    intro θ
    apply Subtype.ext
    exact congrArg costaTorusProjection (hzperiod θ)
  let F : AddCircle p → CostaPhysicalHoleBoundary ε := AddCircle.liftIco p 0 γ
  have hFcont : Continuous F := by
    dsimp [F]
    apply AddCircle.liftIco_zero_continuous
    · simpa [p] using (hγperiod 0).symm
    · exact hγcont.continuousOn
  let articleZ : ℝ → ℂ := fun t =>
    omega + ((ε / Real.pi : ℝ) : ℂ) *
      saddleRescaledBoundaryArticleCoordinate ε articleRadius 1 t
  let articleInput : ℝ → ℂ := fun t =>
    ε • (articleRadius t • saddleUnitCircleDirection (1 : ℂ) t)
  have harticleBallR : ∀ t : ℝ, articleZ t ∈ Metric.ball omega R := by
    intro t
    have hrpos : 0 < articleRadius t :=
      lt_trans (by norm_num) (harticleLevel t).1.1
    have hrupper : articleRadius t < 3 / 2 := (harticleLevel t).1.2
    have hdirection : ‖saddleUnitCircleDirection (1 : ℂ) t‖ = 1 :=
      saddleUnitCircleDirection_norm (by norm_num) t
    have hinputNorm : ‖articleInput t‖ = ε * articleRadius t := by
      change ‖ε • (articleRadius t • saddleUnitCircleDirection (1 : ℂ) t)‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε,
        norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, hdirection]
      ring
    have hinputSmall : ‖articleInput t‖ < δ := by
      rw [hinputNorm]
      calc
        ε * articleRadius t < (δ / 2) * articleRadius t :=
          mul_lt_mul_of_pos_right hεδ hrpos
        _ < (δ / 2) * (3 / 2) :=
          mul_lt_mul_of_pos_left hrupper (by positivity)
        _ < δ := by nlinarith [hδ]
    have hnear := hδinverse (y := articleInput t)
      (by simpa [Metric.mem_ball, dist_zero_right] using hinputSmall)
    change (omega + ((ε / Real.pi : ℝ) : ℂ) *
      saddleRescaledBoundaryArticleCoordinate ε articleRadius 1 t) ∈
        Metric.ball omega R
    rw [(harticleLift t).1]
    exact hnear
  have hFsurj : Function.Surjective F := by
    intro q
    obtain ⟨t, _ht, hqt⟩ := harticleCoverage q.val q.property
    have hqarticle : q.val = costaTorusProjection (articleZ t) := hqt
    have harticleFrontier :
        costaTorusProjection (articleZ t) ∈ frontier (costaPhysicalHoleDomain ε) := by
      rw [← hqarticle]
      exact q.property
    have harticleNe : articleZ t ≠ omega := by
      intro heq
      have hsymm : saddleHorizontalChart.symm (articleInput t) =
          saddleHorizontalChart.symm 0 := by
        calc
          saddleHorizontalChart.symm (articleInput t) = articleZ t :=
            (harticleLift t).1.symm
          _ = omega := heq
          _ = saddleHorizontalChart.symm 0 := saddleHorizontalChart_symm_zero.symm
      have hchartZero : saddleHorizontalChart omega = 0 := by
        rw [← saddleHorizontalChart_symm_zero]
        exact saddleHorizontalChart.right_inv zero_mem_saddleHorizontalChart_target
      have hinputZero : articleInput t = 0 := by
        calc
          articleInput t = saddleHorizontalChart
              (saddleHorizontalChart.symm (articleInput t)) :=
            (saddleHorizontalChart.right_inv (harticleLevel t).2.1).symm
          _ = saddleHorizontalChart (saddleHorizontalChart.symm 0) :=
            congrArg saddleHorizontalChart hsymm
          _ = 0 := saddleHorizontalChart.right_inv zero_mem_saddleHorizontalChart_target
      have hinputNe : articleInput t ≠ 0 := by
        have hrpos : 0 < articleRadius t :=
          lt_trans (by norm_num) (harticleLevel t).1.1
        have hdirection : ‖saddleUnitCircleDirection (1 : ℂ) t‖ = 1 :=
          saddleUnitCircleDirection_norm (by norm_num) t
        intro heq'
        have hnorm : ‖articleInput t‖ = 0 := by
          simpa using congrArg norm heq'
        have hnorm' : ‖articleInput t‖ = ε * articleRadius t := by
          change ‖ε • (articleRadius t • saddleUnitCircleDirection (1 : ℂ) t)‖ = _
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε,
            norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, hdirection]
          ring
        have hprod : ε * articleRadius t = 0 := by
          calc
            ε * articleRadius t = ‖articleInput t‖ := hnorm'.symm
            _ = 0 := hnorm
        exact (ne_of_gt (mul_pos hε hrpos)) hprod
      exact hinputNe hinputZero
    let radial : ℝ := ‖articleZ t - omega‖
    have hradialPos : 0 < radial := norm_pos_iff.mpr (sub_ne_zero.mpr harticleNe)
    have hradialSmall : radial < R := by
      have hdist := (Metric.mem_ball.mp (harticleBallR t))
      simpa [radial, dist_eq_norm, dist_comm] using hdist
    have harticlePolar : articleZ t =
        omega + radial • costaPolarUnitDirection (Complex.arg (articleZ t - omega)) := by
      have h := Complex.norm_mul_cos_add_sin_mul_I (articleZ t - omega)
      have hpolar : radial • costaPolarUnitDirection
          (Complex.arg (articleZ t - omega)) = articleZ t - omega := by
        simpa only [radial, costaPolarUnitDirection, Complex.real_smul,
          Complex.ofReal_cos, Complex.ofReal_sin] using h
      calc
        articleZ t = omega + (articleZ t - omega) := by abel
        _ = omega + radial • costaPolarUnitDirection
            (Complex.arg (articleZ t - omega)) := by rw [hpolar]
    let θ₀ := Complex.arg (articleZ t - omega)
    let θ : ℝ := if 0 ≤ θ₀ then θ₀ else θ₀ + 2 * Real.pi
    have hθperiod : costaPolarUnitDirection θ = costaPolarUnitDirection θ₀ := by
      dsimp [θ]
      split_ifs with hθ
      · rfl
      · exact costaPolarUnitDirection_period θ₀
    have hθrange : θ ∈ Ico 0 p := by
      dsimp only [θ, p]
      split_ifs with hθ
      · constructor
        · exact hθ
        · nlinarith [Complex.arg_le_pi (articleZ t - omega), Real.pi_pos]
      · have hθneg : θ₀ < 0 := lt_of_not_ge hθ
        have hθlower : -Real.pi < θ₀ :=
          (Complex.arg_mem_Ioc (articleZ t - omega)).1
        constructor <;> nlinarith [hθlower, hθneg, Real.pi_pos]
    have harticlePolar' : articleZ t =
        omega + radial • costaPolarUnitDirection θ := by
      rw [hθperiod]
      exact harticlePolar
    have hpolarUnique := (hpolarSpec θ).2 radial
      ⟨hradialPos, hradialSmall⟩
    have hradialEq : radial = polarRadius θ :=
      hpolarUnique.mp (by simpa [harticlePolar'] using harticleFrontier)
    have hsourceEq : z θ = articleZ t := by
      dsimp [z]
      rw [← hradialEq]
      exact harticlePolar'.symm
    have hqγ : γ θ = q := by
      apply Subtype.ext
      calc
        costaTorusProjection (z θ) = costaTorusProjection (articleZ t) :=
          congrArg costaTorusProjection hsourceEq
        _ = q.val := hqarticle.symm
    refine ⟨(θ : AddCircle p), ?_⟩
    change AddCircle.liftIco p 0 γ (θ : AddCircle p) = q
    rw [AddCircle.liftIco_coe_apply (a := 0) (x := θ)
      (by simpa [p] using hθrange)]
    exact hqγ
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
    have hproj : costaTorusProjection (z x) = costaTorusProjection (z y) :=
      congrArg Subtype.val hγxy
    have hzquarter (t : ℝ) : z t ∈ Metric.ball omega (1 / 4 : ℝ) := by
      have hrpos : 0 < polarRadius t := (hpolarSpec t).1.1.1
      have hrsmall : polarRadius t < 1 / 4 :=
        (hpolarSpec t).1.1.2.trans_le hRquarter
      rw [Metric.mem_ball, dist_eq_norm]
      change ‖(omega + polarRadius t • costaPolarUnitDirection t) - omega‖ < 1 / 4
      rw [add_sub_cancel_left]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrpos,
        costaPolarUnitDirection_norm]
      simpa only [mul_one] using hrsmall
    have hzEq := costaTorusProjection_injOn_quarter_ball omega
      (hzquarter x) (hzquarter y) hproj
    have hpolarEq : polarRadius x • costaPolarUnitDirection x =
        polarRadius y • costaPolarUnitDirection y := by
      have h := congrArg (fun w : ℂ => w - omega) hzEq
      simpa [z] using h
    have hnorm := congrArg norm hpolarEq
    have hrx : 0 < polarRadius x := (hpolarSpec x).1.1.1
    have hry : 0 < polarRadius y := (hpolarSpec y).1.1.1
    have hrEq : polarRadius x = polarRadius y := by
      simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hrx,
        abs_of_pos hry, costaPolarUnitDirection_norm] using hnorm
    have hdirEq : costaPolarUnitDirection x = costaPolarUnitDirection y := by
      rw [hrEq] at hpolarEq
      exact (smul_right_injective ℂ (r := polarRadius y) (ne_of_gt hry)) hpolarEq
    have hcircleEq : saddleUnitCircleDirection (1 : ℂ) x =
        saddleUnitCircleDirection (1 : ℂ) y := by
      simpa [costaPolarUnitDirection, saddleUnitCircleDirection,
        Complex.real_smul] using hdirEq
    obtain ⟨k, hshift⟩ := costaCircleDirection_one_eq_period hcircleEq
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
  refine ⟨polarRadius, hpolarRadius, hpolarPeriod, hfront, ?_, ?_⟩
  · intro θ
    have hroot := (hpolarSpec θ).1
    refine ⟨⟨hroot.1.1, hroot.1.2.trans_le hRrad⟩, hroot.2.2.1⟩
  · refine ⟨hFhomeo.homeomorph, ?_⟩
    intro t ht
    have htLift : t ∈ Ico 0 (0 + p) := by simpa [p] using ht
    rw [IsHomeomorph.homeomorph_apply]
    change (AddCircle.liftIco p 0 γ (t : AddCircle p)).val = _
    rw [AddCircle.liftIco_coe_apply (a := 0) (x := t) htLift]

/-- The smooth polar parametrization's speed measure is exactly the canonical
Riemannian volume of the actual frontier, with its inherited flat boundary
metric. -/
theorem costaPhysicalHoleBoundary_globalPolarRadius_arclength_measure_eq_rie
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ costaBoundaryAtlasRadius hHM ∧
      ∀ (ε : ℝ) (hε : 0 < ε) (_ : ε < ε₀)
        (hεatlas : ε < costaBoundaryAtlasRadius hHM),
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          (∀ θ : ℝ, radius (θ + 2 * Real.pi) = radius θ) ∧
          (∀ θ : ℝ,
            radius θ ∈ Ioo 0 costaEuclideanPositionSqRadialRadius ∧
            ‖costaEuclideanCover
              (omega + radius θ • costaPolarUnitDirection θ)‖ = ε) ∧
          ∃ e : AddCircle (2 * Real.pi) ≃ₜ CostaPhysicalHoleBoundary ε,
            (∀ t : ℝ, t ∈ Ico 0 (2 * Real.pi) →
              (e (t : AddCircle (2 * Real.pi))).val =
                costaTorusProjection
                  (omega + radius t • costaPolarUnitDirection t)) ∧
            costaPhysicalHoleBoundaryArticleArclengthMeasure ε e
                (fun t => omega + radius t • costaPolarUnitDirection t) =
              costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas := by
  obtain ⟨εpolar, hεpolar, hpolar⟩ :=
    costaPhysicalHoleBoundary_globalPolarRadius_circle_homeomorph hHM
  let ε₀ := min εpolar (costaBoundaryAtlasRadius hHM)
  have hε₀atlas : ε₀ ≤ costaBoundaryAtlasRadius hHM := min_le_right _ _
  have hε₀ : 0 < ε₀ :=
    lt_min hεpolar (costaBoundaryAtlasRadius_pos hHM)
  refine ⟨ε₀, hε₀, hε₀atlas, ?_⟩
  intro ε hε hεsmall hεatlas
  have hεpolarSmall : ε < εpolar := hεsmall.trans_le (min_le_left _ _)
  obtain ⟨radius, hradius, hperiod, hfront, hpolarLevel, e, heval⟩ :=
    hpolar ε hε hεpolarSmall
  letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  letI := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  letI := costaBoundaryFlatContinuousRiemannianBundle hHM ε hε hεatlas
  let z : ℝ → ℂ := fun θ => omega + radius θ • costaPolarUnitDirection θ
  have hz : ContDiff ℝ ∞ z := by
    dsimp [z]
    have hdirection : ContDiff ℝ ∞ costaPolarUnitDirection :=
      contDiff_iff_contDiffAt.mpr costaPolarUnitDirection_contDiffAt
    exact contDiff_const.add (hradius.smul hdirection)
  refine ⟨radius, hradius, hperiod, hpolarLevel, e, ?_, ?_⟩
  · intro t ht
    simpa [z] using heval t ht
  · simpa [z] using
      costaPhysicalHoleBoundaryArticleArclengthMeasure_eq_rie
        hHM ε hε hεatlas z hz hfront e (by
          intro t ht
          simpa [z] using heval t ht)

/-- Full-boundary integration in the global polar angle. The density is the
actual Euclidean lift speed, and the left-hand side uses canonical Riemannian
boundary volume. -/
theorem costaPhysicalHoleBoundary_globalPolarRadius_arclength_integral
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ costaBoundaryAtlasRadius hHM ∧
      ∀ (ε : ℝ) (hε : 0 < ε) (_ : ε < ε₀)
        (hεatlas : ε < costaBoundaryAtlasRadius hHM)
        (f : CostaPhysicalHoleBoundary ε → ℝ)
        (hf : Integrable f
          (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas)),
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          (∀ θ : ℝ, radius (θ + 2 * Real.pi) = radius θ) ∧
          (∀ θ : ℝ,
            radius θ ∈ Ioo 0 costaEuclideanPositionSqRadialRadius ∧
            ‖costaEuclideanCover
              (omega + radius θ • costaPolarUnitDirection θ)‖ = ε) ∧
          ∃ e : AddCircle (2 * Real.pi) ≃ₜ CostaPhysicalHoleBoundary ε,
            (∀ t : ℝ, t ∈ Ico 0 (2 * Real.pi) →
              (e (t : AddCircle (2 * Real.pi))).val =
                costaTorusProjection
                  (omega + radius t • costaPolarUnitDirection t)) ∧
            ∫ q, f q ∂costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas =
              ∫ t in Ioc 0 (2 * Real.pi),
                ‖deriv (fun s => omega + radius s • costaPolarUnitDirection s) t‖ *
                  f (e (t : AddCircle (2 * Real.pi))) ∂volume := by
  obtain ⟨ε₀, hε₀, hε₀atlas, hmeasure⟩ :=
    costaPhysicalHoleBoundary_globalPolarRadius_arclength_measure_eq_rie hHM
  refine ⟨ε₀, hε₀, hε₀atlas, ?_⟩
  intro ε hε hεsmall hεatlas f hf
  obtain ⟨radius, hradius, hperiod, hpolarLevel, e, heval, hmeasureEq⟩ :=
    hmeasure ε hε hεsmall hεatlas
  let z : ℝ → ℂ := fun t => omega + radius t • costaPolarUnitDirection t
  have hz : ContDiff ℝ ∞ z := by
    dsimp [z]
    have hdirection : ContDiff ℝ ∞ costaPolarUnitDirection :=
      contDiff_iff_contDiffAt.mpr costaPolarUnitDirection_contDiffAt
    exact contDiff_const.add (hradius.smul hdirection)
  have hfArticle : Integrable f
      (costaPhysicalHoleBoundaryArticleArclengthMeasure ε e z) := by
    rw [hmeasureEq]
    exact hf
  refine ⟨radius, hradius, hperiod, hpolarLevel, e, ?_, ?_⟩
  · intro t ht
    simpa [z] using heval t ht
  · rw [← hmeasureEq]
    exact costaPhysicalHoleBoundaryArticleArclengthMeasure_integral
      ε e z hz f hfArticle

end SteklovLean.Costa
