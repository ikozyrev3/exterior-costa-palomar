module

public import SteklovLean.Costa.HolderHessianNearField
public import SteklovLean.Costa.RescaledBoundaryRayCoverage

@[expose] public section

/-! Quantitative proximity of the thin low-weight Costa collar to the actual
physical frontier, using the true immersion scale and unique radial crossings. -/

noncomputable section
namespace SteklovLean.Costa

open Set Metric
open scoped Topology

set_option maxHeartbeats 8000000

/-- Any sufficiently thin article-weight annulus above the physical-hole
level lies uniformly close to the actual Costa frontier. The annulus width
and the resulting distance fraction are independent of epsilon. This uses
the actual saddle-scale germ, global small-sublevel localization, and the
unique radial crossings of the true immersed surface. -/
theorem costaPhysicalHoleCarrier_near_boundary_of_weight_near_level
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (σ : ℝ) (hσ : 0 < σ) :
    ∃ η ε₀ : ℝ, 0 < η ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∀ q : CostaPhysicalHoleCarrier ε,
          costaPhysicalHoleWeight hHM ε q ≤ (1 + η) * ε →
          ∃ p : CostaParameterTorus,
            p ∈ frontier (costaPhysicalHoleDomain ε) ∧
              dist q.val p < σ * ε := by
  let ξ : ℝ := min (1 / 8) (σ / 8)
  have hξ : 0 < ξ := by
    dsimp [ξ]
    exact lt_min (by norm_num) (by positivity)
  have hξsmall : ξ ≤ 1 / 8 := by dsimp [ξ]; exact min_le_left _ _
  have hξσ : ξ ≤ σ / 8 := by dsimp [ξ]; exact min_le_right _ _
  have hξlt : ξ < 1 := by linarith [hξsmall]
  obtain ⟨Rscale, hRscale, hpositionScale⟩ :=
    costaEuclideanPositionScale_exists_radius
  obtain ⟨Rrelative, hRrelative, hrelative⟩ := Metric.eventually_nhds_iff.mp
    (costaEuclideanPositionScale_eventually_relative ξ hξ)
  let r : ℝ := min Rrelative
    (min (costaEuclideanPositionSqRadialRadius / 2) Rscale)
  have hr : 0 < r := by
    dsimp [r]
    exact lt_min hRrelative
      (lt_min (by positivity [costaEuclideanPositionSqRadialRadius_pos]) hRscale)
  let N : Set CostaParameterTorus := costaTorusProjection '' ball omega r
  have hN : N ∈ 𝓝 (costaTorusProjection omega) := by
    have hopen : IsOpen (costaTorusProjection '' ball omega r) :=
      isCoveringMap_costaTorusProjection.isOpenMap _ isOpen_ball
    apply hopen.mem_nhds
    exact ⟨omega, mem_ball_self hr, rfl⟩
  obtain ⟨δloc, hδloc, hsublevel⟩ :=
    costa_saddle_two_sided_sublevel_identification hHM hN
  obtain ⟨εray, _, hεray, _, hray⟩ :=
    costaPhysicalHoleBoundary_meets_every_saddle_ray hHM (1 / 2)
      (by norm_num) (by norm_num)
  let Rarticle := costaArticleScaleRadius hHM
  let Rradial := costaEuclideanPositionSqRadialRadius
  let ε₀ := min Rarticle
    (min (costaPhysicalHoleFrontierRadius hHM)
      (min εray (min (δloc / 2) (min (Real.pi * r / 2)
        (Real.pi * Rradial / 2)))))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀, Rarticle, Rradial]
    exact lt_min (costaArticleScaleRadius_pos hHM)
      (lt_min (costaPhysicalHoleFrontierRadius_pos hHM)
        (lt_min hεray
          (lt_min (by positivity)
            (lt_min (by positivity)
              (by positivity [costaEuclideanPositionSqRadialRadius_pos])))))
  refine ⟨ξ, ε₀, hξ, hε₀, ?_⟩
  intro ε hε hε₀' q hweight
  have hεarticle : ε < Rarticle := by
    dsimp [Rarticle] at *
    exact lt_of_lt_of_le hε₀' (min_le_left _ _)
  have hεfront : ε < costaPhysicalHoleFrontierRadius hHM :=
    lt_of_lt_of_le hε₀'
      (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεray' : ε < εray := lt_of_lt_of_le hε₀'
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hεloc : ε < δloc / 2 := lt_of_lt_of_le hε₀'
    (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hεr : ε < Real.pi * r / 2 := lt_of_lt_of_le hε₀'
    (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (min_le_left _ _)))))
  have hεradial : ε < Real.pi * Rradial / 2 := lt_of_lt_of_le hε₀'
    (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _)
            (min_le_right _ _)))))
  have hRarticle : 0 < Rarticle := costaArticleScaleRadius_pos hHM
  have hweightBelowTransition : (1 + ξ) * ε < 2 * Rarticle := by
    calc
      (1 + ξ) * ε < (1 + ξ) * Rarticle :=
        mul_lt_mul_of_pos_left hεarticle (by positivity)
      _ < 2 * Rarticle := by nlinarith [hξsmall, hRarticle]
  let s : ℝ := costaInvariantTorusSaddleScale q.val
  have hsnonneg := costaInvariantTorusSaddleScale_bounds q.val
  have hprofile : costaPhysicalHoleWeight hHM ε q =
      costaScaleProfile Rarticle (costaArticleScaleRadius_pos hHM) s := rfl
  have hslt : s < 2 * Rarticle := by
    by_contra h
    have hslarge : 2 * Rarticle ≤ s := le_of_not_gt h
    have htransition : 2 * Rarticle ≤
        costaScaleProfile Rarticle (costaArticleScaleRadius_pos hHM) s :=
      costaScaleProfile_transition_bounds Rarticle (costaArticleScaleRadius_pos hHM)
        s hslarge |>.1
    rw [← hprofile] at htransition
    exact (not_le_of_gt (hweight.trans_lt hweightBelowTransition)) htransition
  have hweightEq : costaPhysicalHoleWeight hHM ε q = s := by
    rw [hprofile]
    exact costaScaleProfile_eq_self Rarticle (costaArticleScaleRadius_pos hHM)
      s hsnonneg.1 hslt.le
  have hsε : ε ≤ s := q.property
  have hsupper : s ≤ (1 + ξ) * ε := by
    simpa only [hweightEq] using hweight
  have hscaledε : (1 + ξ) * ε < δloc := by
    calc
      (1 + ξ) * ε < (1 + ξ) * (δloc / 2) :=
        mul_lt_mul_of_pos_left hεloc (by positivity)
      _ < δloc := by nlinarith [hξsmall, hδloc]
  have hqN : q.val ∈ N := (hsublevel.2 q.val (hsupper.trans hscaledε.le)).1
  rcases hqN with ⟨z, hzball, hzproj⟩
  have hzball' : z ∈ ball omega r := by simpa [N] using hzball
  have hzscale : z ∈ ball omega Rscale := by
    exact Metric.ball_subset_ball
      (le_trans (min_le_right _ _) (min_le_right _ _)) hzball'
  have hzregular : z ∈ costaRegularParameters := (hpositionScale z hzscale).1
  have hnormEq : ‖costaEuclideanCover z‖ = s := by
    have hposition : s = costaTorusPositionNorm q.val :=
      (hsublevel.2 q.val (hsupper.trans hscaledε.le)).2.2
    calc
      ‖costaEuclideanCover z‖ = costaTorusPositionNorm (costaTorusProjection z) :=
        (costaTorusPositionNorm_coe hzregular).symm
      _ = costaTorusPositionNorm q.val := by rw [hzproj]
      _ = s := hposition.symm
  have hzne : z ≠ omega := by
    intro heq
    rw [heq, costaEuclideanCover_omega, norm_zero] at hnormEq
    linarith
  let t : ℝ := ‖z - omega‖
  have htpos : 0 < t := by
    dsimp [t]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hzne)
  let y : ℂ := (t⁻¹ : ℝ) • (z - omega)
  have hy : ‖y‖ = 1 := by
    dsimp [y, t]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr htpos)]
    exact inv_mul_cancel₀ (ne_of_gt htpos)
  have hzray : z = omega + t • y := by
    calc
      z = omega + (z - omega) := by abel
      _ = omega + t • y := by
        congr 1
        have hcoeff : (t : ℂ) * ((t⁻¹ : ℝ) : ℂ) = 1 := by
          exact_mod_cast (mul_inv_cancel₀ (ne_of_gt htpos))
        dsimp [y]
        rw [← mul_assoc, hcoeff, one_mul]
  have hradialNorm (a : ℝ) (ha : 0 ≤ a) :
      ‖(omega + a • y) - omega‖ = a := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, hy]
    ring
  have hradialUpper : t ≤ ((1 + 3 * ξ) * ε) / Real.pi := by
    have hratio : (1 + ξ) / (1 - ξ) ≤ 1 + 3 * ξ := by
      apply (div_le_iff₀ (sub_pos.mpr (by linarith))).2
      have hprod := mul_nonneg hξ.le (by linarith [hξsmall])
      nlinarith [hprod]
    have hlinear : (1 - ξ) * Real.pi * t ≤ (1 + ξ) * ε := by
      calc
        (1 - ξ) * Real.pi * t ≤ ‖costaEuclideanCover z‖ := by
          have hzrelative : z ∈ ball omega Rrelative := by
            exact Metric.ball_subset_ball (by
              dsimp [r]
              exact min_le_left _ _) hzball'
          have hrel := hrelative (by simpa only [Metric.mem_ball] using hzrelative)
          simpa only [show ‖z - omega‖ = t from rfl] using hrel.1
        _ = s := hnormEq
        _ ≤ (1 + ξ) * ε := hsupper
    have hdivide : Real.pi * t ≤ ((1 + ξ) * ε) / (1 - ξ) := by
      apply (le_div_iff₀ (sub_pos.mpr (by linarith))).2
      nlinarith [hlinear]
    have hpi : t * Real.pi ≤ (1 + 3 * ξ) * ε := by
      calc
        t * Real.pi = Real.pi * t := by ring
        _ ≤ ((1 + ξ) * ε) / (1 - ξ) := hdivide
        _ = ((1 + ξ) / (1 - ξ)) * ε := by ring
        _ ≤ (1 + 3 * ξ) * ε :=
          mul_le_mul_of_nonneg_right hratio hε.le
    apply (le_div_iff₀ Real.pi_pos).2
    exact hpi
  have hradialUpper' : t < 2 * ε / Real.pi := by
    calc
      t ≤ ((1 + 3 * ξ) * ε) / Real.pi := hradialUpper
      _ < 2 * ε / Real.pi := by
        apply (div_lt_div_of_pos_right _ Real.pi_pos)
        exact mul_lt_mul_of_pos_right (by nlinarith [hξsmall]) hε
  have htwiceεr : 2 * ε / Real.pi < r := by
    apply (div_lt_iff₀ Real.pi_pos).2
    nlinarith [hεr]
  have htwiceεradial : 2 * ε / Real.pi < Rradial := by
    apply (div_lt_iff₀ Real.pi_pos).2
    nlinarith [hεradial]
  have htRadial : t ∈ Ioo 0 Rradial :=
    ⟨htpos, lt_trans hradialUpper' htwiceεradial⟩
  obtain ⟨t₀, ht₀pos, hratioLo, hratioHi, p, hpfront, hpEq⟩ :=
    hray ε hε hεray' y hy
  have hratioHi' : Real.pi * t₀ / ε ≤ 2 := by
    norm_num at hratioHi ⊢
    exact hratioHi
  have ht₀upper : t₀ ≤ 2 * ε / Real.pi := by
    apply (le_div_iff₀ Real.pi_pos).2
    have hmul := (div_le_iff₀ hε).mp hratioHi'
    nlinarith [hmul]
  have ht₀r : t₀ < r := lt_of_le_of_lt ht₀upper htwiceεr
  have ht₀Radial : t₀ ∈ Ioo 0 Rradial :=
    ⟨ht₀pos, lt_of_le_of_lt ht₀upper htwiceεradial⟩
  have hz₀ball : omega + t₀ • y ∈ ball omega r := by
    rw [Metric.mem_ball, dist_eq_norm, hradialNorm t₀ ht₀pos.le]
    exact ht₀r
  have hz₀scale : omega + t₀ • y ∈ ball omega Rscale := by
    exact Metric.ball_subset_ball
      (le_trans (min_le_right _ _) (min_le_right _ _)) hz₀ball
  have hz₀regular : omega + t₀ • y ∈ costaRegularParameters :=
    (hpositionScale _ hz₀scale).1
  have hrootNorm : ‖costaEuclideanCover (omega + t₀ • y)‖ = ε := by
    have hpSphere := costaPhysicalHoleDomain_frontier_subset_sphere
      hHM ε hεarticle hpfront
    calc
      ‖costaEuclideanCover (omega + t₀ • y)‖ =
          costaTorusPositionNorm (costaTorusProjection (omega + t₀ • y)) :=
        (costaTorusPositionNorm_coe hz₀regular).symm
      _ = costaTorusPositionNorm p := by rw [hpEq]
      _ = ε := hpSphere.2
  have hz₀relative : omega + t₀ • y ∈ ball omega Rrelative := by
    exact Metric.ball_subset_ball (by
      dsimp [r]
      exact min_le_left _ _) hz₀ball
  have hrelativeRoot := hrelative (by
    simpa only [Metric.mem_ball] using hz₀relative)
  have hrootUpper : ε ≤ (1 + ξ) * Real.pi * t₀ := by
    have h := hrelativeRoot.2
    rw [hradialNorm t₀ ht₀pos.le, hrootNorm] at h
    exact h
  have ht₀lower : (1 - ξ) * ε / Real.pi ≤ t₀ := by
    have hmul : (1 - ξ) * ε ≤ Real.pi * t₀ := by
      calc
        (1 - ξ) * ε ≤ (1 - ξ) * ((1 + ξ) * Real.pi * t₀) :=
          mul_le_mul_of_nonneg_left hrootUpper (by linarith [hξsmall])
        _ ≤ Real.pi * t₀ := by
          have ht₀nonneg : 0 ≤ Real.pi * t₀ := by positivity
          nlinarith [sq_nonneg ξ, ht₀nonneg]
    apply (div_le_iff₀ Real.pi_pos).2
    calc
      (1 - ξ) * ε ≤ Real.pi * t₀ := hmul
      _ = t₀ * Real.pi := by ring
  have ht₀le : t₀ ≤ t := by
    by_contra hnot
    have htt₀ : t < t₀ := lt_of_not_ge hnot
    have hmono := costaEuclideanPositionSq_radial_strictMonoOn y hy
    have hsq := hmono htRadial ht₀Radial htt₀
    change ‖costaEuclideanCover (omega + t • y)‖ ^ 2 <
      ‖costaEuclideanCover (omega + t₀ • y)‖ ^ 2 at hsq
    rw [← hzray, hnormEq, hrootNorm] at hsq
    nlinarith [hε, hsε]
  have hparamGap : t - t₀ ≤ 4 * ξ * ε := by
    have hgap : t - t₀ ≤ 4 * ξ * ε / Real.pi := by
      have hupper' : t ≤ (1 + 3 * ξ) * ε / Real.pi := hradialUpper
      calc
        t - t₀ ≤ ((1 + 3 * ξ) * ε / Real.pi) -
            ((1 - ξ) * ε / Real.pi) := by linarith [hupper', ht₀lower]
        _ = 4 * ξ * ε / Real.pi := by ring
    calc
      t - t₀ ≤ 4 * ξ * ε / Real.pi := hgap
      _ ≤ 4 * ξ * ε := by
        rw [div_le_iff₀ Real.pi_pos]
        nlinarith [Real.pi_gt_three, mul_nonneg (mul_nonneg (by positivity : 0 ≤ (4 : ℝ)) hξ.le) hε.le]
  have hparamNorm : dist z (omega + t₀ • y) ≤ 4 * ξ * ε := by
    rw [dist_eq_norm, hzray]
    have hdiff : (omega + t • y) - (omega + t₀ • y) = (t - t₀) • y := by
      calc
        (omega + t • y) - (omega + t₀ • y) = t • y - t₀ • y := by abel
        _ = (t - t₀) • y := by rw [← sub_smul]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht₀le), hy]
    simpa only [mul_one] using hparamGap
  have hprojDist : dist (costaTorusProjection z)
      (costaTorusProjection (omega + t₀ • y)) ≤ dist z (omega + t₀ • y) :=
    by simpa only [NNReal.coe_one, one_mul] using
      LipschitzWith.dist_le_mul costaTorusProjection_lipschitz z (omega + t₀ • y)
  have hdist : dist q.val p ≤ 4 * ξ * ε := by
    calc
      dist q.val p = dist (costaTorusProjection z)
          (costaTorusProjection (omega + t₀ • y)) := by rw [hzproj, hpEq]
      _ ≤ dist z (omega + t₀ • y) := hprojDist
      _ ≤ 4 * ξ * ε := hparamNorm
  have hfinal : 4 * ξ * ε < σ * ε := by
    have hξfactor : 4 * ξ < σ := by linarith [hξσ, hσ]
    exact mul_lt_mul_of_pos_right hξfactor hε
  exact ⟨p, hpfront, hdist.trans_lt hfinal⟩

end SteklovLean.Costa
