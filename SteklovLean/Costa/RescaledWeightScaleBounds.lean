module

public import SteklovLean.Costa.RescaledMovingHoleBounds
public import SteklovLean.Costa.RescaledMovingHoleHolder

@[expose] public section

/-! Hessian estimates for the actual physical-hole source when the observation
scale is independent of the hole radius. -/
noncomputable section
set_option maxHeartbeats 3000000

namespace SteklovLean.Costa

open Filter Metric Set
open scoped Topology NNReal

/-- The actual article weight at a chart point is controlled by the
independent observation scale. The physical-hole carrier may have any radius;
the only localization is the explicit saddle-chart bound. -/
theorem costaPhysicalHoleWeight_weightScale_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (q : CostaPhysicalHoleCarrier ε) (scale : ℝ) (hscale : 0 < scale)
    (y : ℂ)
    (hq : q.val = costaTorusProjection (omega + (scale / Real.pi) • y))
    (hlocal : scale * ‖y‖ ≤ costaArticleScaleRadius hHM) :
    costaPhysicalHoleWeight hHM ε q ≤ (3 / 2 : ℝ) * scale * ‖y‖ := by
  let z : ℂ := omega + (scale / Real.pi) • y
  have hd : ‖z - omega‖ = (scale / Real.pi) * ‖y‖ := by
    calc
      ‖z - omega‖ = ‖(scale / Real.pi) • y‖ := by simp [z]
      _ = |scale / Real.pi| * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = (scale / Real.pi) * ‖y‖ := by
        rw [abs_of_pos (div_pos hscale Real.pi_pos)]
  have hlocalball : ‖z - omega‖ ≤ costaSaddleScaleRadius / 24 := by
    rw [hd]
    calc
      (scale / Real.pi) * ‖y‖ = (scale * ‖y‖) / Real.pi := by ring
      _ ≤ costaArticleScaleRadius hHM / Real.pi :=
        div_le_div_of_nonneg_right hlocal Real.pi_pos.le
      _ ≤ costaSaddleScaleRho / Real.pi :=
        div_le_div_of_nonneg_right (costaArticleScaleRadius_le hHM) Real.pi_pos.le
      _ = costaSaddleScaleRadius / 24 := by
        simp [costaSaddleScaleRho]
        field_simp [Real.pi_ne_zero]
  have hzball : z ∈ Metric.closedBall omega (2 * costaSaddleScaleRadius) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hlocalball.trans (by nlinarith [costaSaddleScaleRadius_pos])
  have hcontrol := costaSaddleScaleRadius_control z hzball
  have hpos : costaTorusPositionNorm (costaTorusProjection z) =
      ‖costaEuclideanCover z‖ := costaTorusPositionNorm_coe hcontrol.1
  have hposUpper : ‖costaEuclideanCover z‖ ≤ (3 / 2 : ℝ) * scale * ‖y‖ := by
    calc
      ‖costaEuclideanCover z‖ ≤ (3 * Real.pi / 2) * ‖z - omega‖ := hcontrol.2.2
      _ = (3 / 2 : ℝ) * scale * ‖y‖ := by rw [hd]; field_simp [Real.pi_ne_zero]
  have hpositionSmall : costaTorusPositionNorm q.val <
      2 * costaArticleScaleRadius hHM := by
    rw [hq, hpos]
    have hcoef : 0 ≤ (3 / 2 : ℝ) := by norm_num
    calc
      ‖costaEuclideanCover z‖ ≤ (3 / 2 : ℝ) * scale * ‖y‖ := hposUpper
      _ = (3 / 2 : ℝ) * (scale * ‖y‖) := by ring
      _ ≤ (3 / 2 : ℝ) * costaArticleScaleRadius hHM :=
        mul_le_mul_of_nonneg_left hlocal hcoef
      _ < 2 * costaArticleScaleRadius hHM := by
        nlinarith [costaArticleScaleRadius_pos hHM]
  have hU2 : q.val ∈ costaArticlePhysicalU2 hHM := by
    change q.val ∈ costaRegularTorusDomain ∧
      costaTorusPositionNorm q.val < 2 * costaArticleScaleRadius hHM
    exact ⟨hq ▸ (mem_costaRegularTorusDomain z).mpr hcontrol.1, hpositionSmall⟩
  change costaArticleSaddleWeight hHM q.val ≤ _
  rw [costaArticleSaddleWeight_eq_position_on_U2 hHM q.val hU2, hq, hpos]
  exact hposUpper

/-- The actual Costa weight has a matching lower bound at an independent
observation scale, as long as the point remains in the fixed saddle chart. -/
theorem costaPhysicalHoleWeight_weightScale_lower_bound
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (q : CostaPhysicalHoleCarrier ε) (scale : ℝ) (hscale : 0 < scale)
    (y : ℂ)
    (hq : q.val = costaTorusProjection (omega + (scale / Real.pi) • y))
    (hlocal : scale * ‖y‖ ≤ costaArticleScaleRadius hHM) :
    (1 / 2 : ℝ) * scale * ‖y‖ ≤ costaPhysicalHoleWeight hHM ε q := by
  let z : ℂ := omega + (scale / Real.pi) • y
  have hd : ‖z - omega‖ = (scale / Real.pi) * ‖y‖ := by
    calc
      ‖z - omega‖ = ‖(scale / Real.pi) • y‖ := by simp [z]
      _ = |scale / Real.pi| * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = (scale / Real.pi) * ‖y‖ := by
        rw [abs_of_pos (div_pos hscale Real.pi_pos)]
  have hlocalball : ‖z - omega‖ ≤ costaSaddleScaleRadius / 24 := by
    rw [hd]
    calc
      (scale / Real.pi) * ‖y‖ = (scale * ‖y‖) / Real.pi := by ring
      _ ≤ costaArticleScaleRadius hHM / Real.pi :=
        div_le_div_of_nonneg_right hlocal Real.pi_pos.le
      _ ≤ costaSaddleScaleRho / Real.pi :=
        div_le_div_of_nonneg_right (costaArticleScaleRadius_le hHM) Real.pi_pos.le
      _ = costaSaddleScaleRadius / 24 := by
        simp [costaSaddleScaleRho]
        field_simp [Real.pi_ne_zero]
  have hzball : z ∈ Metric.closedBall omega (2 * costaSaddleScaleRadius) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hlocalball.trans (by nlinarith [costaSaddleScaleRadius_pos])
  have hcontrol := costaSaddleScaleRadius_control z hzball
  have hpositionLower :
      (1 / 2 : ℝ) * scale * ‖y‖ ≤ ‖costaEuclideanCover z‖ := by
    calc
      (1 / 2 : ℝ) * scale * ‖y‖ =
          (Real.pi / 2) * ‖z - omega‖ := by
            rw [hd]
            field_simp [Real.pi_ne_zero]
      _ ≤ ‖costaEuclideanCover z‖ := hcontrol.2.1
  have hpositionUpper : ‖costaEuclideanCover z‖ <
      2 * costaArticleScaleRadius hHM := by
    calc
      ‖costaEuclideanCover z‖ ≤ (3 * Real.pi / 2) * ‖z - omega‖ := hcontrol.2.2
      _ = (3 / 2 : ℝ) * scale * ‖y‖ := by
        rw [hd]
        field_simp [Real.pi_ne_zero]
      _ = (3 / 2 : ℝ) * (scale * ‖y‖) := by ring
      _ ≤ (3 / 2 : ℝ) * costaArticleScaleRadius hHM :=
        mul_le_mul_of_nonneg_left hlocal (by norm_num)
      _ < 2 * costaArticleScaleRadius hHM := by
        nlinarith [costaArticleScaleRadius_pos hHM]
  have hU2 : q.val ∈ costaArticlePhysicalU2 hHM := by
    change q.val ∈ costaRegularTorusDomain ∧
      costaTorusPositionNorm q.val < 2 * costaArticleScaleRadius hHM
    constructor
    · rw [hq]
      exact (mem_costaRegularTorusDomain z).mpr hcontrol.1
    · rw [hq, costaTorusPositionNorm_coe hcontrol.1]
      exact hpositionUpper
  change (1 / 2 : ℝ) * scale * ‖y‖ ≤ costaArticleSaddleWeight hHM q.val
  rw [costaArticleSaddleWeight_eq_position_on_U2 hHM q.val hU2, hq,
    costaTorusPositionNorm_coe hcontrol.1]
  exact hpositionLower

/-- First derivative identity for the actual source at an independent
observation scale. -/
theorem costaPhysicalHoleWeightScaleJacobiReadout_fderiv_eq
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (scale : ℝ) (hscale : 0 < scale) (y : ℂ)
    (hy : omega + (scale / Real.pi) • y ∈ costaPhysicalHoleInteriorLift ε) :
    fderiv ℝ (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) y =
      costaPhysicalHoleGradientRescale scale hscale
        (u.val.2.1 (costaPhysicalHoleInteriorReading ε ⟨
          omega + (scale / Real.pi) • y, hy⟩)) := by
  let S := costaPhysicalHoleInteriorLift ε
  let c : ℝ := scale / Real.pi
  let A : ℂ → ℂ := fun z => omega + c • z
  let L : ℂ →L[ℝ] ℂ := c • ContinuousLinearMap.id ℝ ℂ
  let x : ℂ := A y
  let qS : S := ⟨x, by simpa [x, A, c] using hy⟩
  let q : CostaPhysicalHoleCarrier ε := costaPhysicalHoleInteriorReading ε qS
  let F : ℂ → ℝ := openLiftReading S (costaPhysicalHoleInteriorReading ε)
    (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
  have hF : HasFDerivAt F (u.val.2.1 q) x := by
    dsimp [F, x, A, S]
    exact weightedOpenC2Graph_first_derivative α (costaPhysicalHoleWeight hHM ε)
      (costaPhysicalHoleWeight_pos hHM ε hε) (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε) u qS
  have hA (z : ℂ) : HasFDerivAt A L z := by
    have hlin : HasFDerivAt (fun z : ℂ => c • z) L z := L.hasFDerivAt
    simpa [A] using hlin.const_add omega
  have hscaled := (hF.comp y (hA y)).const_mul (scale⁻¹)
  have hderiv : fderiv ℝ
      (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) y =
      scale⁻¹ • ((u.val.2.1 q).comp L) := by
    apply HasFDerivAt.fderiv
    change HasFDerivAt (fun z : ℂ => scale⁻¹ * F (omega + c • z)) _ y
    exact hscaled
  rw [hderiv, costaPhysicalHoleGradientRescale_apply scale hscale]

/-- The independent-scale gradient is controlled uniformly by the actual
weighted source norm. -/
theorem costaPhysicalHoleWeightScaleJacobiReadout_fderiv_norm_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (scale : ℝ) (hscale : 0 < scale) (y : ℂ)
    (hy : omega + (scale / Real.pi) • y ∈ costaPhysicalHoleInteriorLift ε) :
    ‖fderiv ℝ (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) y‖ ≤
      ‖u‖ / Real.pi := by
  let q := costaPhysicalHoleInteriorReading ε ⟨
    omega + (scale / Real.pi) • y, hy⟩
  have hsource := (weightedOpenC2Graph_norm_iff α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε) (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε) u ‖u‖ (norm_nonneg u)).1 le_rfl
  rw [costaPhysicalHoleWeightScaleJacobiReadout_fderiv_eq
    hHM ε hε α u scale hscale y hy]
  calc
    ‖costaPhysicalHoleGradientRescale scale hscale (u.val.2.1 q)‖ ≤
        ‖costaPhysicalHoleGradientRescale scale hscale‖ * ‖u.val.2.1 q‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ (1 / Real.pi) * ‖u‖ := by
      apply mul_le_mul
      · exact costaPhysicalHoleGradientRescale_norm_le scale hscale
      · exact hsource.2.1 q
      · exact norm_nonneg _
      · positivity
    _ = ‖u‖ / Real.pi := by ring

/-- On a fixed saddle chart, the value of the independent-scale readout is
bounded by the linear-growth envelope dictated by the actual Costa weight. -/
theorem costaPhysicalHoleWeightScaleJacobiReadout_norm_le_local
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (scale : ℝ) (hscale : 0 < scale) (y : ℂ)
    (hy : omega + (scale / Real.pi) • y ∈ costaPhysicalHoleInteriorLift ε)
    (hlocal : scale * ‖y‖ ≤ costaArticleScaleRadius hHM) :
    ‖costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale y‖ ≤
      (3 / 2 : ℝ) * ‖y‖ * ‖u‖ := by
  let q := costaPhysicalHoleInteriorReading ε ⟨
    omega + (scale / Real.pi) • y, hy⟩
  let w := costaPhysicalHoleWeight hHM ε q
  have hw : 0 < w := costaPhysicalHoleWeight_pos hHM ε hε q
  have hsource := (weightedOpenC2Graph_norm_iff α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε) (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε) u ‖u‖ (norm_nonneg u)).1 le_rfl
  have hweight : w ≤ (3 / 2 : ℝ) * scale * ‖y‖ := by
    exact costaPhysicalHoleWeight_weightScale_le hHM ε q scale hscale y rfl hlocal
  have hratio : w / scale ≤ (3 / 2 : ℝ) * ‖y‖ := by
    apply (div_le_iff₀ hscale).2
    nlinarith [hweight]
  have hread : costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale y =
      scale⁻¹ * (w * u.val.1 q) := by
    unfold costaPhysicalHoleWeightScaleJacobiReadout
    rw [openLiftReading_mem (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
      ⟨omega + (scale / Real.pi) • y, hy⟩,
      localWeightedHolderScalarMultiplier_apply]
    rfl
  have habsval : |u.val.1 q| = ‖u.val.1 q‖ := (Real.norm_eq_abs _).symm
  have hreadBound :
      ‖costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale y‖ ≤
        (w / scale) * ‖u‖ := by
    rw [hread, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hscale),
      abs_mul, abs_of_pos hw]
    calc
      scale⁻¹ * (w * |u.val.1 q|) = scale⁻¹ * (w * ‖u.val.1 q‖) := by
        rw [habsval]
      _ = (w / scale) * ‖u.val.1 q‖ := by
        field_simp [ne_of_gt hscale]
      _ ≤ (w / scale) * ‖u‖ :=
        mul_le_mul_of_nonneg_left (hsource.1 q) (div_nonneg hw.le hscale.le)
  calc
    ‖costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale y‖ ≤
        (w / scale) * ‖u‖ := hreadBound
    _ ≤ ((3 / 2 : ℝ) * ‖y‖) * ‖u‖ :=
      mul_le_mul_of_nonneg_right hratio (norm_nonneg u)
    _ = (3 / 2 : ℝ) * ‖y‖ * ‖u‖ := by ring

/-- The exact Hessian of the actual weighted source read at an independent
positive scale. The source, carrier, and weighted Hessian remain those of the
true physical hole; only the affine observation coordinate uses `scale`. -/
theorem costaPhysicalHoleWeightScaleJacobiReadout_second_fderiv_eq
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (scale : ℝ) (hscale : 0 < scale) (y : ℂ)
    (hy : omega + (scale / Real.pi) • y ∈ costaPhysicalHoleInteriorLift ε) :
    fderiv ℝ (fun z => fderiv ℝ
      (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) z) y =
      costaPhysicalHoleHessianRescale scale hscale
        (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
          (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
          (costaPhysicalHoleInteriorReading ε ⟨
            omega + (scale / Real.pi) • y, hy⟩)) := by
  let S := costaPhysicalHoleInteriorLift ε
  let c : ℝ := scale / Real.pi
  let A : ℂ → ℂ := fun z => omega + c • z
  let L : ℂ →L[ℝ] ℂ := c • ContinuousLinearMap.id ℝ ℂ
  let x : ℂ := A y
  let qS : S := ⟨x, by simpa [x, A, c] using hy⟩
  let q : CostaPhysicalHoleCarrier ε := costaPhysicalHoleInteriorReading ε qS
  let F : ℂ → ℝ := openLiftReading S (costaPhysicalHoleInteriorReading ε)
    (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
  let G : ℂ → (ℂ →L[ℝ] ℝ) :=
    openLiftReading S (costaPhysicalHoleInteriorReading ε) u.val.2.1
  let H : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
    scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
      (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 q
  let T := costaPhysicalHoleGradientRescale scale hscale
  have hTapply (D : ℂ →L[ℝ] ℝ) : T D = scale⁻¹ • (D.comp L) := by
    dsimp [T, L, c]
    exact costaPhysicalHoleGradientRescale_apply scale hscale D
  have hFderiv : HasFDerivAt F (u.val.2.1 q) x := by
    dsimp [F, x, A, S]
    exact weightedOpenC2Graph_first_derivative α (costaPhysicalHoleWeight hHM ε)
      (costaPhysicalHoleWeight_pos hHM ε hε) (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε) u qS
  have hGderiv : HasFDerivAt G H x := by
    dsimp [G, H, x, A, S]
    exact weightedOpenC2Graph_second_derivative α (costaPhysicalHoleWeight hHM ε)
      (costaPhysicalHoleWeight_pos hHM ε hε) (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε) u qS
  have hSopen : IsOpen S := costaPhysicalHoleInteriorLift_isOpen ε
  have heq : fderiv ℝ F =ᶠ[𝓝 x] G := by
    filter_upwards [hSopen.mem_nhds qS.property] with z hz
    have hqz : fderiv ℝ F z = u.val.2.1 (costaPhysicalHoleInteriorReading ε ⟨z, hz⟩) := by
      dsimp [F, S]
      exact (weightedOpenC2Graph_first_derivative α (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε) u ⟨z, hz⟩).fderiv
    rw [hqz]
    exact (openLiftReading_mem S (costaPhysicalHoleInteriorReading ε) u.val.2.1
      ⟨z, hz⟩).symm
  have hFderivFderiv : HasFDerivAt (fderiv ℝ F) H x :=
    hGderiv.congr_of_eventuallyEq heq
  have hA (z : ℂ) : HasFDerivAt A L z := by
    have hlin : HasFDerivAt (fun z : ℂ => c • z) L z := L.hasFDerivAt
    simpa [A] using hlin.const_add omega
  have hcomp := hFderivFderiv.comp y (hA y)
  have hTcomp : HasFDerivAt (fun z => T (fderiv ℝ F (A z)))
      (T.comp (H.comp L)) y := T.hasFDerivAt.comp y hcomp
  have hRdef : costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale =
      fun z => scale⁻¹ * F (A z) := by
    funext z
    rfl
  have hlocal : fderiv ℝ
      (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) =ᶠ[𝓝 y]
      fun z => T (fderiv ℝ F (A z)) := by
    have hpre : IsOpen (A ⁻¹' S) := hSopen.preimage (by
      dsimp [A]
      fun_prop)
    filter_upwards [hpre.mem_nhds (by
      change A y ∈ S
      exact qS.property)] with z hz
    let qz : CostaPhysicalHoleCarrier ε := costaPhysicalHoleInteriorReading ε ⟨A z, hz⟩
    have hFz : HasFDerivAt F (u.val.2.1 qz) (A z) := by
      dsimp [F, S]
      exact weightedOpenC2Graph_first_derivative α (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε) u ⟨A z, hz⟩
    have hscaled := (hFz.comp z (hA z)).const_mul (scale⁻¹)
    have hreadout : HasFDerivAt
        (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale)
        (T (u.val.2.1 qz)) z := by
      rw [hRdef]
      rw [hTapply]
      exact hscaled
    rw [hreadout.fderiv, hFz.fderiv]
  have hsecond := hTcomp.congr_of_eventuallyEq hlocal
  have hsecondEq : fderiv ℝ (fun z => fderiv ℝ
      (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) z) y =
      T.comp (H.comp L) := hsecond.fderiv
  rw [hsecondEq, costaPhysicalHoleHessianRescale_apply]


/-- The independent-scale Hessian bound only needs a positive fraction of the
observation scale to be controlled by the actual Costa weight. -/
theorem costaPhysicalHoleWeightScaleJacobiReadout_second_fderiv_norm_le_of_weight_ratio
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (scale κ : ℝ) (hscale : 0 < scale) (hκ : 0 < κ) (y : ℂ)
    (hy : omega + (scale / Real.pi) • y ∈ costaPhysicalHoleInteriorLift ε)
    (hscaleWeight : κ * scale ≤ costaPhysicalHoleWeight hHM ε
      (costaPhysicalHoleInteriorReading ε ⟨
        omega + (scale / Real.pi) • y, hy⟩)) :
    ‖fderiv ℝ (fun z => fderiv ℝ
      (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) z) y‖ ≤
      ‖u‖ / (κ * Real.pi ^ 2) := by
  let q := costaPhysicalHoleInteriorReading ε ⟨
    omega + (scale / Real.pi) • y, hy⟩
  let H := scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 q
  have hsource := (weightedOpenC2Graph_norm_iff α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε) (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε) u ‖u‖ (norm_nonneg u)).1 le_rfl
  have hweighted : costaPhysicalHoleWeight hHM ε q * ‖H‖ ≤ ‖u‖ := by
    dsimp [H]
    exact hsource.2.2.1 q
  have hscaleH : κ * scale * ‖H‖ ≤ ‖u‖ := by
    calc
      κ * scale * ‖H‖ ≤ costaPhysicalHoleWeight hHM ε q * ‖H‖ :=
        mul_le_mul_of_nonneg_right hscaleWeight (norm_nonneg H)
      _ ≤ ‖u‖ := hweighted
  rw [costaPhysicalHoleWeightScaleJacobiReadout_second_fderiv_eq
    hHM ε hε α u scale hscale y hy]
  have hHessianNorm := costaPhysicalHoleHessianRescale_norm_le scale hscale H
  calc
    ‖costaPhysicalHoleHessianRescale scale hscale H‖ ≤
        (scale / Real.pi ^ 2) * ‖H‖ := hHessianNorm
    _ = (scale * ‖H‖) / Real.pi ^ 2 := by ring
    _ = (κ * scale * ‖H‖) / (κ * Real.pi ^ 2) := by
      field_simp [ne_of_gt hκ, Real.pi_ne_zero]
    _ ≤ ‖u‖ / (κ * Real.pi ^ 2) :=
      div_le_div_of_nonneg_right hscaleH (by positivity)

/-- The weighted Holder seminorm controls the independent-scale Hessian on a
fixed physical hole. The close-pair condition is expressed in the rescaled
coordinates, while the actual Costa weight controls the local Holder radius. -/
theorem costaPhysicalHoleWeightScaleJacobiReadout_hessian_holder_close
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (scale : ℝ) (hscale : 0 < scale)
    (hscaleRadius : scale < costaArticleScaleRadius hHM)
    (y z : ℂ)
    (hy : omega + (scale / Real.pi) • y ∈ costaPhysicalHoleInteriorLift ε)
    (hz : omega + (scale / Real.pi) • z ∈ costaPhysicalHoleInteriorLift ε)
    (hscaleWeight : scale ≤ costaPhysicalHoleWeight hHM ε
      (costaPhysicalHoleInteriorReading ε ⟨
        omega + (scale / Real.pi) • y, hy⟩))
    (hclose : ‖y-z‖ < 1/8) :
    ‖fderiv ℝ (fun t => fderiv ℝ
        (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) t) y -
      fderiv ℝ (fun t => fderiv ℝ
        (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) t) z‖ ≤
      (‖u‖ / Real.pi ^ 2) * (‖y-z‖ / Real.pi) ^ (α : ℝ) := by
  by_cases hyz : y = z
  · subst z
    have hzero :
        ‖fderiv ℝ (fun t => fderiv ℝ
            (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) t) y -
          fderiv ℝ (fun t => fderiv ℝ
            (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) t) y‖ = 0 := by
      rw [sub_self]
      exact ContinuousLinearMap.opNorm_zero
    have hR : 0 ≤ (‖u‖ / Real.pi ^ 2) * (‖y-y‖ / Real.pi) ^ (α : ℝ) :=
      mul_nonneg (div_nonneg (norm_nonneg u) (sq_nonneg Real.pi))
        (Real.rpow_nonneg
          (div_nonneg (norm_nonneg (y-y)) Real.pi_pos.le) (α : ℝ))
    rw [hzero]
    exact hR
  let S := costaPhysicalHoleInteriorLift ε
  let c : ℝ := scale / Real.pi
  let A : ℂ → ℂ := fun t => omega + c • t
  let qyS : S := ⟨A y, by simpa [A, c] using hy⟩
  let qzS : S := ⟨A z, by simpa [A, c] using hz⟩
  let qy : CostaPhysicalHoleCarrier ε := costaPhysicalHoleInteriorReading ε qyS
  let qz : CostaPhysicalHoleCarrier ε := costaPhysicalHoleInteriorReading ε qzS
  let w : ℝ := costaPhysicalHoleWeight hHM ε qy
  let H : CostaPhysicalHoleCarrier ε → CostaRescaledHessianCLM :=
    scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
      (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
  let β : ℝ := 1 + (α : ℝ)
  have hc : 0 < c := by dsimp [c]; positivity
  have hr : 0 < ‖y-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyz)
  have hA_diff : A y - A z = c • (y-z) := by
    dsimp [A]
    ring
  have hcoverdist : ‖A y-A z‖ = c * ‖y-z‖ := by
    rw [hA_diff, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  have hscaleBound : costaArticleScaleRadius hHM ≤ Real.pi / 192 := by
    calc
      costaArticleScaleRadius hHM ≤ costaSaddleScaleRho := costaArticleScaleRadius_le hHM
      _ = Real.pi * costaSaddleScaleRadius / 24 := rfl
      _ ≤ Real.pi * (1 / 8) / 24 := by
        apply div_le_div_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left costaSaddleScaleRadius_le Real.pi_pos.le
        · norm_num
      _ = Real.pi / 192 := by ring
  have hscaleLe : scale ≤ Real.pi / 192 := hscaleRadius.le.trans hscaleBound
  have hcoverSmall : ‖A y-A z‖ ≤ 1/2 := by
    rw [hcoverdist]
    calc
      c * ‖y-z‖ ≤ c * (1/8) := (mul_lt_mul_of_pos_left hclose hc).le
      _ = scale / (8 * Real.pi) := by dsimp [c]; ring
      _ ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 8 * Real.pi)).2 (by nlinarith)
  have hdist : dist qy qz = c * ‖y-z‖ := by
    change dist (costaTorusProjection (A y)) (costaTorusProjection (A z)) = _
    rw [costaTorusProjection_dist_eq_of_norm_sub_le hcoverSmall, dist_eq_norm,
      hA_diff, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  have hdistpos : 0 < dist qy qz := by rw [hdist]; exact mul_pos hc hr
  have hneq : qy ≠ qz := by
    intro he
    exact (ne_of_gt hdistpos) (by simpa [he])
  have hwpos : 0 < w := by
    dsimp [w]
    exact costaPhysicalHoleWeight_pos hHM ε hε qy
  have hdistRho : c * ‖y-z‖ < w / (8 * Real.pi) := by
    calc
      c * ‖y-z‖ < c * (1/8) := mul_lt_mul_of_pos_left hclose hc
      _ = scale / (8 * Real.pi) := by dsimp [c]; ring
      _ ≤ w / (8 * Real.pi) :=
        div_le_div_of_nonneg_right hscaleWeight (by positivity)
  let p : LocalWeightedHolderPairs (CostaPhysicalHoleCarrier ε)
      (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi)) :=
    ⟨(qy, (qy, qz)), ⟨hneq, by
      constructor
      · have hradius : 0 < costaPhysicalHoleWeight hHM ε qy / (8 * Real.pi) :=
          div_pos hwpos (by positivity)
        simpa using hradius
      · rw [dist_comm, hdist]
        exact hdistRho⟩⟩
  have hsource := (weightedOpenC2Graph_norm_iff α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε) S (costaPhysicalHoleInteriorReading ε) u
    ‖u‖ (norm_nonneg u)).1 le_rfl
  have hholder : ‖localWeightedHolderDifference α
      (fun q => costaPhysicalHoleWeight hHM ε q ^ β)
      (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi)) H p‖ ≤ ‖u‖ := by
    simpa only [β] using hsource.2.2.2 p
  have hquot : ‖localWeightedHolderDifference α
      (fun q => costaPhysicalHoleWeight hHM ε q ^ β)
      (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi)) H p‖ =
      w ^ β * ‖H qy-H qz‖ / dist qy qz ^ (α : ℝ) := by
    simpa [p, w, β] using localWeightedHolderDifference_norm α
      (fun q => costaPhysicalHoleWeight hHM ε q ^ β)
      (fun q => costaPhysicalHoleWeight hHM ε q / (8 * Real.pi))
      (by
        intro q
        exact Real.rpow_nonneg
          (costaPhysicalHoleWeight_pos hHM ε hε q).le β) H p
  have hdiv : w ^ β * ‖H qy-H qz‖ / dist qy qz ^ (α : ℝ) ≤ ‖u‖ := by
    rw [← hquot]
    exact hholder
  have hdPowpos : 0 < dist qy qz ^ (α : ℝ) := Real.rpow_pos_of_pos hdistpos _
  have hweighted : w ^ β * ‖H qy-H qz‖ ≤ ‖u‖ * dist qy qz ^ (α : ℝ) :=
    (div_le_iff₀ hdPowpos).mp hdiv
  have hscalePow : 0 < scale ^ β := Real.rpow_pos_of_pos hscale β
  have hbasepow : scale ^ β ≤ w ^ β :=
    Real.rpow_le_rpow hscale.le hscaleWeight (by dsimp [β]; positivity)
  have hweightedScale : scale ^ β * ‖H qy-H qz‖ ≤
      ‖u‖ * dist qy qz ^ (α : ℝ) := by
    calc
      scale ^ β * ‖H qy-H qz‖ ≤ w ^ β * ‖H qy-H qz‖ :=
        mul_le_mul_of_nonneg_right hbasepow (norm_nonneg (H qy-H qz))
      _ ≤ ‖u‖ * dist qy qz ^ (α : ℝ) := hweighted
  have hHdiff : ‖H qy-H qz‖ ≤
      (‖u‖ * dist qy qz ^ (α : ℝ)) / (scale ^ β) := by
    apply (le_div_iff₀ hscalePow).2
    simpa only [mul_comm (‖H qy-H qz‖) (scale ^ β)] using hweightedScale
  have hdistPow : dist qy qz ^ (α : ℝ) =
      scale ^ (α : ℝ) * (‖y-z‖ / Real.pi) ^ (α : ℝ) := by
    rw [hdist]
    have hprod : c * ‖y-z‖ = scale * (‖y-z‖ / Real.pi) := by dsimp [c]; ring
    rw [hprod, Real.mul_rpow hscale.le
      (div_nonneg (norm_nonneg _) Real.pi_pos.le)]
  have hpowadd : scale ^ β = scale * scale ^ (α : ℝ) := by
    dsimp [β]
    rw [Real.rpow_add hscale, Real.rpow_one]
  have hyEq := costaPhysicalHoleWeightScaleJacobiReadout_second_fderiv_eq
    hHM ε hε α u scale hscale y hy
  have hzEq := costaPhysicalHoleWeightScaleJacobiReadout_second_fderiv_eq
    hHM ε hε α u scale hscale z hz
  rw [hyEq, hzEq]
  change ‖costaPhysicalHoleHessianRescale scale hscale (H qy) -
      costaPhysicalHoleHessianRescale scale hscale (H qz)‖ ≤ _
  have hmap : costaPhysicalHoleHessianRescale scale hscale (H qy-H qz) =
      costaPhysicalHoleHessianRescale scale hscale (H qy) -
        costaPhysicalHoleHessianRescale scale hscale (H qz) :=
    map_sub (costaPhysicalHoleHessianRescale scale hscale) (H qy) (H qz)
  calc
    ‖costaPhysicalHoleHessianRescale scale hscale (H qy) -
        costaPhysicalHoleHessianRescale scale hscale (H qz)‖ =
      ‖costaPhysicalHoleHessianRescale scale hscale (H qy-H qz)‖ := by rw [← hmap]
    _ ≤ (scale / Real.pi ^ 2) * ‖H qy-H qz‖ :=
      costaPhysicalHoleHessianRescale_norm_le scale hscale (H qy-H qz)
    _ ≤ (scale / Real.pi ^ 2) *
        ((‖u‖ * dist qy qz ^ (α : ℝ)) / (scale ^ β)) :=
      mul_le_mul_of_nonneg_left hHdiff (by positivity)
    _ = (‖u‖ / Real.pi ^ 2) * (‖y-z‖ / Real.pi) ^ (α : ℝ) := by
      rw [hdistPow, hpowadd]
      have hpowpos : 0 < scale ^ (α : ℝ) := Real.rpow_pos_of_pos hscale _
      field_simp [ne_of_gt hscale, ne_of_gt hpowpos, Real.pi_ne_zero]

/-- The Hessian rescaling is linear in the observation scale. -/
lemma costaPhysicalHoleHessianRescale_scale_smul
    (κ scale : ℝ) (hκ : 0 < κ) (hscale : 0 < scale)
    (H : CostaRescaledHessianCLM) :
    costaPhysicalHoleHessianRescale (κ * scale) (mul_pos hκ hscale) H =
      κ • costaPhysicalHoleHessianRescale scale hscale H := by
  ext v w
  simp only [costaPhysicalHoleHessianRescale_apply,
    costaPhysicalHoleGradientRescale_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul]
  have hbilinear (r : ℝ) (v w : ℂ) : H (r • v) (r • w) = r ^ 2 * H v w := by
    calc
      H (r • v) (r • w) = (r • H v) (r • w) := by
        rw [map_smul H r v]
      _ = r • (H v (r • w)) := by rw [smul_apply]
      _ = r • (r • H v w) := by rw [map_smul (H v) r w]
      _ = r ^ 2 * H v w := by simp only [smul_eq_mul]; ring
  rw [hbilinear, hbilinear]
  field_simp [ne_of_gt hκ, ne_of_gt hscale, Real.pi_ne_zero]

/-- The independent-scale Hessian Holder estimate remains uniform on an
annulus when the actual Costa weight controls a fixed fraction `κ` of the
observation scale. Shrinking the observation coordinate by `κ` reduces the
claim to the unit-fraction estimate, and the exact Hessian scaling restores
the factor in the modulus. -/
theorem costaPhysicalHoleWeightScaleJacobiReadout_hessian_holder_close_of_weight_ratio
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (scale κ : ℝ) (hscale : 0 < scale) (hscaleRadius : scale < costaArticleScaleRadius hHM)
    (hκ : 0 < κ) (hκle : κ ≤ 1) (y z : ℂ)
    (hy : omega + (scale / Real.pi) • y ∈ costaPhysicalHoleInteriorLift ε)
    (hz : omega + (scale / Real.pi) • z ∈ costaPhysicalHoleInteriorLift ε)
    (hscaleWeight : κ * scale ≤ costaPhysicalHoleWeight hHM ε
      (costaPhysicalHoleInteriorReading ε ⟨
        omega + (scale / Real.pi) • y, hy⟩))
    (hclose : ‖y-z‖ < κ / 8) :
    ‖fderiv ℝ (fun t => fderiv ℝ
        (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) t) y -
      fderiv ℝ (fun t => fderiv ℝ
        (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) t) z‖ ≤
      (‖u‖ / (κ * Real.pi ^ 2)) *
        ((‖y-z‖ / κ) / Real.pi) ^ (α : ℝ) := by
  by_cases hyz : y = z
  · subst z
    have hzero :
        ‖fderiv ℝ (fun t => fderiv ℝ
            (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) t) y -
          fderiv ℝ (fun t => fderiv ℝ
            (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) t) y‖ = 0 := by
      rw [sub_self]
      exact ContinuousLinearMap.opNorm_zero
    have hR : 0 ≤ (‖u‖ / (κ * Real.pi ^ 2)) *
        ((‖y-y‖ / κ) / Real.pi) ^ (α : ℝ) :=
      mul_nonneg (div_nonneg (norm_nonneg u) (by positivity))
        (Real.rpow_nonneg
          (div_nonneg (div_nonneg (norm_nonneg (y-y)) hκ.le) Real.pi_pos.le) _)
    rw [hzero]
    exact hR
  let y' : ℂ := κ⁻¹ • y
  let z' : ℂ := κ⁻¹ • z
  have hscale' : 0 < κ * scale := mul_pos hκ hscale
  have hscaleRadius' : κ * scale < costaArticleScaleRadius hHM := by
    calc
      κ * scale ≤ scale := by nlinarith [hκle, hscale.le]
      _ < costaArticleScaleRadius hHM := hscaleRadius
  have hpoint (t : ℂ) :
      omega + ((κ * scale) / Real.pi) • (κ⁻¹ • t) =
        omega + (scale / Real.pi) • t := by
    congr 1
    rw [smul_smul]
    congr 1
    field_simp [ne_of_gt hκ, Real.pi_ne_zero]
  have hy' : omega + ((κ * scale) / Real.pi) • y' ∈ costaPhysicalHoleInteriorLift ε := by
    change omega + ((κ * scale) / Real.pi) • (κ⁻¹ • y) ∈ costaPhysicalHoleInteriorLift ε
    rw [hpoint y]
    exact hy
  have hz' : omega + ((κ * scale) / Real.pi) • z' ∈ costaPhysicalHoleInteriorLift ε := by
    change omega + ((κ * scale) / Real.pi) • (κ⁻¹ • z) ∈ costaPhysicalHoleInteriorLift ε
    rw [hpoint z]
    exact hz
  have hqY : costaPhysicalHoleInteriorReading ε ⟨
        omega + ((κ * scale) / Real.pi) • y', hy'⟩ =
      costaPhysicalHoleInteriorReading ε ⟨
        omega + (scale / Real.pi) • y, hy⟩ := by
    apply congrArg (costaPhysicalHoleInteriorReading ε)
    apply Subtype.ext
    exact hpoint y
  have hratio' : κ * scale ≤ costaPhysicalHoleWeight hHM ε
      (costaPhysicalHoleInteriorReading ε ⟨
        omega + ((κ * scale) / Real.pi) • y', hy'⟩) := by
    rw [hqY]
    exact hscaleWeight
  have hsub : y' - z' = κ⁻¹ • (y-z) := by
    change κ⁻¹ • y - κ⁻¹ • z = κ⁻¹ • (y-z)
    rw [smul_sub]
  have hdist : ‖y' - z'‖ = (‖y-z‖ / κ) := by
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hκ)]
    field_simp [ne_of_gt hκ]
  have hclose' : ‖y'-z'‖ < 1/8 := by
    rw [hdist]
    apply (div_lt_iff₀ hκ).2
    calc
      ‖y-z‖ < κ / 8 := hclose
      _ = (1 / 8 : ℝ) * κ := by ring
  have hbase := costaPhysicalHoleWeightScaleJacobiReadout_hessian_holder_close
    hHM ε hε α u (κ * scale) hscale' hscaleRadius' y' z' hy' hz' hratio' hclose'
  have hHessianY :
      fderiv ℝ (fun t => fderiv ℝ
        (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u (κ * scale)) t) y' =
        κ • fderiv ℝ (fun t => fderiv ℝ
          (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) t) y := by
    rw [costaPhysicalHoleWeightScaleJacobiReadout_second_fderiv_eq
        hHM ε hε α u (κ * scale) hscale' y' hy',
      costaPhysicalHoleWeightScaleJacobiReadout_second_fderiv_eq
        hHM ε hε α u scale hscale y hy, hqY]
    exact costaPhysicalHoleHessianRescale_scale_smul κ scale hκ hscale
      (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
        (costaPhysicalHoleInteriorReading ε ⟨
          omega + (scale / Real.pi) • y, hy⟩))
  have hqZ : costaPhysicalHoleInteriorReading ε ⟨
        omega + ((κ * scale) / Real.pi) • z', hz'⟩ =
      costaPhysicalHoleInteriorReading ε ⟨
        omega + (scale / Real.pi) • z, hz⟩ := by
    apply congrArg (costaPhysicalHoleInteriorReading ε)
    apply Subtype.ext
    exact hpoint z
  have hHessianZ :
      fderiv ℝ (fun t => fderiv ℝ
        (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u (κ * scale)) t) z' =
        κ • fderiv ℝ (fun t => fderiv ℝ
          (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) t) z := by
    rw [costaPhysicalHoleWeightScaleJacobiReadout_second_fderiv_eq
        hHM ε hε α u (κ * scale) hscale' z' hz',
      costaPhysicalHoleWeightScaleJacobiReadout_second_fderiv_eq
        hHM ε hε α u scale hscale z hz, hqZ]
    exact costaPhysicalHoleHessianRescale_scale_smul κ scale hκ hscale
      (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
        (costaPhysicalHoleInteriorReading ε ⟨
          omega + (scale / Real.pi) • z, hz⟩))
  have hscaled : ‖κ • (fderiv ℝ (fun t => fderiv ℝ
        (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) t) y -
      fderiv ℝ (fun t => fderiv ℝ
        (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) t) z)‖ ≤
      (‖u‖ / Real.pi ^ 2) * ((‖y-z‖ / κ) / Real.pi) ^ (α : ℝ) := by
    calc
      ‖κ • (fderiv ℝ (fun t => fderiv ℝ
          (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) t) y -
        fderiv ℝ (fun t => fderiv ℝ
          (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) t) z)‖ =
          ‖(κ • fderiv ℝ (fun t => fderiv ℝ
            (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) t) y) -
          (κ • fderiv ℝ (fun t => fderiv ℝ
            (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) t) z)‖ := by
              rw [smul_sub]
      _ = ‖fderiv ℝ (fun t => fderiv ℝ
          (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u (κ * scale)) t) y' -
        fderiv ℝ (fun t => fderiv ℝ
          (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u (κ * scale)) t) z'‖ := by
            rw [← hHessianY, ← hHessianZ]
      _ ≤ (‖u‖ / Real.pi ^ 2) * ((‖y-z‖ / κ) / Real.pi) ^ (α : ℝ) := by
        simpa [hdist] using hbase
  have hD : ‖fderiv ℝ (fun t => fderiv ℝ
        (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) t) y -
      fderiv ℝ (fun t => fderiv ℝ
        (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) t) z‖ ≤
      (1 / κ) * ((‖u‖ / Real.pi ^ 2) *
        ((‖y-z‖ / κ) / Real.pi) ^ (α : ℝ)) := by
    calc
      ‖fderiv ℝ (fun t => fderiv ℝ
          (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) t) y -
        fderiv ℝ (fun t => fderiv ℝ
          (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) t) z‖ =
          ‖κ⁻¹ • (κ • (fderiv ℝ (fun t => fderiv ℝ
            (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) t) y -
          fderiv ℝ (fun t => fderiv ℝ
            (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) t) z))‖ := by
              congr 1
              rw [smul_smul, inv_mul_cancel₀ hκ.ne', one_smul]
      _ ≤ ‖κ⁻¹‖ * ‖κ • (fderiv ℝ (fun t => fderiv ℝ
            (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) t) y -
          fderiv ℝ (fun t => fderiv ℝ
            (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) t) z)‖ :=
          ContinuousLinearMap.opNorm_smul_le _ _
      _ = (1 / κ) * ‖κ • (fderiv ℝ (fun t => fderiv ℝ
            (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) t) y -
          fderiv ℝ (fun t => fderiv ℝ
            (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) t) z)‖ := by
          rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hκ)]
          ring
      _ ≤ (1 / κ) * ((‖u‖ / Real.pi ^ 2) *
          ((‖y-z‖ / κ) / Real.pi) ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left hscaled (by positivity)
  have hfactor : (1 / κ) * ((‖u‖ / Real.pi ^ 2) *
        ((‖y-z‖ / κ) / Real.pi) ^ (α : ℝ)) =
      (‖u‖ / (κ * Real.pi ^ 2)) *
        ((‖y-z‖ / κ) / Real.pi) ^ (α : ℝ) := by
    field_simp [ne_of_gt hκ, Real.pi_ne_zero]
  calc
    ‖fderiv ℝ (fun t => fderiv ℝ
        (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) t) y -
      fderiv ℝ (fun t => fderiv ℝ
        (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) t) z‖ ≤
      (1 / κ) * ((‖u‖ / Real.pi ^ 2) *
        ((‖y-z‖ / κ) / Real.pi) ^ (α : ℝ)) := hD
    _ = (‖u‖ / (κ * Real.pi ^ 2)) *
        ((‖y-z‖ / κ) / Real.pi) ^ (α : ℝ) := hfactor

/-- If the physical hole is small compared with the observation scale, every
fixed annulus bounded away from the saddle lies in the true moving interior.
The inclusion uses the actual Costa position norm and keeps both scales
independent in the conclusion. -/
theorem costaPhysicalHoleInteriorLift_contains_weight_scale_annulus_eventually
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (ha : 0 < a) (hab : a ≤ b)
    (ε scale : ℕ → ℝ) (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (𝓝 0))
    (hratio : Tendsto (fun n => ε n / scale n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ y : ℂ, a ≤ ‖y‖ → ‖y‖ ≤ b →
      omega + (scale n / Real.pi) • y ∈ costaPhysicalHoleInteriorLift (ε n) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let δ : ℝ := 1/4
  have hδ : 0 < δ := by norm_num [δ]
  have hδlt : δ < 1 := by norm_num [δ]
  obtain ⟨r, hr, hrelative⟩ :=
    Metric.eventually_nhds_iff.mp (costaEuclideanPositionScale_eventually_relative δ hδ)
  let R : ℝ := costaArticleScaleRadius hHM
  let scaleBound : ℝ := min (r * Real.pi / (2 * b)) (R / (2 * b))
  have hscaleBound : 0 < scaleBound := by
    dsimp [scaleBound, R]
    exact lt_min (by positivity) (by positivity [costaArticleScaleRadius_pos hHM])
  have hscaleSmall : ∀ᶠ n in atTop, scale n < scaleBound :=
    hscale.eventually (Iio_mem_nhds hscaleBound)
  have hratioSmall : ∀ᶠ n in atTop, ε n / scale n < a / 2 :=
    hratio.eventually (Iio_mem_nhds (by positivity : 0 < a / 2))
  filter_upwards [hscaleSmall, hratioSmall] with n hscaleN hratioN
  intro y hylo hyhi
  have hscaleR : scale n * b < r * Real.pi / 2 := by
    have hlt := mul_lt_mul_of_pos_right
      (lt_of_lt_of_le hscaleN (min_le_left _ _)) hb
    calc
      scale n * b < (r * Real.pi / (2 * b)) * b := hlt
      _ = r * Real.pi / 2 := by field_simp [ne_of_gt hb]
  have hscaleArticle : scale n * b < R / 2 := by
    have hlt := mul_lt_mul_of_pos_right
      (lt_of_lt_of_le hscaleN (min_le_right _ _)) hb
    calc
      scale n * b < (R / (2 * b)) * b := hlt
      _ = R / 2 := by field_simp [ne_of_gt hb]
  let z : ℂ := omega + (scale n / Real.pi) • y
  have hd : ‖z - omega‖ = (scale n / Real.pi) * ‖y‖ := by
    calc
      ‖z - omega‖ = ‖(scale n / Real.pi) • y‖ := by simp [z]
      _ = |scale n / Real.pi| * ‖y‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ = (scale n / Real.pi) * ‖y‖ := by
        rw [abs_of_pos (div_pos (hscalePos n) Real.pi_pos)]
  have hdistlt : ‖z - omega‖ < r := by
    rw [hd]
    calc
      (scale n / Real.pi) * ‖y‖ ≤ (scale n / Real.pi) * b :=
        mul_le_mul_of_nonneg_left hyhi (div_nonneg (hscalePos n).le Real.pi_pos.le)
      _ = (scale n * b) / Real.pi := by ring
      _ < r / 2 := by
        rw [div_lt_iff₀ Real.pi_pos]
        nlinarith [hscaleR]
      _ < r := by linarith
  have hzball : z ∈ ball omega r := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hdistlt
  have hrelativeZ := hrelative (by simpa [Metric.mem_ball] using hzball)
  have hpositionLower : (3/4 : ℝ) * scale n * ‖y‖ ≤ ‖costaEuclideanCover z‖ := by
    calc
      (3/4 : ℝ) * scale n * ‖y‖ =
          (1 - δ) * Real.pi * ‖z - omega‖ := by
            rw [hd]
            norm_num [δ]
            field_simp [Real.pi_ne_zero]
      _ ≤ ‖costaEuclideanCover z‖ := hrelativeZ.1
  have hholeBelowPosition : ε n < ‖costaEuclideanCover z‖ := by
    have hεscale : ε n < scale n * (a / 2) := by
      simpa [mul_comm] using (div_lt_iff₀ (hscalePos n)).mp hratioN
    have hmargin : scale n * (a / 2) ≤ (3/4 : ℝ) * scale n * ‖y‖ := by
      have htimes := mul_le_mul_of_nonneg_left hylo (hscalePos n).le
      have hnonneg : 0 ≤ scale n * ‖y‖ := mul_nonneg (hscalePos n).le (norm_nonneg y)
      nlinarith
    exact hεscale.trans_le (hmargin.trans hpositionLower)
  have hlocalball : ‖z - omega‖ ≤ costaSaddleScaleRadius / 24 := by
    rw [hd]
    have hdistBound : (scale n / Real.pi) * ‖y‖ ≤ (scale n * b) / Real.pi := by
      calc
        (scale n / Real.pi) * ‖y‖ ≤ (scale n / Real.pi) * b :=
          mul_le_mul_of_nonneg_left hyhi (div_nonneg (hscalePos n).le Real.pi_pos.le)
        _ = (scale n * b) / Real.pi := by ring
    calc
      (scale n / Real.pi) * ‖y‖ ≤ (scale n * b) / Real.pi := hdistBound
      _ ≤ (R / 2) / Real.pi :=
        (div_lt_div_of_pos_right hscaleArticle Real.pi_pos).le
      _ = R / (2 * Real.pi) := by ring
      _ ≤ costaSaddleScaleRho / Real.pi := by
        dsimp [R]
        apply (div_le_div_iff₀ (by positivity : 0 < 2 * Real.pi) Real.pi_pos).2
        have hpi2 : Real.pi ≤ 2 * Real.pi := by
          rw [two_mul]
          exact le_add_of_nonneg_right Real.pi_pos.le
        have hρpos : 0 < costaSaddleScaleRho := by
          exact lt_of_lt_of_le (costaArticleScaleRadius_pos hHM)
            (costaArticleScaleRadius_le hHM)
        calc
          costaArticleScaleRadius hHM * Real.pi ≤ costaSaddleScaleRho * Real.pi :=
            mul_le_mul_of_nonneg_right (costaArticleScaleRadius_le hHM) Real.pi_pos.le
          _ ≤ costaSaddleScaleRho * (2 * Real.pi) :=
            mul_le_mul_of_nonneg_left hpi2 hρpos.le
      _ = costaSaddleScaleRadius / 24 := by
        simp [costaSaddleScaleRho]
        field_simp [Real.pi_ne_zero]
  have hzcontrolball : z ∈ Metric.closedBall omega (2 * costaSaddleScaleRadius) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hlocalball.trans (by nlinarith [costaSaddleScaleRadius_pos])
  have hzcontrol := costaSaddleScaleRadius_control z hzcontrolball
  let qreg : costaRegularTorusOpen := ⟨costaTorusProjection z,
    (mem_costaRegularTorusDomain z).mpr hzcontrol.1⟩
  have hmap : costaEuclideanTorusMap qreg = costaEuclideanCover z := by
    dsimp [qreg]
    exact costaEuclideanTorusMap_lift hzcontrol.1
  have hpositionUpperStrict : ‖costaEuclideanTorusMap qreg‖ <
      6 * costaArticleScaleRadius hHM := by
    rw [hmap]
    have hdistBound : ‖z - omega‖ ≤ (scale n * b) / Real.pi := by
      rw [hd]
      calc
        (scale n / Real.pi) * ‖y‖ ≤ (scale n / Real.pi) * b :=
          mul_le_mul_of_nonneg_left hyhi (div_nonneg (hscalePos n).le Real.pi_pos.le)
        _ = (scale n * b) / Real.pi := by ring
    calc
      ‖costaEuclideanCover z‖ ≤ (3 * Real.pi / 2) * ‖z - omega‖ := hzcontrol.2.2
      _ ≤ (3 * Real.pi / 2) * ((scale n * b) / Real.pi) :=
        mul_le_mul_of_nonneg_left hdistBound (by positivity)
      _ = (3 / 2 : ℝ) * (scale n * b) := by field_simp [Real.pi_ne_zero]
      _ < 6 * costaArticleScaleRadius hHM := by
        have hRpos := costaArticleScaleRadius_pos hHM
        dsimp [R] at hscaleArticle
        nlinarith [hscaleArticle, hRpos]
  have hpositionUpper : ‖costaEuclideanTorusMap qreg‖ ≤
      6 * costaArticleScaleRadius hHM := hpositionUpperStrict.le
  have hscaleEq := (costaArticleScaleRadius_physical hHM qreg hpositionUpper).2
  have hinvariant : ε n < costaInvariantTorusSaddleScale qreg.val := by
    rw [hscaleEq, hmap]
    exact hholeBelowPosition
  have hopen : IsOpen {q : CostaParameterTorus |
      ε n < costaInvariantTorusSaddleScale q} :=
    isOpen_lt continuous_const costaInvariantTorusSaddleScale_continuous
  have hsubset : {q : CostaParameterTorus |
      ε n < costaInvariantTorusSaddleScale q} ⊆ costaPhysicalHoleDomain (ε n) := by
    intro q' hq'
    change ε n < costaInvariantTorusSaddleScale q' at hq'
    exact le_of_lt hq'
  have hinside : costaTorusProjection z ∈ interior (costaPhysicalHoleDomain (ε n)) :=
    hopen.subset_interior_iff.mpr hsubset hinvariant
  change z ∈ costaPhysicalHoleInteriorLift (ε n)
  exact hinside

end SteklovLean.Costa
