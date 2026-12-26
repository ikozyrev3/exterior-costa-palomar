module

public import SteklovLean.Costa.RescaledMovingHoleJacobi

@[expose] public section

/-! # Pointwise X-norm control for the moving-hole blow-up

The weighted source norm controls the actual field by its saddle weight.
After the article rescaling this gives an exact pointwise bound, with the
geometric weight ratio left explicit for later compact-set estimates.
-/
noncomputable section
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Costa

open Filter Metric
open scoped Topology NNReal

/-- First-order relative asymptotics of the actual Costa position norm at the
saddle. The error is an arbitrary positive fraction of the linear scale, not
the coarse fixed-factor estimate used to build the cutoff radius. -/
lemma costaEuclideanPositionScale_eventually_relative (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ z in 𝓝 omega,
      (1 - δ) * Real.pi * ‖z - omega‖ ≤ ‖costaEuclideanCover z‖ ∧
        ‖costaEuclideanCover z‖ ≤ (1 + δ) * Real.pi * ‖z - omega‖ := by
  have h := (hasFDerivAt_costaEuclideanCover omega_mem_costaRegularParameters).isLittleO.bound
    (mul_pos hδ Real.pi_pos)
  simp only [costaEuclideanCover_omega, sub_zero] at h
  filter_upwards [h] with z hz
  have hl := norm_le_norm_sub_add
    (costaEuclideanDifferential omega (z - omega)) (costaEuclideanCover z)
  have hu := norm_le_norm_sub_add
    (costaEuclideanCover z) (costaEuclideanDifferential omega (z - omega))
  rw [norm_sub_rev] at hl
  have hn := costaEuclideanDifferential_omega_norm (z - omega)
  constructor <;> linarith

/-- Every fixed closed annulus strictly outside the unit circle eventually
lies in the actual moving physical-hole interior in the article's rescaled
coordinates. The boundary radius is obtained from the exact first-order
position asymptotics of the Costa immersion. -/
theorem costaPhysicalHoleInteriorLift_contains_rescaled_annulus_eventually
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (ha : 1 < a) (hab : a ≤ b) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ y : ℂ, a ≤ ‖y‖ → ‖y‖ ≤ b →
        omega + (ε / Real.pi) • y ∈ costaPhysicalHoleInteriorLift ε := by
  have hb : 0 < b := lt_of_lt_of_le (by linarith) hab
  let δ : ℝ := (a - 1) / (2 * a)
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hδlt : δ < 1 := by
    dsimp [δ]
    rw [div_lt_one (by positivity : 0 < 2 * a)]
    nlinarith [ha]
  have hmargin : 1 < (1 - δ) * a := by
    dsimp [δ]
    have ha0 : a ≠ 0 := ne_of_gt (by linarith)
    field_simp [ha0]
    nlinarith [ha]
  obtain ⟨r, hr, hrelative⟩ :=
    Metric.eventually_nhds_iff.mp (costaEuclideanPositionScale_eventually_relative δ hδ)
  let ρ := costaArticleScaleRadius hHM
  let ε₀ := min (r * Real.pi / (2 * b)) (ρ / (2 * b))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀, ρ]
    exact lt_min (by positivity) (by positivity [costaArticleScaleRadius_pos hHM])
  refine ⟨ε₀, hε₀, fun ε hε hε₀' y hylo hyhi => ?_⟩
  have hεr : ε < r * Real.pi / (2 * b) := lt_of_lt_of_le hε₀' (min_le_left _ _)
  have hερ : ε < ρ / (2 * b) := lt_of_lt_of_le hε₀' (min_le_right _ _)
  have hεb_r : ε * b < r * Real.pi / 2 := by
    calc
      ε * b < (r * Real.pi / (2 * b)) * b := mul_lt_mul_of_pos_right hεr hb
      _ = r * Real.pi / 2 := by field_simp [ne_of_gt hb]
  have hεb_ρ : ε * b < ρ / 2 := by
    calc
      ε * b < (ρ / (2 * b)) * b := mul_lt_mul_of_pos_right hερ hb
      _ = ρ / 2 := by field_simp [ne_of_gt hb]
  let z : ℂ := omega + (ε / Real.pi) • y
  have hd : ‖z - omega‖ = (ε / Real.pi) * ‖y‖ := by
    calc
      ‖z - omega‖ = ‖(ε / Real.pi) • y‖ := by simp [z]
      _ = |ε / Real.pi| * ‖y‖ := norm_smul _ _
      _ = (ε / Real.pi) * ‖y‖ := by rw [abs_of_pos (div_pos hε Real.pi_pos)]
  have hdist_lt : ‖z - omega‖ < r := by
    rw [hd]
    calc
      (ε / Real.pi) * ‖y‖ ≤ (ε / Real.pi) * b :=
        mul_le_mul_of_nonneg_left hyhi (div_nonneg hε.le Real.pi_pos.le)
      _ = (ε * b) / Real.pi := by ring
      _ < r / 2 := by
        rw [div_lt_iff₀ Real.pi_pos]
        nlinarith [hεb_r]
      _ < r := by linarith
  have hzball : z ∈ ball omega r := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hdist_lt
  have hrelative_z := hrelative (by simpa [Metric.mem_ball] using hzball)
  have hrelLower : (1 - δ) * ε * ‖y‖ ≤ ‖costaEuclideanCover z‖ := by
    calc
      (1 - δ) * ε * ‖y‖ = (1 - δ) * Real.pi * ‖z - omega‖ := by
        rw [hd]
        field_simp [Real.pi_ne_zero]
      _ ≤ ‖costaEuclideanCover z‖ := hrelative_z.1
  have hpositionLower : ε < ‖costaEuclideanCover z‖ := by
    calc
      ε < (1 - δ) * ε * a := by
        have := mul_lt_mul_of_pos_right hmargin hε
        nlinarith
      _ ≤ (1 - δ) * ε * ‖y‖ :=
        mul_le_mul_of_nonneg_left hylo (mul_nonneg (sub_nonneg.mpr hδlt.le) hε.le)
      _ ≤ ‖costaEuclideanCover z‖ := hrelLower
  have hposUpper : ‖costaEuclideanCover z‖ ≤ 2 * (ε * ‖y‖) := by
    calc
      ‖costaEuclideanCover z‖ ≤ (1 + δ) * Real.pi * ‖z - omega‖ := hrelative_z.2
      _ = (1 + δ) * (ε * ‖y‖) := by rw [hd]; field_simp [Real.pi_ne_zero]
      _ ≤ 2 * (ε * ‖y‖) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hε.le (norm_nonneg y))
  have hεy : ε * ‖y‖ ≤ ε * b := mul_le_mul_of_nonneg_left hyhi hε.le
  have hpos6 : ‖costaEuclideanCover z‖ ≤ 6 * ρ := by
    have hposρ : ‖costaEuclideanCover z‖ < ρ := by
      calc
        ‖costaEuclideanCover z‖ ≤ 2 * (ε * ‖y‖) := hposUpper
        _ ≤ 2 * (ε * b) := mul_le_mul_of_nonneg_left hεy (by norm_num)
        _ < ρ := by linarith [hεb_ρ]
    calc
      ‖costaEuclideanCover z‖ ≤ ρ := hposρ.le
      _ ≤ 6 * ρ := by nlinarith [costaArticleScaleRadius_pos hHM]
  have hzcontrol := costaSaddleScaleRadius_control z (by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hlocal : ‖z - omega‖ < ρ / (2 * Real.pi) := by
      rw [hd]
      calc
        (ε / Real.pi) * ‖y‖ ≤ (ε / Real.pi) * b :=
          mul_le_mul_of_nonneg_left hyhi (div_nonneg hε.le Real.pi_pos.le)
        _ = (ε * b) / Real.pi := by ring
        _ < (ρ / 2) / Real.pi := div_lt_div_of_pos_right hεb_ρ Real.pi_pos
        _ = ρ / (2 * Real.pi) := by ring
    have hρR : ρ / (2 * Real.pi) ≤ costaSaddleScaleRadius / 48 := by
      calc
        ρ / (2 * Real.pi) ≤ costaSaddleScaleRho / (2 * Real.pi) :=
          div_le_div_of_nonneg_right (costaArticleScaleRadius_le hHM) (by positivity)
        _ = costaSaddleScaleRadius / 48 := by
          simp [costaSaddleScaleRho]
          field_simp [Real.pi_ne_zero]
          ring
    exact hlocal.le.trans (hρR.trans (by nlinarith [costaSaddleScaleRadius_pos]))
  )
  have hregular : z ∈ costaRegularParameters := hzcontrol.1
  let q : costaRegularTorusOpen :=
    ⟨costaTorusProjection z, (mem_costaRegularTorusDomain z).mpr hregular⟩
  have hmap : costaEuclideanTorusMap q = costaEuclideanCover z := by
    dsimp [q]
    exact costaEuclideanTorusMap_lift hregular
  have hqscale := costaArticleScaleRadius_physical hHM q (by rw [hmap]; exact hpos6)
  have hphysical : costaInvariantTorusSaddleScale q.val = ‖costaEuclideanCover z‖ := by
    calc
      costaInvariantTorusSaddleScale q.val = ‖costaEuclideanTorusMap q‖ := hqscale.2
      _ = ‖costaEuclideanCover z‖ := by rw [hmap]
  have hstrict : ε < costaInvariantTorusSaddleScale (costaTorusProjection z) := by
    simpa [q] using hphysical ▸ hpositionLower
  have hsub : {p : CostaParameterTorus | ε < costaInvariantTorusSaddleScale p} ⊆
      costaPhysicalHoleDomain ε := by
    intro p hp
    change ε < costaInvariantTorusSaddleScale p at hp
    exact le_of_lt hp
  have hzInterior : costaTorusProjection z ∈ interior (costaPhysicalHoleDomain ε) :=
    (isOpen_lt continuous_const costaInvariantTorusSaddleScale_continuous).subset_interior_iff.mpr
      hsub hstrict
  change costaTorusProjection z ∈ interior (costaPhysicalHoleDomain ε)
  simpa [z] using hzInterior

/-- In the local saddle chart, the actual article weight is at most
`3 ε |y| / 2` at a rescaled point whose unscaled displacement stays within
the article scale radius. The estimate uses the computed differential of the
actual Costa immersion and the exact article weight on `U₂`. -/
theorem costaPhysicalHoleWeight_rescaled_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (y : ℂ) (q : CostaPhysicalHoleCarrier ε)
    (hq : q.val = costaTorusProjection (omega + (ε / Real.pi) • y))
    (hlocal : ε * ‖y‖ ≤ costaArticleScaleRadius hHM) :
    costaPhysicalHoleWeight hHM ε q ≤ (3 / 2 : ℝ) * ε * ‖y‖ := by
  let z : ℂ := omega + (ε / Real.pi) • y
  have hd : ‖z - omega‖ = (ε / Real.pi) * ‖y‖ := by
    calc
      ‖z - omega‖ = ‖(ε / Real.pi) • y‖ := by simp [z]
      _ = |ε / Real.pi| * ‖y‖ := norm_smul _ _
      _ = (ε / Real.pi) * ‖y‖ := by rw [abs_of_pos (div_pos hε Real.pi_pos)]
  have hratio : (ε / Real.pi) * ‖y‖ ≤
      costaArticleScaleRadius hHM / Real.pi := by
    calc
      (ε / Real.pi) * ‖y‖ = (ε * ‖y‖) / Real.pi := by ring
      _ ≤ costaArticleScaleRadius hHM / Real.pi :=
        div_le_div_of_nonneg_right hlocal Real.pi_pos.le
  have hlocalball : ‖z - omega‖ ≤ costaSaddleScaleRadius / 24 := by
    rw [hd]
    calc
      _ ≤ costaArticleScaleRadius hHM / Real.pi := hratio
      _ ≤ costaSaddleScaleRho / Real.pi :=
        div_le_div_of_nonneg_right (costaArticleScaleRadius_le hHM) Real.pi_pos.le
      _ = costaSaddleScaleRadius / 24 := by
        simp [costaSaddleScaleRho]
        field_simp [Real.pi_ne_zero]
  have hzball : z ∈ closedBall omega (2 * costaSaddleScaleRadius) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hlocalball.trans (by nlinarith [costaSaddleScaleRadius_pos])
  have hcontrol := costaSaddleScaleRadius_control z hzball
  have hpos : costaTorusPositionNorm (costaTorusProjection z) =
      ‖costaEuclideanCover z‖ := costaTorusPositionNorm_coe hcontrol.1
  have hposUpper : ‖costaEuclideanCover z‖ ≤ (3 / 2 : ℝ) * ε * ‖y‖ := by
    calc
      ‖costaEuclideanCover z‖ ≤ (3 * Real.pi / 2) * ‖z - omega‖ := hcontrol.2.2
      _ = (3 / 2 : ℝ) * ε * ‖y‖ := by rw [hd]; field_simp [Real.pi_ne_zero]
  have hregular : costaTorusProjection z ∈ costaRegularTorusDomain :=
    (mem_costaRegularTorusDomain z).mpr hcontrol.1
  have hpositionSmall : costaTorusPositionNorm q.val <
      2 * costaArticleScaleRadius hHM := by
    rw [hq, hpos]
    calc
      ‖costaEuclideanCover z‖ ≤ (3 / 2 : ℝ) * ε * ‖y‖ := hposUpper
      _ = (3 / 2 : ℝ) * (ε * ‖y‖) := by ring
      _ ≤ (3 / 2 : ℝ) * costaArticleScaleRadius hHM :=
        mul_le_mul_of_nonneg_left hlocal (by norm_num)
      _ < 2 * costaArticleScaleRadius hHM := by
        nlinarith [costaArticleScaleRadius_pos hHM]
  have hU2 : q.val ∈ costaArticlePhysicalU2 hHM := by
    change q.val ∈ costaRegularTorusDomain ∧
      costaTorusPositionNorm q.val < 2 * costaArticleScaleRadius hHM
    exact ⟨hq ▸ hregular, hpositionSmall⟩
  change costaArticleSaddleWeight hHM q.val ≤ _
  rw [costaArticleSaddleWeight_eq_position_on_U2 hHM q.val hU2, hq, hpos]
  exact hposUpper

/-- At every point of the moving interior, the rescaled source value is
bounded by the actual saddle weight divided by ε times the source X norm. -/
theorem costaPhysicalHoleRescaledJacobiReadout_norm_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (y : ℂ)
    (hy : omega + (ε / Real.pi) • y ∈ costaPhysicalHoleInteriorLift ε) :
    ‖costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u y‖ ≤
      (costaPhysicalHoleWeight hHM ε
        (costaPhysicalHoleInteriorReading ε ⟨omega + (ε / Real.pi) • y, hy⟩) / ε) * ‖u‖ := by
  let z : ℂ := omega + (ε / Real.pi) • y
  let q : CostaPhysicalHoleCarrier ε := costaPhysicalHoleInteriorReading ε ⟨z, by simpa [z] using hy⟩
  let w : ℝ := costaPhysicalHoleWeight hHM ε q
  have hw : 0 < w := costaPhysicalHoleWeight_pos hHM ε hε q
  have hsource := (weightedOpenC2Graph_norm_iff α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε)
    (costaPhysicalHoleInteriorLift ε) (costaPhysicalHoleInteriorReading ε) u
    ‖u‖ (norm_nonneg u)).1 le_rfl
  have hu : ‖u.val.1 q‖ ≤ ‖u‖ := hsource.1 q
  have hread :
      openLiftReading (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε)
        (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1) z =
        w * u.val.1 q := by
    rw [openLiftReading_mem _ _ _ ⟨z, by simpa [z] using hy⟩]
    rw [localWeightedHolderScalarMultiplier_apply]
    rfl
  have hvalue : costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u y =
      ε⁻¹ * (w * u.val.1 q) := by
    simp only [costaPhysicalHoleRescaledJacobiReadout]
    rw [hread]
  rw [hvalue, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hε), abs_mul,
    abs_of_pos hw]
  calc
    ε⁻¹ * (w * |u.val.1 q|) = (ε⁻¹ * w) * |u.val.1 q| := by ring
    _ ≤ (ε⁻¹ * w) * ‖u‖ := by
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hu)
        (by positivity)
    _ = (w / ε) * ‖u‖ := by
      rw [div_eq_mul_inv]
      ring

/-- The local geometric weight estimate removes ε from the value bound.
Thus fields with bounded X norm are uniformly bounded on bounded rescaled
coordinates, at every point that belongs to the moving interior. -/
theorem costaPhysicalHoleRescaledJacobiReadout_norm_le_local
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (y : ℂ)
    (hy : omega + (ε / Real.pi) • y ∈ costaPhysicalHoleInteriorLift ε)
    (hlocal : ε * ‖y‖ ≤ costaArticleScaleRadius hHM) :
    ‖costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u y‖ ≤
      (3 / 2 : ℝ) * ‖y‖ * ‖u‖ := by
  let q := costaPhysicalHoleInteriorReading ε ⟨omega + (ε / Real.pi) • y, hy⟩
  have hweight : costaPhysicalHoleWeight hHM ε q ≤
      (3 / 2 : ℝ) * ε * ‖y‖ :=
    costaPhysicalHoleWeight_rescaled_le hHM ε hε y q rfl hlocal
  have hratio : costaPhysicalHoleWeight hHM ε q / ε ≤ (3 / 2 : ℝ) * ‖y‖ := by
    apply (div_le_iff₀ hε).2
    nlinarith [hweight]
  calc
    ‖costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u y‖ ≤
        (costaPhysicalHoleWeight hHM ε q / ε) * ‖u‖ := by
      simpa only [q] using costaPhysicalHoleRescaledJacobiReadout_norm_le
        hHM ε hε α u y hy
    _ ≤ (3 / 2 : ℝ) * ‖y‖ * ‖u‖ :=
      mul_le_mul_of_nonneg_right hratio (norm_nonneg u)

/-- The rescaled first derivative is uniformly controlled by the actual
first-derivative component of the weighted X norm. The affine change of
coordinates contributes exactly `1/π`. -/
theorem costaPhysicalHoleRescaledJacobiReadout_fderiv_norm_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (y : ℂ)
    (hy : omega + (ε / Real.pi) • y ∈ costaPhysicalHoleInteriorLift ε) :
    ‖fderiv ℝ (costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u) y‖ ≤
      ‖u‖ / Real.pi := by
  let S := costaPhysicalHoleInteriorLift ε
  let c : ℝ := ε / Real.pi
  let x : ℂ := omega + c • y
  let q : CostaPhysicalHoleCarrier ε := costaPhysicalHoleInteriorReading ε ⟨x, by
    simpa [x, c] using hy⟩
  let F : ℂ → ℝ := openLiftReading S (costaPhysicalHoleInteriorReading ε)
    (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
  let D : ℂ →L[ℝ] ℝ := u.val.2.1 q
  have hsource := (weightedOpenC2Graph_norm_iff α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε) S (costaPhysicalHoleInteriorReading ε) u
    ‖u‖ (norm_nonneg u)).1 le_rfl
  have hD : ‖D‖ ≤ ‖u‖ := hsource.2.1 q
  have hF : HasFDerivAt F D x := by
    dsimp [F, D, q, S]
    exact weightedOpenC2Graph_first_derivative α (costaPhysicalHoleWeight hHM ε)
      (costaPhysicalHoleWeight_pos hHM ε hε) (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε) u ⟨x, by simpa [x, c] using hy⟩
  have hlin : HasFDerivAt (fun z : ℂ => c • z)
      (c • ContinuousLinearMap.id ℝ ℂ) y :=
    (c • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt
  have haffine : HasFDerivAt (fun z : ℂ => omega + c • z)
      (c • ContinuousLinearMap.id ℝ ℂ) y := by
    convert hlin.const_add omega using 1
  have hcomp := hF.comp y haffine
  have hscaled := hcomp.const_mul (ε⁻¹)
  have hderiv : fderiv ℝ (costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u) y =
      ε⁻¹ • (D.comp (c • ContinuousLinearMap.id ℝ ℂ)) := by
    apply HasFDerivAt.fderiv
    change HasFDerivAt (fun z : ℂ => ε⁻¹ * F (omega + c • z)) _ y
    exact hscaled
  have hc : 0 < c := div_pos hε Real.pi_pos
  have hlinNorm : ‖c • ContinuousLinearMap.id ℝ ℂ‖ = c := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    simp
  calc
    ‖fderiv ℝ (costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u) y‖ =
        ‖ε⁻¹ • (D.comp (c • ContinuousLinearMap.id ℝ ℂ))‖ := by rw [hderiv]
    _ = ε⁻¹ * ‖D.comp (c • ContinuousLinearMap.id ℝ ℂ)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
    _ ≤ ε⁻¹ * (‖D‖ * ‖c • ContinuousLinearMap.id ℝ ℂ‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le D _)
        (by positivity)
    _ = ε⁻¹ * (‖D‖ * c) := by rw [hlinNorm]
    _ = ‖D‖ / Real.pi := by
      dsimp [c]
      field_simp [ne_of_gt hε, Real.pi_ne_zero]
    _ ≤ ‖u‖ / Real.pi := div_le_div_of_nonneg_right hD Real.pi_pos.le


/-- The full second derivative of the article's rescaled field is uniformly
bounded on the moving interior. The affine blow-up contributes
`ε⁻¹ (ε/π)²`, while the weighted source norm gives `ε ‖D²u‖ ≤ ‖u‖`.
This is a genuine Hessian estimate for the rescaled readout, not just a bound
on its stored source coefficient. -/
theorem costaPhysicalHoleRescaledJacobiReadout_second_fderiv_norm_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (y : ℂ)
    (hy : omega + (ε / Real.pi) • y ∈ costaPhysicalHoleInteriorLift ε) :
    ‖fderiv ℝ (fun z => fderiv ℝ
      (costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u) z) y‖ ≤
      ‖u‖ / Real.pi ^ 2 := by
  let S := costaPhysicalHoleInteriorLift ε
  let c : ℝ := ε / Real.pi
  let A : ℂ → ℂ := fun z => omega + c • z
  let L : ℂ →L[ℝ] ℂ := c • ContinuousLinearMap.id ℝ ℂ
  let x : ℂ := A y
  let qS : S := ⟨x, by
    simpa [x, A, c] using hy⟩
  let q : CostaPhysicalHoleCarrier ε := costaPhysicalHoleInteriorReading ε qS
  let w : ℝ := costaPhysicalHoleWeight hHM ε q
  let F : ℂ → ℝ := openLiftReading S (costaPhysicalHoleInteriorReading ε)
    (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
  let G : ℂ → (ℂ →L[ℝ] ℝ) := openLiftReading S (costaPhysicalHoleInteriorReading ε) u.val.2.1
  let H : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
    scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
      (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 q
  let Tlinear : (ℂ →L[ℝ] ℝ) →ₗ[ℝ] (ℂ →L[ℝ] ℝ) := {
    toFun := fun D => ε⁻¹ • (D.comp L)
    map_add' := by
      intro D E
      ext z
      simp [ContinuousLinearMap.comp_apply]
    map_smul' := by
      intro a D
      ext z
      simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_smul]
      simp only [RingHom.id_apply]
      ring }
  let C : ℝ := ε⁻¹ * c
  have hC : 0 ≤ C := by
    dsimp [C, c]
    positivity
  have hL : ‖L‖ = c := by
    dsimp [L]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε Real.pi_pos)]
    simp [c]
  have hTbound (D : ℂ →L[ℝ] ℝ) : ‖Tlinear D‖ ≤ C * ‖D‖ := by
    dsimp [Tlinear, C]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
    calc
      ε⁻¹ * ‖D.comp L‖ ≤ ε⁻¹ * (‖D‖ * ‖L‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le D L)
          (by positivity)
      _ = ε⁻¹ * (‖D‖ * c) := by rw [hL]
      _ = ε⁻¹ * c * ‖D‖ := by ring
  let T : (ℂ →L[ℝ] ℝ) →L[ℝ] (ℂ →L[ℝ] ℝ) := Tlinear.mkContinuous C hTbound
  have hTnorm : ‖T‖ ≤ C := LinearMap.mkContinuous_norm_le Tlinear hC hTbound
  have hsource := (weightedOpenC2Graph_norm_iff α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε) S (costaPhysicalHoleInteriorReading ε) u
    ‖u‖ (norm_nonneg u)).1 le_rfl
  have hwlower : ε ≤ w := by
    dsimp [w]
    exact costaPhysicalHoleWeight_lower_bound hHM ε hεscale q
  have hHweighted : ε * ‖H‖ ≤ ‖u‖ := by
    dsimp [H]
    calc
      ε * ‖scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
          (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 q‖ ≤
          w * ‖scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
            (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 q‖ :=
        mul_le_mul_of_nonneg_right hwlower
          (norm_nonneg (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
            (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 q))
      _ ≤ ‖u‖ := hsource.2.2.1 q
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
    exact (openLiftReading_mem S (costaPhysicalHoleInteriorReading ε) u.val.2.1 ⟨z, hz⟩).symm
  have hFderivFderiv : HasFDerivAt (fderiv ℝ F) H x :=
    hGderiv.congr_of_eventuallyEq heq
  have hA (z : ℂ) : HasFDerivAt A L z := by
    have hlin : HasFDerivAt (fun z : ℂ => c • z) L z := L.hasFDerivAt
    simpa [A] using hlin.const_add omega
  have hcomp := hFderivFderiv.comp y (hA y)
  have hTcomp : HasFDerivAt (fun z => T (fderiv ℝ F (A z))) (T.comp (H.comp L)) y := by
    exact T.hasFDerivAt.comp y hcomp
  have hRdef : costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u =
      fun z => ε⁻¹ * F (A z) := by
    funext z
    rfl
  have hlocal : fderiv ℝ (costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u) =ᶠ[𝓝 y]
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
    have hscaled := (hFz.comp z (hA z)).const_mul (ε⁻¹)
    have hreadout : HasFDerivAt (costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u)
        (ε⁻¹ • ((u.val.2.1 qz).comp L)) z := by
      rw [hRdef]
      exact hscaled
    rw [hreadout.fderiv, hFz.fderiv]
    rfl
  have hsecond := hTcomp.congr_of_eventuallyEq hlocal
  have hsecondEq : fderiv ℝ (fun z => fderiv ℝ
      (costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u) z) y = T.comp (H.comp L) :=
    hsecond.fderiv
  have hsecondNorm : ‖T.comp (H.comp L)‖ ≤ C * (‖H‖ * c) := by
    calc
      ‖T.comp (H.comp L)‖ ≤ ‖T‖ * ‖H.comp L‖ :=
        ContinuousLinearMap.opNorm_comp_le T (H.comp L)
      _ ≤ C * (‖H‖ * ‖L‖) :=
        mul_le_mul hTnorm (ContinuousLinearMap.opNorm_comp_le H L)
          (norm_nonneg (H.comp L)) hC
      _ = C * (‖H‖ * c) := by rw [hL]
  have hfactor : C * (‖H‖ * c) = (ε * ‖H‖) / Real.pi ^ 2 := by
    dsimp [C, c]
    field_simp [ne_of_gt hε, Real.pi_ne_zero]
  rw [hsecondEq]
  calc
    ‖T.comp (H.comp L)‖ ≤ C * (‖H‖ * c) := hsecondNorm
    _ = (ε * ‖H‖) / Real.pi ^ 2 := hfactor
    _ ≤ ‖u‖ / Real.pi ^ 2 :=
      div_le_div_of_nonneg_right hHweighted (sq_pos_of_ne_zero Real.pi_ne_zero).le

end SteklovLean.Costa
