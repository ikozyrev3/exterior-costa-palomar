module

public import SteklovLean.Costa.RescaledMovingHoleResidual
public import SteklovLean.Costa.UniformNonvanishingSelection

@[expose] public section

/-! A small physical hole seen at its vanishing Costa weight scale. -/

noncomputable section

namespace SteklovLean.Costa

set_option maxHeartbeats 3000000

open Filter Metric Set
open scoped Topology NNReal

/-- If actual physical-hole readings have article weight tending to zero, the
local inverse of the covering chart gives saddle-centered lifts. In the scale
set by the article weight itself, these lifts approach the unit circle. The
statement concerns the actual carrier readings and uses the genuine local
position germ of the Costa immersion. -/
theorem costa_actual_hole_weight_scale_has_unit_coordinates
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (q : ∀ n, CostaPhysicalHoleCarrier (ε n))
    (hinterior : ∀ᶠ n in atTop,
      (q n).val ∈ interior (costaPhysicalHoleDomain (ε n)))
    (hweight : Tendsto
      (fun n => costaPhysicalHoleWeight hHM (ε n) (q n)) atTop (𝓝 0)) :
    ∃ z : ℕ → ℂ,
      (∀ᶠ n in atTop, z n ∈ costaPhysicalHoleInteriorLift (ε n)) ∧
      (∀ᶠ n in atTop, costaTorusProjection (z n) = (q n).val) ∧
      Tendsto
        (fun n => ‖(Real.pi / costaPhysicalHoleWeight hHM (ε n) (q n)) •
          (z n - omega)‖) atTop (𝓝 1) := by
  classical
  let qval : ℕ → CostaParameterTorus := fun n => (q n).val
  let θ : ℕ → ℝ := fun n => costaPhysicalHoleWeight hHM (ε n) (q n)
  have hqval : Tendsto qval atTop (𝓝 (costaTorusProjection omega)) := by
    apply costa_torus_sequence_tendsto_saddle_of_article_weight hHM qval
    change Tendsto (fun n => costaArticleSaddleWeight hHM ((q n).val))
      atTop (𝓝 0)
    exact hweight
  let chart := isLocalHomeomorph_costaTorusProjection.localInverseAt omega
  have hchartSaddle : costaTorusProjection omega ∈ chart.source := by
    exact isLocalHomeomorph_costaTorusProjection.apply_self_mem_localInverseAt_source
  have hchartAt : chart (costaTorusProjection omega) = omega := by
    exact isLocalHomeomorph_costaTorusProjection.localInverseAt_apply_self
  have hchartContinuous : ContinuousAt chart (costaTorusProjection omega) :=
    chart.continuousOn.continuousAt (chart.open_source.mem_nhds hchartSaddle)
  have hchartLimit : Tendsto (fun n => chart (qval n)) atTop (𝓝 omega) := by
    change Tendsto (chart ∘ qval) atTop (𝓝 omega)
    simpa only [hchartAt] using hchartContinuous.tendsto.comp hqval
  have hchartSource : ∀ᶠ n in atTop, qval n ∈ chart.source :=
    hqval.eventually (chart.open_source.mem_nhds hchartSaddle)
  let z : ℕ → ℂ := fun n =>
    if hn : qval n ∈ chart.source then chart (qval n) else omega
  have hzeq : z =ᶠ[atTop] fun n => chart (qval n) := by
    filter_upwards [hchartSource] with n hn
    change (if h : qval n ∈ chart.source then chart (qval n) else omega) = _
    rw [dite_eq_left hn]
  have hzlimit : Tendsto z atTop (𝓝 omega) := hchartLimit.congr' hzeq.symm
  have hsymm : chart.symm = costaTorusProjection :=
    isLocalHomeomorph_costaTorusProjection.localInverseAt_symm omega
  have hzproject : ∀ᶠ n in atTop, costaTorusProjection (z n) = qval n := by
    filter_upwards [hchartSource] with n hnchart
    have hzn : z n = chart (qval n) := by simp [z, hnchart]
    rw [hzn, ← hsymm]
    exact chart.left_inv hnchart
  have hzinterior : ∀ᶠ n in atTop, z n ∈ costaPhysicalHoleInteriorLift (ε n) := by
    filter_upwards [hinterior, hzproject] with n hnint hnproject
    change costaTorusProjection (z n) ∈ interior (costaPhysicalHoleDomain (ε n))
    rw [hnproject]
    exact hnint
  have hregular : ∀ᶠ n in atTop, qval n ∈ costaRegularTorusDomain :=
    hqval.eventually (isOpen_costaRegularTorusDomain.mem_nhds
      ((mem_costaRegularTorusDomain omega).mpr omega_mem_costaRegularParameters))
  have hweightPosition : ∀ᶠ n in atTop,
      θ n = costaTorusPositionNorm (qval n) := by
    have hgerm := (costaArticleSaddleWeight_eq_position_germ hHM).comp_tendsto hqval
    filter_upwards [hgerm] with n hn
    simpa [θ, costaPhysicalHoleWeight] using hn
  have hcover : ∀ᶠ n in atTop, ‖costaEuclideanCover (z n)‖ = θ n := by
    filter_upwards [hzproject, hregular, hweightPosition] with n hnproject hnregular hnposition
    have hzregular : z n ∈ costaRegularParameters := by
      apply (mem_costaRegularTorusDomain (z n)).mp
      change costaTorusProjection (z n) ∈ costaRegularTorusDomain
      rw [hnproject]
      exact hnregular
    calc
      ‖costaEuclideanCover (z n)‖ = costaTorusPositionNorm (costaTorusProjection (z n)) :=
        (costaTorusPositionNorm_coe hzregular).symm
      _ = costaTorusPositionNorm (qval n) := by rw [hnproject]
      _ = θ n := hnposition.symm
  have hθpos (n : ℕ) : 0 < θ n := by
    dsimp [θ]
    exact costaPhysicalHoleWeight_pos hHM (ε n) (hε n) (q n)
  have hcoordTendsto : Tendsto
      (fun n => ‖(Real.pi / θ n) • (z n - omega)‖) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    let δ : ℝ := min (η / 4) (1 / 2)
    have hδpos : 0 < δ := by
      dsimp [δ]
      exact lt_min (by positivity) (by norm_num)
    have hδhalf : δ ≤ 1 / 2 := (min_le_right _ _)
    have hδη : δ ≤ η / 4 := (min_le_left _ _)
    have hδlt : δ < 1 := by linarith
    have hrelative : ∀ᶠ n in atTop,
        (1 - δ) * Real.pi * ‖z n - omega‖ ≤ ‖costaEuclideanCover (z n)‖ ∧
          ‖costaEuclideanCover (z n)‖ ≤
            (1 + δ) * Real.pi * ‖z n - omega‖ :=
      hzlimit.eventually (costaEuclideanPositionScale_eventually_relative δ hδpos)
    have hlocal : ∀ᶠ n in atTop,
        (1 - δ) * Real.pi * ‖z n - omega‖ ≤ θ n ∧
          θ n ≤ (1 + δ) * Real.pi * ‖z n - omega‖ := by
      filter_upwards [hrelative, hcover] with n hnrelative hncover
      simpa [hncover] using hnrelative
    have hcoordEq (n : ℕ) :
        ‖(Real.pi / θ n) • (z n - omega)‖ =
          (Real.pi / θ n) * ‖z n - omega‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos Real.pi_pos (hθpos n))]
    have hcoordFactor (n : ℕ) :
        (Real.pi / θ n) * ‖z n - omega‖ =
          (Real.pi * ‖z n - omega‖) / θ n := by ring
    have hnear : ∀ᶠ n in atTop,
        dist (‖(Real.pi / θ n) • (z n - omega)‖) 1 < η := by
      filter_upwards [hlocal] with n hn
      rw [Real.dist_eq, hcoordEq n, hcoordFactor n]
      have hlo : 1 / (1 + δ) ≤ (Real.pi / θ n) * ‖z n - omega‖ := by
        rw [hcoordFactor n]
        apply (le_div_iff₀ (hθpos n)).2
        have hdiv : θ n / (1 + δ) ≤ Real.pi * ‖z n - omega‖ :=
          (div_le_iff₀ (by linarith : 0 < 1 + δ)).2 (by nlinarith [hn.2])
        calc
          (1 / (1 + δ)) * θ n = θ n / (1 + δ) := by ring
          _ ≤ Real.pi * ‖z n - omega‖ := hdiv
      have hhi : (Real.pi / θ n) * ‖z n - omega‖ ≤ 1 / (1 - δ) := by
        rw [hcoordFactor n]
        apply (div_le_iff₀ (hθpos n)).2
        have hdiv : Real.pi * ‖z n - omega‖ ≤ θ n / (1 - δ) :=
          (le_div_iff₀ (by linarith : 0 < 1 - δ)).2
            (by nlinarith [hn.1])
        calc
          Real.pi * ‖z n - omega‖ ≤ θ n / (1 - δ) := hdiv
          _ = (1 / (1 - δ)) * θ n := by ring
      have hlowSimple : 1 - δ ≤ 1 / (1 + δ) := by
        rw [le_div_iff₀ (by linarith : 0 < 1 + δ)]
        nlinarith [sq_nonneg δ]
      have hhiSimple : 1 / (1 - δ) ≤ 1 + 2 * δ := by
        rw [div_le_iff₀ (by linarith : 0 < 1 - δ)]
        nlinarith [sq_nonneg δ, hδhalf]
      have hlowCoord : 1 - δ ≤ (Real.pi / θ n) * ‖z n - omega‖ :=
        hlowSimple.trans hlo
      have hhiCoord : (Real.pi / θ n) * ‖z n - omega‖ ≤ 1 + 2 * δ :=
        hhi.trans hhiSimple
      rw [hcoordFactor n] at hlowCoord hhiCoord
      rw [abs_lt]
      constructor <;> nlinarith [hδη, hη]
    exact hnear
  exact ⟨z, hzinterior, hzproject, by simpa [θ] using hcoordTendsto⟩

/-- At the scale equal to the actual article weight of an interior reading,
the rescaled weighted field is exactly the stored unweighted source value. -/
lemma costaPhysicalHoleWeightScaleJacobiReadout_at_interior_lift
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (z : costaPhysicalHoleInteriorLift ε) :
    costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u
      (costaPhysicalHoleWeight hHM ε (costaPhysicalHoleInteriorReading ε z))
      ((Real.pi / costaPhysicalHoleWeight hHM ε
        (costaPhysicalHoleInteriorReading ε z)) • (z.val - omega)) =
      u.val.1 (costaPhysicalHoleInteriorReading ε z) := by
  let q := costaPhysicalHoleInteriorReading ε z
  let w := costaPhysicalHoleWeight hHM ε q
  have hw : 0 < w := costaPhysicalHoleWeight_pos hHM ε hε q
  have hscalar : (w / Real.pi) * (Real.pi / w) = 1 := by
    field_simp [ne_of_gt hw, Real.pi_ne_zero]
  have hcoord : omega + (w / Real.pi) • ((Real.pi / w) • (z.val - omega)) = z.val := by
    calc
      omega + (w / Real.pi) • ((Real.pi / w) • (z.val - omega)) =
          omega + ((w / Real.pi) * (Real.pi / w)) • (z.val - omega) := by
            rw [smul_smul]
      _ = z.val := by simp [hscalar]
  have hread : openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
      z.val = w * u.val.1 q := by
    rw [openLiftReading_mem _ _ _ z, localWeightedHolderScalarMultiplier_apply]
    rfl
  change w⁻¹ * openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
      (omega + (w / Real.pi) • ((Real.pi / w) • (z.val - omega))) = _
  rw [hcoord, hread]
  dsimp [w, q]
  calc
    _ = (w⁻¹ * w) * u.val.1 (costaPhysicalHoleInteriorReading ε z) := by ring
    _ = u.val.1 (costaPhysicalHoleInteriorReading ε z) := by
      rw [inv_mul_cancel₀ (ne_of_gt hw)]
      ring

/-- The actual interior chart lift preserves the nonvanishing source value
when the same point is read at its article-weight scale. Combined with the
preceding coordinate theorem, this is the precise nonzero point on the unit
circle required in the intermediate regime of `prop:uniform`. -/
theorem costa_actual_hole_weight_scale_nonvanishing_source_readings
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (q : ∀ n, CostaPhysicalHoleCarrier (ε n))
    (α : ℝ≥0)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hinterior : ∀ᶠ n in atTop,
      (q n).val ∈ interior (costaPhysicalHoleDomain (ε n)))
    (hweight : Tendsto
      (fun n => costaPhysicalHoleWeight hHM (ε n) (q n)) atTop (𝓝 0))
    (c : ℝ) (hc : 0 < c)
    (hsource : ∀ᶠ n in atTop, c ≤ ‖(u n).val.1 (q n)‖) :
    ∃ z : ℕ → ℂ,
      (∀ᶠ n in atTop, z n ∈ costaPhysicalHoleInteriorLift (ε n)) ∧
      (∀ᶠ n in atTop, costaTorusProjection (z n) = (q n).val) ∧
      Tendsto (fun n =>
        ‖(Real.pi / costaPhysicalHoleWeight hHM (ε n) (q n)) •
          (z n - omega)‖) atTop (𝓝 1) ∧
      (∀ᶠ n in atTop, c ≤
        ‖costaPhysicalHoleWeightScaleJacobiReadout hHM (ε n) (hε n) α (u n)
          (costaPhysicalHoleWeight hHM (ε n) (q n))
          ((Real.pi / costaPhysicalHoleWeight hHM (ε n) (q n)) •
            (z n - omega))‖) := by
  obtain ⟨z, hinteriorZ, hproject, hcoordinate⟩ :=
    costa_actual_hole_weight_scale_has_unit_coordinates hHM ε hε q hinterior hweight
  have hnonvanishing : ∀ᶠ n in atTop,
      c ≤ ‖costaPhysicalHoleWeightScaleJacobiReadout hHM (ε n) (hε n) α (u n)
        (costaPhysicalHoleWeight hHM (ε n) (q n))
        ((Real.pi / costaPhysicalHoleWeight hHM (ε n) (q n)) •
          (z n - omega))‖ := by
    filter_upwards [hinteriorZ, hproject, hsource] with n hninterior hnproject hsrc
    let z' : costaPhysicalHoleInteriorLift (ε n) := ⟨z n, hninterior⟩
    have hq : q n = costaPhysicalHoleInteriorReading (ε n) z' := by
      apply Subtype.ext
      exact hnproject.symm
    have hvalue := costaPhysicalHoleWeightScaleJacobiReadout_at_interior_lift
      hHM (ε n) (hε n) α (u n) z'
    rw [← hq] at hvalue
    calc
      c ≤ ‖(u n).val.1 (q n)‖ := hsrc
      _ = ‖costaPhysicalHoleWeightScaleJacobiReadout hHM (ε n) (hε n) α (u n)
          (costaPhysicalHoleWeight hHM (ε n) (q n))
          ((Real.pi / costaPhysicalHoleWeight hHM (ε n) (q n)) •
            (z n - omega))‖ := by rw [← hvalue]
  exact ⟨z, hinteriorZ, hproject, hcoordinate, hnonvanishing⟩

/-- The intermediate regime packages the selected nonzero point on the
weight-scale unit circle together with the vanishing actual weighted Jacobi
residual at that same carrier sequence. This is still pointwise data; it does
not assert compactness or a limiting solution. -/
theorem costa_actual_hole_intermediate_regime_has_nonvanishing_unit_scale_data
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (q : ∀ n, CostaPhysicalHoleCarrier (ε n))
    (α : ℝ≥0)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hinterior : ∀ᶠ n in atTop,
      (q n).val ∈ interior (costaPhysicalHoleDomain (ε n)))
    (hweight : Tendsto
      (fun n => costaPhysicalHoleWeight hHM (ε n) (q n)) atTop (𝓝 0))
    (hratio : Tendsto (fun n => ε n /
      costaPhysicalHoleWeight hHM (ε n) (q n)) atTop (𝓝 0))
    (c : ℝ) (hc : 0 < c)
    (hsource : ∀ᶠ n in atTop, c ≤ ‖(u n).val.1 (q n)‖)
    (hερ : ∀ n, ε n < costaWeightedSourceValueHolderRadius hHM)
    (hα : α ≤ 1)
    (hY : Tendsto (fun n =>
      ‖costaWeightedHoleJacobi hHM (ε n) (hε n) (hερ n) α hα (u n)‖)
      atTop (𝓝 0)) :
    ∃ z : ℕ → ℂ,
      (∀ᶠ n in atTop, z n ∈ costaPhysicalHoleInteriorLift (ε n)) ∧
      (∀ᶠ n in atTop, costaTorusProjection (z n) = (q n).val) ∧
      Tendsto (fun n =>
        ‖(Real.pi / costaPhysicalHoleWeight hHM (ε n) (q n)) •
          (z n - omega)‖) atTop (𝓝 1) ∧
      Tendsto (fun n => ε n /
        costaPhysicalHoleWeight hHM (ε n) (q n)) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, c ≤
        ‖costaPhysicalHoleWeightScaleJacobiReadout hHM (ε n) (hε n) α (u n)
          (costaPhysicalHoleWeight hHM (ε n) (q n))
          ((Real.pi / costaPhysicalHoleWeight hHM (ε n) (q n)) •
            (z n - omega))‖) ∧
      Tendsto (fun n => costaPhysicalHoleWeightScaleJacobiResidual hHM
        (ε n) (hε n) α (u n) (costaPhysicalHoleWeight hHM (ε n) (q n))
        (q n)) atTop (𝓝 0) := by
  let θ : ℕ → ℝ := fun n => costaPhysicalHoleWeight hHM (ε n) (q n)
  have hθ : ∀ n, 0 < θ n := fun n =>
    costaPhysicalHoleWeight_pos hHM (ε n) (hε n) (q n)
  have hweightNonvanishing := costa_actual_hole_weight_scale_nonvanishing_source_readings
    hHM ε hε q α u hinterior hweight c hc hsource
  obtain ⟨z, hz, hproject, hcoordinate, hnonvanishing⟩ := hweightNonvanishing
  have hscaledResidual := costaPhysicalHoleWeightScaleJacobiResidual_tendsto_zero
    hHM ε θ hε hθ hερ α hα u q (fun n => le_rfl) hY
  exact ⟨z, hz, hproject, hcoordinate, hratio, hnonvanishing,
    by simpa [θ] using hscaledResidual⟩

end SteklovLean.Costa
