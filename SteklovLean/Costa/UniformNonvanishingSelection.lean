module

public import SteklovLean.Costa.ArticleUniformSequenceExtraction
public import SteklovLean.Costa.PhysicalHoleInteriorDensity
public import SteklovLean.Costa.RescaledMovingHoleBounds

@[expose] public section

/-! A conditional bridge from the Step 1 Schauder reduction in the article
to a nonvanishing value at an actual point of the moving physical hole.
The uniform Schauder estimate itself is a premise here. -/

noncomputable section

namespace SteklovLean.Costa

open Filter Topology
open scoped NNReal
set_option maxHeartbeats 10000000

attribute [local instance] weightedRobinSourceNormedAddCommGroup
  weightedRobinSourceNormedSpace weightedHoleTargetNormedAddCommGroup
  weightedHoleTargetNormedSpace

/-- A continuous scalar field on a compact space attains at least any positive
lower bound for its supremum norm. -/
lemma costa_exists_point_norm_ge_of_continuousMap_norm_ge
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : C(X, ℝ)) {c : ℝ} (hc : 0 < c) (hcf : c ≤ ‖f‖) :
    ∃ x : X, c ≤ ‖f x‖ := by
  have hX : Nonempty X := by
    by_contra hX
    have hf : f = 0 := by
      ext x
      exact (hX ⟨x⟩).elim
    have hle : c ≤ 0 := by simpa [hf] using hcf
    exact (not_le_of_gt hc) hle
  have hne : (Set.univ : Set X).Nonempty :=
    ⟨Classical.choice hX, Set.mem_univ _⟩
  obtain ⟨x, -, hxmax⟩ := isCompact_univ.exists_isMaxOn
    hne f.continuous.norm.continuousOn
  have hmax (y : X) : ‖f y‖ ≤ ‖f x‖ :=
    isMaxOn_iff.mp hxmax y (Set.mem_univ y)
  have hnorm : ‖f‖ ≤ ‖f x‖ :=
    (ContinuousMap.norm_le f (norm_nonneg _)).2 hmax
  exact ⟨x, hcf.trans hnorm⟩

/-- The Step 1 estimate in the proof of `prop:uniform`, if supplied with an explicit
constant, forces a uniform positive lower bound on the normalized source
value. Compactness then realizes that bound at a point of the actual physical
hole carrier for every sufficiently large index.

This is a conditional reduction: the estimate `hStep1` is the uniform
Schauder estimate of the article and is a premise of this lemma. -/
theorem costa_actual_contradiction_sequence_weighted_value_nonvanishing
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : α ≤ 1)
    (R : ∀ e : CostaSmallParameter (costaUniformSequenceCutoff hHM),
      CostaUniformSequenceSource hHM α e → ℝ)
    (e : ℕ → CostaSmallParameter (costaUniformSequenceCutoff hHM))
    (u : ∀ n, CostaUniformSequenceSource hHM α (e n))
    (hunit : ∀ n, ‖u n‖ = 1)
    (hres : Tendsto
      (fun n => R (e n) (u n))
      atTop (𝓝 0))
    (C₀ : ℝ) (hC₀ : 0 < C₀)
    (hStep1 : ∀ n, ‖u n‖ ≤ C₀ *
      (‖(u n).val.val.1‖ +
        R (e n) (u n))) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∃ q : CostaPhysicalHoleCarrier (e n : ℝ),
        c ≤ ‖(u n).val.val.1 q‖ := by
  let c : ℝ := (1 / C₀) / 2
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hresSmall : ∀ᶠ n in atTop,
      R (e n) (u n) < c :=
    hres.eventually (Iio_mem_nhds hc)
  have hvalue : ∀ᶠ n in atTop, c ≤ ‖(u n).val.val.1‖ :=
    hresSmall.mono fun n hn => by
      have hstep : 1 ≤ C₀ *
          (‖(u n).val.val.1‖ +
            R (e n) (u n)) := by
        simpa [hunit n] using hStep1 n
      have hdiv : 1 / C₀ ≤
          ‖(u n).val.val.1‖ +
            R (e n) (u n) := by
        apply (div_le_iff₀ hC₀).2
        simpa [mul_comm] using hstep
      have htwo : 1 / C₀ = c + c := by
        dsimp [c]
        ring
      linarith
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 hvalue
  refine ⟨c, hc, n₀, ?_⟩
  intro n hn
  exact costa_exists_point_norm_ge_of_continuousMap_norm_ge
    ((u n).val.val.1) hc (hn₀ n hn)

/-- Density of the open physical-hole lift moves a nonvanishing normalized
source value off the closed boundary while losing at most a factor two. -/
lemma costa_actual_source_nonvanishing_has_interior_reading
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (c : ℝ) (hc : 0 < c) (q : CostaPhysicalHoleCarrier ε)
    (hq : c ≤ ‖u.val.1 q‖) :
    ∃ z : costaPhysicalHoleInteriorLift ε,
      c / 2 ≤ ‖u.val.1 (costaPhysicalHoleInteriorReading ε z)‖ := by
  let U : Set (CostaPhysicalHoleCarrier ε) :=
    {p | c / 2 < ‖u.val.1 p‖}
  have hU : IsOpen U := isOpen_lt continuous_const u.val.1.continuous.norm
  have hqU : q ∈ U := by
    change c / 2 < ‖u.val.1 q‖
    linarith
  have hDense := costaPhysicalHoleInteriorReading_denseRange hHM ε hε hεnormal
  obtain ⟨z, hzU⟩ := DenseRange.exists_mem_open hDense hU ⟨q, hqU⟩
  refine ⟨z, ?_⟩
  exact le_of_lt (by simpa [U] using hzU)


lemma costa_real_norm_inv_mul_mul (ε w v : ℝ) (hε : 0 < ε) (hw : 0 < w) :
    ‖ε⁻¹ * (w * v)‖ = (w / ε) * ‖v‖ := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hε), abs_mul,
    abs_of_pos hw, Real.norm_eq_abs]
  field_simp [ne_of_gt hε]

/-- Exact value of the actual rescaled source at the article coordinate of
an interior lift point. The factor is the true Costa weight divided by ε. -/
lemma costaPhysicalHoleRescaledJacobiReadout_norm_at_interior_lift
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (z : costaPhysicalHoleInteriorLift ε) :
    ‖costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u
        ((Real.pi / ε) • (z.val - omega))‖ =
      (costaPhysicalHoleWeight hHM ε
        (costaPhysicalHoleInteriorReading ε z) / ε) *
        ‖u.val.1 (costaPhysicalHoleInteriorReading ε z)‖ := by
  let q := costaPhysicalHoleInteriorReading ε z
  let w := costaPhysicalHoleWeight hHM ε q
  have hcoord : omega + (ε / Real.pi) • ((Real.pi / ε) • (z.val - omega)) = z.val := by
    have hscalar : (ε / Real.pi) * (Real.pi / ε) = 1 := by
      field_simp [ne_of_gt hε, Real.pi_ne_zero]
    calc
      omega + (ε / Real.pi) • ((Real.pi / ε) • (z.val - omega)) =
          omega + ((ε / Real.pi) * (Real.pi / ε)) • (z.val - omega) := by
            rw [smul_smul]
      _ = z.val := by simp [hscalar]
  have hread : openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
      z.val = w * u.val.1 q := by
    rw [openLiftReading_mem _ _ _ z]
    rw [localWeightedHolderScalarMultiplier_apply]
    rfl
  change ‖costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u
      ((Real.pi / ε) • (z.val - omega))‖ = (w / ε) * ‖u.val.1 q‖
  rw [costaPhysicalHoleRescaledJacobiReadout, hcoord, hread]
  exact costa_real_norm_inv_mul_mul ε w (u.val.1 q) hε
    (costaPhysicalHoleWeight_pos hHM ε hε q)


/-! The point selector and the actual point-scale trichotomy are now composed
without replacing either carrier by an abstract model. -/


/-! The positive-ratio bounded-hole branch needs coordinates centered at the
actual saddle. A chosen representative of a quotient point need not lie near
`omega`, so compactness and the unique zero of the article weight are used
before taking the local inverse of the covering map at `omega`. -/

/-- On the compact parameter torus, convergence of the actual article weight
to zero forces the points themselves to converge to the saddle. -/
lemma costa_torus_sequence_tendsto_saddle_of_article_weight
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (q : ℕ → CostaParameterTorus)
    (hweight : Tendsto (fun n => costaArticleSaddleWeight hHM (q n))
      atTop (𝓝 0)) :
    Tendsto q atTop (𝓝 (costaTorusProjection omega)) := by
  apply tendsto_iff_forall_eventually_mem.mpr
  intro U hU
  obtain ⟨V, hVU, hVopen, hsaddleV⟩ := _root_.mem_nhds_iff.mp hU
  by_contra hnot
  have hnotV : ¬∀ᶠ n in atTop, q n ∈ V := by
    intro hevent
    exact hnot (hevent.mono fun n hn => hVU hn)
  have hfreq : ∃ᶠ n in atTop, q n ∈ Vᶜ := (Filter.not_eventually).mp hnotV
  have hcompact : IsCompact Vᶜ := hVopen.isClosed_compl.isCompact
  obtain ⟨qLimit, hqLimit, ψ, hψ, hqψ⟩ := hcompact.tendsto_subseq' hfreq
  have hweightZero : Tendsto (fun n => costaArticleSaddleWeight hHM (q (ψ n)))
      atTop (𝓝 0) := hweight.comp hψ.tendsto_atTop
  have hweightAtLimit : Tendsto (fun n => costaArticleSaddleWeight hHM (q (ψ n)))
      atTop (𝓝 (costaArticleSaddleWeight hHM qLimit)) := by
    exact (costaArticleSaddleWeight_continuous hHM).continuousAt.tendsto.comp hqψ
  have hzero : costaArticleSaddleWeight hHM qLimit = 0 :=
    (tendsto_nhds_unique hweightZero hweightAtLimit).symm
  have hqeq : qLimit = costaTorusProjection omega :=
    (costaArticleSaddleWeight_zero_iff hHM qLimit).mp hzero
  exact hqLimit (hqeq ▸ hsaddleV)

/-- If actual hole readings have article weight tending to zero and
`epsilon / weight` tends to a positive finite number, one can choose genuine
interior lifts near `omega` whose article-rescaled coordinates remain bounded.
The local lift is constructed from the quotient covering chart, not from an
arbitrary representative of the torus point. -/
theorem costa_actual_hole_positive_ratio_has_bounded_local_coordinates
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (q : ∀ n, CostaPhysicalHoleCarrier (ε n))
    (hinterior : ∀ᶠ n in atTop,
      (q n).val ∈ interior (costaPhysicalHoleDomain (ε n)))
    (hweight : Tendsto
      (fun n => costaPhysicalHoleWeight hHM (ε n) (q n)) atTop (𝓝 0))
    (r : ℝ) (hr : 0 < r)
    (hratio : Tendsto
      (fun n => ε n / costaPhysicalHoleWeight hHM (ε n) (q n))
      atTop (𝓝 r)) :
    ∃ z : ℕ → ℂ, ∃ B : ℝ, 0 < B ∧
      (∀ᶠ n in atTop, z n ∈ costaPhysicalHoleInteriorLift (ε n)) ∧
      (∀ᶠ n in atTop, costaTorusProjection (z n) = (q n).val) ∧
      (∀ᶠ n in atTop,
        ‖(Real.pi / ε n) • (z n - omega)‖ ≤ B) := by
  classical
  let qval : ℕ → CostaParameterTorus := fun n => (q n).val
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
  let z : ℕ → ℂ := fun n => if hn : qval n ∈ chart.source then chart (qval n) else omega
  have hzeq : z =ᶠ[atTop] fun n => chart (qval n) := by
    filter_upwards [hchartSource] with n hn
    change (if h : qval n ∈ chart.source then chart (qval n) else omega) = _
    rw [dif_pos hn]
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
  have hrelative : ∀ᶠ n in atTop,
      (1 / 2 : ℝ) * Real.pi * ‖z n - omega‖ ≤ ‖costaEuclideanCover (z n)‖ := by
    have hlocal := costaEuclideanPositionScale_eventually_relative
      (1 / 2 : ℝ) (by norm_num)
    filter_upwards [hzlimit.eventually hlocal] with n hn
    convert hn.1 using 1 <;> norm_num
  have hsmall : ∀ᶠ n in atTop,
      costaPhysicalHoleWeight hHM (ε n) (q n) <
        2 * costaArticleScaleRadius hHM :=
    hweight.eventually (Iio_mem_nhds (by positivity [costaArticleScaleRadius_pos hHM]))
  have hratioLower : ∀ᶠ n in atTop,
      r / 2 < ε n / costaPhysicalHoleWeight hHM (ε n) (q n) :=
    hratio.eventually (Ioi_mem_nhds (by linarith))
  let B : ℝ := 4 / r + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hbound : ∀ᶠ n in atTop,
      ‖(Real.pi / ε n) • (z n - omega)‖ ≤ B := by
    filter_upwards [hchartSource, hzproject, hrelative, hsmall, hratioLower]
      with n hnchart hnproject hrel hθsmall hratioN
    let θ : ℝ := costaPhysicalHoleWeight hHM (ε n) (q n)
    let t : ℝ := costaInvariantTorusSaddleScale (qval n)
    have hθpos : 0 < θ := costaPhysicalHoleWeight_pos hHM (ε n) (hε n) (q n)
    have ht0 : 0 ≤ t := (costaInvariantTorusSaddleScale_bounds (qval n)).1
    have hθprofile : θ = costaScaleProfile (costaArticleScaleRadius hHM)
        (costaArticleScaleRadius_pos hHM) t := by
      rfl
    have hprofBounds := costaScaleProfile_bounds (costaArticleScaleRadius hHM)
      (costaArticleScaleRadius_pos hHM) t ht0
    have htlt : t < 3 * costaArticleScaleRadius hHM := by
      by_contra ht
      have ht' : 3 * costaArticleScaleRadius hHM ≤ t := le_of_not_gt ht
      have hconst := costaScaleProfile_eq_const (costaArticleScaleRadius hHM)
        (costaArticleScaleRadius_pos hHM) t ht'
      change θ < 2 * costaArticleScaleRadius hHM at hθsmall
      rw [hθprofile, hconst] at hθsmall
      linarith [costaArticleScaleRadius_pos hHM]
    have htθ : t ≤ θ := by
      have hmin := hprofBounds.1
      have hmin' : t ≤ costaScaleProfile (costaArticleScaleRadius hHM)
          (costaArticleScaleRadius_pos hHM) t := by
        simpa [min_eq_left htlt.le] using hmin
      rw [hθprofile]
      exact hmin'
    have htle2 : t ≤ 2 * costaArticleScaleRadius hHM :=
      htθ.trans hθsmall.le
    have hscale := costaArticleScaleRadius_weight hHM (qval n) (by
      nlinarith [htle2, costaArticleScaleRadius_pos hHM])
    have hθt : θ = t := by
      rw [hθprofile]
      exact costaScaleProfile_eq_self (costaArticleScaleRadius hHM)
        (costaArticleScaleRadius_pos hHM) t ht0 htle2
    have hU2 : qval n ∈ costaArticlePhysicalU2 hHM := by
      change qval n ∈ costaRegularTorusDomain ∧
        costaTorusPositionNorm (qval n) < 2 * costaArticleScaleRadius hHM
      refine ⟨hscale.2.1, ?_⟩
      rw [← hscale.2.2]
      exact lt_of_le_of_lt htθ (by simpa [θ] using hθsmall)
    have hθposition : θ = costaTorusPositionNorm (qval n) := by
      dsimp [θ]
      exact costaArticleSaddleWeight_eq_position_on_U2 hHM (qval n) hU2
    have hregular : z n ∈ costaRegularParameters := by
      have hregularProj : costaTorusProjection (z n) ∈ costaRegularTorusDomain := by
        rw [hnproject]
        exact hscale.2.1
      exact (mem_costaRegularTorusDomain (z n)).mp hregularProj
    have hcover : ‖costaEuclideanCover (z n)‖ = θ := by
      calc
        ‖costaEuclideanCover (z n)‖ = costaTorusPositionNorm (qval n) :=
          (costaTorusPositionNorm_coe hregular).symm.trans
            (congrArg costaTorusPositionNorm hnproject)
        _ = θ := hθposition.symm
    have hdisp : ‖z n - omega‖ ≤ (2 / Real.pi) * θ := by
      rw [hcover] at hrel
      have hdisp' : ‖z n - omega‖ ≤ θ / ((1 / 2 : ℝ) * Real.pi) :=
        (le_div_iff₀ (by positivity : 0 < (1 / 2 : ℝ) * Real.pi)).2 (by
          simpa [mul_assoc, mul_left_comm, mul_comm] using hrel)
      have heq : θ / ((1 / 2 : ℝ) * Real.pi) = (2 / Real.pi) * θ := by
        field_simp [Real.pi_ne_zero]
      rw [heq] at hdisp'
      exact hdisp'
    have hrescaledNorm :
        ‖(Real.pi / ε n) • (z n - omega)‖ =
          (Real.pi / ε n) * ‖z n - omega‖ := by
      calc
        ‖(Real.pi / ε n) • (z n - omega)‖ =
            ‖Real.pi / ε n‖ * ‖z n - omega‖ := norm_smul _ _
        _ = (Real.pi / ε n) * ‖z n - omega‖ := by
          rw [Real.norm_eq_abs, abs_of_pos (div_pos Real.pi_pos (hε n))]
    have hratioN' : r / 2 < ε n / θ := by simpa [θ] using hratioN
    have hcross : (r / 2) * θ < ε n := (lt_div_iff₀ hθpos).mp hratioN'
    have hratioInv : θ / ε n < 2 / r := by
      apply (div_lt_div_iff₀ (hε n) hr).2
      nlinarith
    have hcoord :
        ‖(Real.pi / ε n) • (z n - omega)‖ ≤ 2 * (θ / ε n) := by
      rw [hrescaledNorm]
      have hmul := mul_le_mul_of_nonneg_left hdisp
        (div_nonneg Real.pi_pos.le (hε n).le)
      calc
        (Real.pi / ε n) * ‖z n - omega‖ ≤
            (Real.pi / ε n) * ((2 / Real.pi) * θ) := hmul
        _ = 2 * (θ / ε n) := by field_simp [ne_of_gt (hε n), Real.pi_ne_zero]
    have hfinal : ‖(Real.pi / ε n) • (z n - omega)‖ ≤ 4 / r := by
      calc
        _ ≤ 2 * (θ / ε n) := hcoord
        _ ≤ 2 * (2 / r) := mul_le_mul_of_nonneg_left hratioInv.le (by norm_num)
        _ = 4 / r := by ring
    exact hfinal.trans (by dsimp [B]; linarith)
  exact ⟨z, B, hB, hzinterior, hzproject, hbound⟩

end SteklovLean.Costa
