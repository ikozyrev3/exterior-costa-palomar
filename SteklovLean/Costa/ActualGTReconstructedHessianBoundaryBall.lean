module

public import SteklovLean.Costa.ActualGTInnerBoundaryBall
public import SteklovLean.Costa.ActualGTUniformReconstructedHessian

@[expose] public section

/-! Transfer the actual operator-valued physical-Hessian Holder estimate
through the inverse of a genuine Costa GT boundary chart. -/

noncomputable section
set_option maxHeartbeats 2000000
namespace SteklovLean.Costa

open Set Metric
open scoped NNReal Topology ContDiff

/-- The actual weighted-source Hessian field read directly on the compact
physical-hole carrier. This gives local chart estimates a chart-independent
target. -/
def costaActualGTPhysicalHessianCarrierField
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    CostaPhysicalHoleCarrier ε → ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  fun q => scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 q

/-- Explicit Holder modulus for the actual carrier Hessian on a physical
boundary ball. It combines the article-data bound for the GT problem with the
scale factor of the genuine inverse boundary chart. -/
noncomputable def costaActualGTReconstructedPhysicalHessianBoundaryBallConstant
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (K : CostaGTFlatObliqueControls) (C : ℝ≥0)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly hHM ε hε α u t₀ K) : ℝ≥0 :=
  costaActualGTReconstructedPhysicalHessianHolderConstantWithDataSize
    hHM ε hε K C α u t₀ W
    (costaActualGTReconstructedPhysicalHessianArticleDataSize
      hHM ε hε K α u t₀ W) *
    (Real.toNNReal (4 * Real.pi / (ε * W.rho))) ^ (α : ℝ)

/-- The pointwise article-data bound with the physical source exponent kept
explicit, so chart witnesses can retain their original source type across the
equality `W.alpha_eq : K.alpha = α`. -/
noncomputable def costaActualGTReconstructedPhysicalHessianPointwiseArticleDataBoundOfSource
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (K : CostaGTFlatObliqueControls) (C : ℝ≥0)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (t₀ : ℝ) (W : CostaActualGTChartAssembly hHM ε hε α u t₀ K) : ℝ := by
  let D : ℝ :=
    ((1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM) : ℝ) *
        (3 / (32 * Real.pi))) * ‖u.val.1‖) +
      (1 / (4 * Real.pi ^ 2)) *
        ‖costaWeightedHoleJacobi hHM ε hε W.epsilon_target α
          (W.alpha_eq ▸ K.alpha_lt_one).le u‖ +
      22 * (W.problem.boundarySup : ℝ)
  let M_B : ℝ := 4 * Real.pi / (ε * W.rho)
  let M_Q : ℝ := (128 / Real.pi) * ε * W.rho ^ 2
  exact ‖ε‖ * ((C : ℝ) * D * M_B ^ 2 +
    (C : ℝ) * D * M_B * M_Q * M_B ^ 2)

/-- On the physical boundary ball, the actual carrier Hessian has both a
Holder estimate and a pointwise bound by the chart's article data. Both are
transferred through the inverse GT chart and the exact lifted-reading
identity, so independently chosen charts agree on overlaps. -/
theorem costaActualGTFlatObliqueProblem_reconstructed_physical_hessian_holder_boundary_ball_and_pointwise_article_data_bound
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (K : CostaGTFlatObliqueControls) (C : ℝ≥0)
    (hα : K.alpha ≤ 1)
    (α : ℝ≥0) (hKα : K.alpha = α)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly hHM ε hε α u t₀ K)
    (hConclusion : costaGTFlatObliqueConclusion K W.problem C) :
    let carrier := costaGTPhysicalArticleCarrierMap ε W.rho W.delta
      W.rho_pos W.delta_pos W.rho_eq W.delta_small
      W.gamma t₀ W.chart W.level_closed
    HolderOnWith
      (costaActualGTReconstructedPhysicalHessianHolderConstant
        hHM ε hε K C α u t₀ W *
        (Real.toNNReal (4 * Real.pi / (ε * W.rho))) ^ (α : ℝ))
      α
      (costaActualGTPhysicalHessianCarrierField hHM ε hε α u)
      (ball (carrier 0) (ε * W.rho / (512 * Real.pi))) ∧
    ∀ q ∈ ball (carrier 0) (ε * W.rho / (512 * Real.pi)),
      ‖costaActualGTPhysicalHessianCarrierField hHM ε hε α u q‖ ≤
        costaActualGTReconstructedPhysicalHessianPointwiseArticleDataBoundOfSource
          hHM ε hε K C α u t₀ W := by
  subst α
  dsimp only
  let carrier := costaGTPhysicalArticleCarrierMap ε W.rho W.delta
    W.rho_pos W.delta_pos W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed
  let D : ℝ := 4 * Real.pi / (ε * W.rho)
  let outerSubtype := {p : CostaGTPlane // p ∈ costaGTOuterHalfSquare}
  have hzero : (0 : CostaGTPlane) ∈ costaGTOuterHalfSquare := by
    change (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) ∧
      (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) 0
    norm_num
  letI : Nonempty outerSubtype := ⟨⟨0, hzero⟩⟩
  let carrierOuter : outerSubtype → CostaPhysicalHoleCarrier ε :=
    fun p => carrier p.1
  let inverse : CostaPhysicalHoleCarrier ε → outerSubtype :=
    @Function.invFun outerSubtype (CostaPhysicalHoleCarrier ε)
      ⟨⟨0, hzero⟩⟩ carrierOuter
  let inverseVal : CostaPhysicalHoleCarrier ε → CostaGTPlane :=
    fun q => (inverse q).1
  let Hfield := costaActualGTPhysicalHessianCarrierField hHM ε hε K.alpha u
  let Krec := costaActualGTReconstructedPhysicalHessianHolderConstant
    hHM ε hε K C K.alpha u t₀ W
  obtain ⟨B, hBspec, hRecHolder, hPhysicalHolder, hPointwise⟩ :=
    costaActualGTFlatObliqueProblem_reconstructed_physical_hessian_holder
      hHM ε hε K C hα u t₀ W hConclusion
  have hscaleMul : Real.pi * costaSaddleScaleRadius ≤ 4 * (1 / 8 : ℝ) :=
    mul_le_mul Real.pi_le_four costaSaddleScaleRadius_le
      costaSaddleScaleRadius_pos.le (by norm_num)
  have hscaleRho : costaSaddleScaleRho ≤ 1 := by
    dsimp [costaSaddleScaleRho]
    nlinarith [hscaleMul]
  have hεle : ε ≤ 1 := by
    have hεsmall : ε < 1 := lt_of_lt_of_le W.scale_lt
      (le_trans (costaArticleScaleRadius_le hHM) hscaleRho)
    linarith
  have hsecond : ∀ t : ℝ, ‖deriv (deriv W.gamma) t‖ ≤ 2 := W.acceleration_bound
  have hgraphSlope : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
      ‖deriv W.chart.graphFunction x‖ ≤ 1 :=
    W.chart.graph_deriv_norm_le_one W.gamma W.gamma_smooth hsecond t₀ W.speed_lower
  have hanti (p q : CostaGTPlane)
      (hp : p ∈ costaGTOuterHalfSquare) (hq : q ∈ costaGTOuterHalfSquare) :
      dist p q ≤ D * dist (carrier p) (carrier q) := by
    simpa only [carrier, D] using
      costaGTPhysicalArticleCarrierMap_antilipschitzOn
        ε W.rho W.delta hε hεle W.rho_pos W.rho_le W.delta_pos W.rho_eq
        W.delta_small W.gamma t₀ W.chart W.speed_lower W.speed_upper
        hgraphSlope W.level_closed p hp q hq
  have hcenter : (carrier 0).val = costaTorusProjection
      (costaArticleGraphAffineMap W.gamma t₀ (ε / Real.pi) omega
        (0 : CostaGTPlane)) := by
    simp only [carrier, costaGTPhysicalArticleCarrierMap, dite_eq_left hzero]
    rw [costaGTPhysicalArticleMap]
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add]
    rw [CostaBoundaryProjectionFlatteningChart.graph_value_center W.gamma t₀ W.chart]
    rfl
  have hcarrierOuter_injective : Function.Injective carrierOuter := by
    intro p q hpq
    apply Subtype.ext
    apply dist_eq_zero.mp
    have hdist := hanti p.1 q.1 p.2 q.2
    have hphysicalZero : dist (carrierOuter p) (carrierOuter q) = 0 := by
      rw [hpq]
      exact dist_self _
    rw [hphysicalZero, mul_zero] at hdist
    exact le_antisymm hdist (dist_nonneg)
  have hballDistance (q : CostaPhysicalHoleCarrier ε)
      (hq : q ∈ ball (carrier 0) (ε * W.rho / (512 * Real.pi))) :
      dist q.val (costaTorusProjection
        (costaArticleGraphAffineMap W.gamma t₀ (ε / Real.pi) omega
          (0 : CostaGTPlane))) < ε * W.rho / (512 * Real.pi) := by
    simpa only [Metric.mem_ball, Subtype.dist_eq, hcenter] using hq
  have hballRange (q : CostaPhysicalHoleCarrier ε)
      (hq : q ∈ ball (carrier 0) (ε * W.rho / (512 * Real.pi))) :
      ∃ p : outerSubtype, carrierOuter p = q := by
    obtain ⟨p, hpInner, hmap⟩ :=
      costaGTPhysicalArticleCarrierMap_contains_inner_boundary_ball
        ε W.rho W.delta hε hεle W.rho_pos W.rho_le W.delta_pos W.rho_eq
        W.delta_small W.gamma t₀ W.chart W.speed_lower W.speed_upper
        hgraphSlope W.level_closed q (hballDistance q hq)
    have hpOuter : p ∈ costaGTOuterHalfSquare := by
      change p.1 ∈ Icc (-(1 / 64 : ℝ)) (1 / 64) ∧
        p.2 ∈ Icc (-(1 / 64 : ℝ)) 0 at hpInner
      change p.1 ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) ∧
        p.2 ∈ Icc (-(1 / 32 : ℝ)) 0
      rcases hpInner with ⟨hpX, hpY⟩
      constructor
      · constructor <;> linarith [hpX.1, hpX.2]
      · constructor <;> linarith [hpY.1, hpY.2]
    refine ⟨⟨p, hpOuter⟩, ?_⟩
    simpa only [carrierOuter, carrier] using hmap
  have hInvEq (q : CostaPhysicalHoleCarrier ε)
      (hq : q ∈ ball (carrier 0) (ε * W.rho / (512 * Real.pi))) :
      carrierOuter (inverse q) = q :=
    Function.invFun_eq (hballRange q hq)
  have hreadEq (q : CostaPhysicalHoleCarrier ε)
      (hq : q ∈ ball (carrier 0) (ε * W.rho / (512 * Real.pi))) :
      costaActualGTPhysicalHessianReading hHM ε hε K.alpha u
          (costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart (inverse q).1) =
        Hfield q := by
    have hcarrierVal := congrArg Subtype.val (hInvEq q hq)
    have htorus : costaTorusProjection
        (costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart (inverse q).1) = q.val := by
      dsimp only [carrierOuter, carrier] at hcarrierVal
      simp only [costaGTPhysicalArticleCarrierMap,
        dite_eq_left (inverse q).2] at hcarrierVal
      change costaTorusProjection
        (costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart (inverse q).1) = q.val
        at hcarrierVal
      exact hcarrierVal
    have hclosed : costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart
        (inverse q).1 ∈ costaPhysicalHoleClosedLift ε := by
      change ε ≤ costaInvariantTorusSaddleScale
        (costaTorusProjection
          (costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart (inverse q).1))
      rw [htorus]
      exact q.property
    have hclosedReading : costaPhysicalHoleClosedReading ε
        ⟨costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart (inverse q).1,
          hclosed⟩ = q := by
      apply Subtype.ext
      exact htorus
    change openLiftReading (costaPhysicalHoleClosedLift ε)
        (costaPhysicalHoleClosedReading ε)
        (scaledLocalHolderToContinuous K.alpha (costaPhysicalHoleWeight hHM ε)
          (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2)
        (costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart (inverse q).1) = _
    rw [openLiftReading_mem _ _ _
      ⟨costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart (inverse q).1, hclosed⟩,
      hclosedReading]
    rfl
  have hInvInner (q : CostaPhysicalHoleCarrier ε)
      (hq : q ∈ ball (carrier 0) (ε * W.rho / (512 * Real.pi))) :
      inverseVal q ∈ costaGTInnerHalfSquare := by
    obtain ⟨p, hpInner, hmap⟩ :=
      costaGTPhysicalArticleCarrierMap_contains_inner_boundary_ball
        ε W.rho W.delta hε hεle W.rho_pos W.rho_le W.delta_pos W.rho_eq
        W.delta_small W.gamma t₀ W.chart W.speed_lower W.speed_upper
        hgraphSlope W.level_closed q (hballDistance q hq)
    have hpOuter : p ∈ costaGTOuterHalfSquare := by
      change p.1 ∈ Icc (-(1 / 64 : ℝ)) (1 / 64) ∧
        p.2 ∈ Icc (-(1 / 64 : ℝ)) 0 at hpInner
      change p.1 ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) ∧
        p.2 ∈ Icc (-(1 / 32 : ℝ)) 0
      rcases hpInner with ⟨hpX, hpY⟩
      constructor
      · constructor <;> linarith [hpX.1, hpX.2]
      · constructor <;> linarith [hpY.1, hpY.2]
    have hmap' : carrierOuter ⟨p, hpOuter⟩ = q := by
      simpa only [carrierOuter, carrier] using hmap
    have hsame : inverse q = ⟨p, hpOuter⟩ :=
      hcarrierOuter_injective ((hInvEq q hq).trans hmap'.symm)
    simpa only [inverseVal, hsame] using hpInner
  have hD : 0 < D := by
    change 0 < 4 * Real.pi / (ε * W.rho)
    exact div_pos (by positivity) (mul_pos hε W.rho_pos)
  have hInvLipschitz : LipschitzOnWith (Real.toNNReal D) inverseVal
      (ball (carrier 0) (ε * W.rho / (512 * Real.pi))) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro q hq q' hq'
    have h := hanti (inverse q).1 (inverse q').1 (inverse q).2 (inverse q').2
    have hmap₁ : carrier ((inverse q).1) = q := hInvEq q hq
    have hmap₂ : carrier ((inverse q').1) = q' := hInvEq q' hq'
    have h' : dist (inverseVal q) (inverseVal q') ≤ D * dist q q' := by
      simpa only [inverseVal, carrierOuter, hmap₁, hmap₂] using h
    have hDcoe : (Real.toNNReal D : ℝ) = D := Real.coe_toNNReal D hD.le
    calc
      dist (inverseVal q) (inverseVal q') ≤ D * dist q q' := h'
      _ = (Real.toNNReal D : ℝ) * dist q q' := by rw [hDcoe]
  have hcomp := hPhysicalHolder.comp hInvLipschitz.holderOnWith
    (by intro q hq; exact hInvInner q hq)
  have hcomp' : HolderOnWith (Krec * (Real.toNNReal D) ^ (K.alpha : ℝ))
      K.alpha
      (fun q : CostaPhysicalHoleCarrier ε =>
        costaActualGTPhysicalHessianReading hHM ε hε K.alpha u
          (costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart (inverse q).1))
      (ball (carrier 0) (ε * W.rho / (512 * Real.pi))) := by
    simpa [Function.comp_def, inverseVal, D, one_mul] using hcomp
  have hPointwiseArticle :=
    costaActualGTFlatObliqueProblem_reconstructed_physical_hessian_pointwise_article_data_bound
      hHM ε hε K C hα u t₀ W hConclusion
  refine ⟨?_, ?_⟩
  · intro q hq q' hq'
    change edist (Hfield q) (Hfield q') ≤ _
    rw [← hreadEq q hq, ← hreadEq q' hq']
    exact hcomp'.edist_le hq hq'
  · intro q hq
    change ‖Hfield q‖ ≤ _
    rw [← hreadEq q hq]
    simpa [costaActualGTReconstructedPhysicalHessianPointwiseArticleDataBoundOfSource,
      costaActualGTReconstructedPhysicalHessianPointwiseArticleDataBound] using
      hPointwiseArticle (inverse q).1 (hInvInner q hq)

/-- The actual physical boundary-ball Holder estimate, projected from the
combined Holder and pointwise article-data estimate. -/
theorem costaActualGTFlatObliqueProblem_reconstructed_physical_hessian_holder_boundary_ball
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (K : CostaGTFlatObliqueControls) (C : ℝ≥0)
    (hα : K.alpha ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε K.alpha) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly hHM ε hε K.alpha u t₀ K)
    (hConclusion : costaGTFlatObliqueConclusion K W.problem C) :
    let carrier := costaGTPhysicalArticleCarrierMap ε W.rho W.delta
      W.rho_pos W.delta_pos W.rho_eq W.delta_small
      W.gamma t₀ W.chart W.level_closed
    HolderOnWith
      (costaActualGTReconstructedPhysicalHessianHolderConstant
        hHM ε hε K C K.alpha u t₀ W *
        (Real.toNNReal (4 * Real.pi / (ε * W.rho))) ^ (K.alpha : ℝ))
      K.alpha
      (costaActualGTPhysicalHessianCarrierField hHM ε hε K.alpha u)
      (ball (carrier 0) (ε * W.rho / (512 * Real.pi))) := by
  exact
    (costaActualGTFlatObliqueProblem_reconstructed_physical_hessian_holder_boundary_ball_and_pointwise_article_data_bound
      hHM ε hε K C hα K.alpha rfl u t₀ W hConclusion).1

/-- The same physical boundary-ball estimate with its Hölder modulus bounded
by the explicit article X/Y/Z data and the actual GT boundary-data slot. -/
theorem costaActualGTFlatObliqueProblem_reconstructed_physical_hessian_holder_boundary_ball_article_data
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (K : CostaGTFlatObliqueControls) (C : ℝ≥0)
    (hα : K.alpha ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε K.alpha) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly hHM ε hε K.alpha u t₀ K)
    (hConclusion : costaGTFlatObliqueConclusion K W.problem C) :
    let carrier := costaGTPhysicalArticleCarrierMap ε W.rho W.delta
      W.rho_pos W.delta_pos W.rho_eq W.delta_small
      W.gamma t₀ W.chart W.level_closed
    HolderOnWith
      (costaActualGTReconstructedPhysicalHessianBoundaryBallConstant
        hHM ε hε K C K.alpha u t₀ W)
      K.alpha
      (costaActualGTPhysicalHessianCarrierField hHM ε hε K.alpha u)
      (ball (carrier 0) (ε * W.rho / (512 * Real.pi))) := by
  dsimp only
  have hHolder :=
    costaActualGTFlatObliqueProblem_reconstructed_physical_hessian_holder_boundary_ball
      hHM ε hε K C hα u t₀ W hConclusion
  have hModulus :=
    costaActualGTReconstructedPhysicalHessianHolderConstant_le_article_data
      hHM ε hε K C K.alpha u t₀ W
  apply hHolder.mono_const
  unfold costaActualGTReconstructedPhysicalHessianBoundaryBallConstant
  exact mul_le_mul_of_nonneg_right hModulus (by positivity)

end SteklovLean.Costa
