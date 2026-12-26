module

public import SteklovLean.Costa.ActualGTArticlePairGluing
public import SteklovLean.Costa.ActualGTInnerBoundaryBall

@[expose] public section

/-! Recover the actual physical source gradient from the first-derivative
bound in a genuine boundary GT chart. -/

noncomputable section
set_option maxHeartbeats 4000000
namespace SteklovLean.Costa

open Set Metric
open scoped NNReal Topology ContDiff

/-- On the physical ball covered by one actual GT boundary chart, the
weighted-source gradient is bounded by the article value, Jacobi-target, and
Robin data. The factor `epsilon` from differentiating the normalized chart
solution cancels the inverse-chart loss `1 / epsilon`. -/
theorem costaActualGTFlatObliqueProblem_physical_gradient_bound_by_article_XYZ_data
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (K : CostaGTFlatObliqueControls) (C : ℝ≥0)
    (α : ℝ≥0) (hαEq : K.alpha = α)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly hHM ε hε α u t₀ K)
    (hConclusion : costaGTFlatObliqueConclusion K W.problem C) :
    let carrier := costaGTPhysicalArticleCarrierMap ε W.rho W.delta
      W.rho_pos W.delta_pos W.rho_eq W.delta_small
      W.gamma t₀ W.chart W.level_closed
    ∀ q : CostaPhysicalHoleCarrier ε,
      q ∈ ball (carrier 0) (ε * W.rho / (512 * Real.pi)) →
      ‖u.val.2.1 q‖ ≤
          (4 * Real.pi / W.rho) * (C : ℝ) *
            (((1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM) : ℝ) *
                (3 / (32 * Real.pi))) + 1 / (4 * Real.pi ^ 2) + 22) *
              (‖u.val.1‖ +
                ‖costaWeightedHoleJacobi hHM ε hε W.epsilon_target α
                  (W.alpha_eq ▸ K.alpha_lt_one).le u‖ +
                costaActualGTArticleRobinZData hHM ε hε W.epsilon_robin α
                  (W.alpha_eq ▸ K.alpha_lt_one).le u)) := by
  subst α
  dsimp only
  let carrier := costaGTPhysicalArticleCarrierMap ε W.rho W.delta
    W.rho_pos W.delta_pos W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed
  let ψ : CostaGTPlane → ℂ :=
    costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart
  let U : CostaGTPlane → ℝ :=
    costaActualGTWeightedSourceLocalSolution hHM ε hε K.alpha u
      W.gamma t₀ W.rho W.chart
  let G : CostaGTPlane → CostaGTPlane →L[ℝ] ℝ := costaGTClosedSquareGradient U
  let D : ℂ → ℂ →L[ℝ] ℝ :=
    openLiftReading (costaPhysicalHoleClosedLift ε)
      (costaPhysicalHoleClosedReading ε) u.val.2.1
  let R : ℝ≥0 := costaActualGTFlatObliqueDataSize W.problem
  let X : ℝ := ‖u.val.1‖
  let T : ℝ := ‖costaWeightedHoleJacobi hHM ε hε W.epsilon_target K.alpha
    (W.alpha_eq ▸ K.alpha_lt_one).le u‖
  let Z : ℝ := costaActualGTArticleRobinZData hHM ε hε W.epsilon_robin K.alpha
    (W.alpha_eq ▸ K.alpha_lt_one).le u
  let A : ℝ := 1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM) : ℝ) *
    (3 / (32 * Real.pi))
  let B : ℝ := 1 / (4 * Real.pi ^ 2)
  let D₀ : ℝ := A + B + 22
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
  have hzero : (0 : CostaGTPlane) ∈ costaGTOuterHalfSquare := by
    change (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) ∧
      (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) 0
    norm_num
  have hcenter : (carrier 0).val = costaTorusProjection
      (costaArticleGraphAffineMap W.gamma t₀ (ε / Real.pi) omega
        (0 : CostaGTPlane)) := by
    simp only [carrier, costaGTPhysicalArticleCarrierMap, dite_eq_left hzero]
    rw [costaGTPhysicalArticleMap]
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add]
    rw [CostaBoundaryProjectionFlatteningChart.graph_value_center W.gamma t₀ W.chart]
    rfl
  intro q hq
  have hballDistance : dist q.val
      (costaTorusProjection
        (costaArticleGraphAffineMap W.gamma t₀ (ε / Real.pi) omega
          (0 : CostaGTPlane))) < ε * W.rho / (512 * Real.pi) := by
    simpa [Metric.mem_ball, Subtype.dist_eq, carrier, hcenter] using hq
  obtain ⟨p, hpInner, hmap⟩ :=
    costaGTPhysicalArticleCarrierMap_contains_inner_boundary_ball
      ε W.rho W.delta hε hεle W.rho_pos W.rho_le W.delta_pos W.rho_eq
      W.delta_small W.gamma t₀ W.chart W.speed_lower W.speed_upper
      hgraphSlope W.level_closed q hballDistance
  have hpOuter : p ∈ costaGTOuterHalfSquare := by
    change p.1 ∈ Icc (-(1 / 64 : ℝ)) (1 / 64) ∧
      p.2 ∈ Icc (-(1 / 64 : ℝ)) 0 at hpInner
    change p.1 ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) ∧
      p.2 ∈ Icc (-(1 / 32 : ℝ)) 0
    rcases hpInner with ⟨hpX, hpY⟩
    constructor
    · constructor <;> linarith [hpX.1, hpX.2]
    · constructor <;> linarith [hpY.1, hpY.2]
  have htorus : costaTorusProjection (ψ p) = q.val := by
    have hcarrierVal := congrArg Subtype.val hmap
    simp only [costaGTPhysicalArticleCarrierMap, dite_eq_left hpOuter] at hcarrierVal
    change costaTorusProjection (ψ p) = q.val at hcarrierVal
    exact hcarrierVal
  have hclosed : ψ p ∈ costaPhysicalHoleClosedLift ε := by
    change ε ≤ costaInvariantTorusSaddleScale (costaTorusProjection (ψ p))
    rw [htorus]
    exact q.property
  have hclosedReading : costaPhysicalHoleClosedReading ε ⟨ψ p, hclosed⟩ = q := by
    apply Subtype.ext
    exact htorus
  have hsourceGradient : D (ψ p) = u.val.2.1 q := by
    dsimp [D]
    rw [openLiftReading_mem _ _ _ ⟨ψ p, hclosed⟩, hclosedReading]
  have hGTgradient : ‖G p‖ ≤ ((C * R : ℝ≥0) : ℝ) := by
    have h := hConclusion.1 p hpInner
    rw [W.problem_gradient_eq] at h
    simpa [G, U, R, costaActualGTFlatObliqueDataSize] using h.2.1
  let E := costaGTPhysicalArticleMap_fderivEquiv
    ε hε W.rho W.rho_pos W.rho_le W.gamma W.gamma_smooth t₀ W.chart
    W.speed_lower W.acceleration_bound p hpOuter
  let Bmap : ℂ →L[ℝ] CostaGTPlane := E.symm.toContinuousLinearMap
  have hgradWithin := costaActualGTWeightedSourceLocalSolution_fderivWithin_eq_pullback
    hHM ε hε K.alpha u W.gamma t₀ W.rho W.delta W.chart
    W.rho_pos W.delta_pos W.rho_eq W.delta_small W.level_closed W.level_interior
    p hpOuter
  change G p = ((ε⁻¹ : ℝ) • D (ψ p)).comp (fderiv ℝ ψ p) at hgradWithin
  have hMapSpec (z : ℂ) : fderiv ℝ ψ p (Bmap z) = z := by
    change E (E.symm z) = z
    exact E.apply_symm_apply z
  have hgradB (z : ℂ) : G p (Bmap z) = ((ε⁻¹ : ℝ) • D (ψ p)) z := by
    calc
      G p (Bmap z) = (((ε⁻¹ : ℝ) • D (ψ p)).comp (fderiv ℝ ψ p)) (Bmap z) := by
        rw [hgradWithin]
      _ = ((ε⁻¹ : ℝ) • D (ψ p)) (fderiv ℝ ψ p (Bmap z)) := rfl
      _ = ((ε⁻¹ : ℝ) • D (ψ p)) z := by rw [hMapSpec]
  have hgradScaled (z : ℂ) : ε * G p (Bmap z) = D (ψ p) z := by
    rw [hgradB]
    simp [smul_eq_mul, ne_of_gt hε]
  have hBbound : ‖Bmap‖ ≤ 4 * Real.pi / (ε * W.rho) := by
    apply ContinuousLinearMap.opNorm_le_bound _
      (div_pos (by positivity) (mul_pos hε W.rho_pos)).le
    intro z
    obtain ⟨v, hv, hvNorm⟩ := costaGTPhysicalArticleMap_fderiv_preimage_bound
      ε hε W.rho W.rho_pos W.rho_le W.gamma W.gamma_smooth t₀ W.chart
      W.speed_lower W.acceleration_bound p hpOuter z
    have hv' : E v = z := by
      change fderiv ℝ ψ p v = z
      exact hv
    have hvEq : E.symm z = v := by
      calc
        E.symm z = E.symm (E v) := by rw [hv']
        _ = v := E.symm_apply_apply v
    calc
      ‖Bmap z‖ = ‖v‖ := by
        change ‖E.symm z‖ = ‖v‖
        rw [hvEq]
      _ ≤ (4 * Real.pi / (ε * W.rho)) * ‖z‖ := hvNorm
  have hgradientNorm : ‖D (ψ p)‖ ≤
      ε * ‖G p‖ * (4 * Real.pi / (ε * W.rho)) := by
    have hmap : D (ψ p) = ε • (G p).comp Bmap := by
      ext z
      change D (ψ p) z = ε * G p (Bmap z)
      exact (hgradScaled z).symm
    rw [hmap]
    calc
      ‖ε • (G p).comp Bmap‖ = ‖ε‖ * ‖(G p).comp Bmap‖ := norm_smul _ _
      _ ≤ ε * (‖G p‖ * ‖Bmap‖) := by
        rw [Real.norm_of_nonneg hε.le]
        exact mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.opNorm_comp_le (G p) Bmap) hε.le
      _ ≤ ε * (‖G p‖ * (4 * Real.pi / (ε * W.rho))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hBbound (norm_nonneg _)) hε.le
      _ = ε * ‖G p‖ * (4 * Real.pi / (ε * W.rho)) := by ring
  have hphysicalGradient : ‖u.val.2.1 q‖ ≤
      (4 * Real.pi / W.rho) * ((C * R : ℝ≥0) : ℝ) := by
    rw [← hsourceGradient]
    calc
      ‖D (ψ p)‖ ≤ ε * ‖G p‖ * (4 * Real.pi / (ε * W.rho)) := hgradientNorm
      _ ≤ ε * ((C * R : ℝ≥0) : ℝ) *
          (4 * Real.pi / (ε * W.rho)) := by
        have hF : 0 ≤ 4 * Real.pi / (ε * W.rho) :=
          (div_pos (by positivity) (mul_pos hε W.rho_pos)).le
        calc
          ε * ‖G p‖ * (4 * Real.pi / (ε * W.rho)) =
              (ε * ‖G p‖) * (4 * Real.pi / (ε * W.rho)) := by ring
          _ ≤ (ε * ((C * R : ℝ≥0) : ℝ)) *
              (4 * Real.pi / (ε * W.rho)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hGTgradient hε.le) hF
          _ = ε * ((C * R : ℝ≥0) : ℝ) *
              (4 * Real.pi / (ε * W.rho)) := by ring
      _ = (4 * Real.pi / W.rho) * ((C * R : ℝ≥0) : ℝ) := by
        field_simp [ne_of_gt hε, ne_of_gt W.rho_pos]
  have hboundary : (W.problem.boundarySup : ℝ) = Z := by
    simpa [Z] using W.problem_boundary_sup_eq_robin_data
  have hArticleData := costaActualGTReconstructedPhysicalHessianArticleDataSize_le_common_XYZ_data
    hHM ε hε K.alpha u t₀ K W
  have hRArticle : (R : ℝ) ≤
      (costaActualGTReconstructedPhysicalHessianArticleDataSize
        hHM ε hε K K.alpha u t₀ W : ℝ) := by
    have h := W.problem_data_sum_bound
    unfold costaActualGTReconstructedPhysicalHessianArticleDataSize
    rw [Real.coe_toNNReal _ (by positivity)]
    simpa [R, X, T, Z, costaActualGTFlatObliqueDataSize] using h
  have harticleBound' : (R : ℝ) ≤ D₀ * (X + T + Z) :=
    le_trans hRArticle hArticleData
  have hCR : ((C * R : ℝ≥0) : ℝ) ≤
      (C : ℝ) * (D₀ * (X + T + Z)) := by
    rw [NNReal.coe_mul]
    exact mul_le_mul_of_nonneg_left harticleBound' (NNReal.coe_nonneg C)
  calc
    ‖u.val.2.1 q‖ ≤ (4 * Real.pi / W.rho) * ((C * R : ℝ≥0) : ℝ) :=
      hphysicalGradient
    _ ≤ (4 * Real.pi / W.rho) * ((C : ℝ) * (D₀ * (X + T + Z))) :=
      mul_le_mul_of_nonneg_left hCR (div_pos (by positivity) W.rho_pos).le
    _ = (4 * Real.pi / W.rho) * (C : ℝ) *
          (D₀ * (X + T + Z)) := by ring


end SteklovLean.Costa
