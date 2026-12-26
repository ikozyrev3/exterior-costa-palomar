module

public import SteklovLean.Costa.ActualGTBoundaryGradientEstimate
public import SteklovLean.Costa.ActualGTInteriorGradient
public import SteklovLean.Costa.ActualGTLinearCorrectedSchauder
public import SteklovLean.Costa.ActualGTReconstructedHessianBoundaryBall
public import SteklovLean.Costa.ActualHoleLowWeightBoundaryProximity

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric
open scoped NNReal Topology ContDiff
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 500000

theorem costaActualGTBoundaryPoint_has_reconstructed_hessian_ball_corrected
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (hGT : GilbargTrudinger1983FlatObliqueSchauderHolder) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∃ K : CostaGTFlatObliqueControls,
        ∃ C : ℝ≥0, 0 < C ∧
          ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
            ∃ Ccurve : ℝ≥0, 0 < Ccurve ∧
            ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ →
            ∀ u : CostaPhysicalHoleWeightedSource hHM ε hε α,
              ∀ q : CostaPhysicalHoleCarrier ε,
                q.val ∈ frontier (costaPhysicalHoleDomain ε) →
                  ∃ W : CostaActualGTChartAssembly hHM ε hε α u 0 K,
                    q = costaGTPhysicalArticleCarrierMap ε W.rho W.delta
                      W.rho_pos W.delta_pos W.rho_eq W.delta_small
                    W.gamma 0 W.chart W.level_closed 0 ∧ W.rho = ρ₀ ∧
                    W.curve_third_derivative_bound_constant = Ccurve ∧
                    costaGTFlatObliqueConclusion K W.problem C ∧
                    HolderOnWith
                      (costaActualGTReconstructedPhysicalHessianBoundaryBallConstant
                        hHM ε hε K C α u 0 W)
                      α
                      (costaActualGTPhysicalHessianCarrierField hHM ε hε α u)
                      (ball
                        (costaGTPhysicalArticleCarrierMap ε W.rho W.delta
                          W.rho_pos W.delta_pos W.rho_eq W.delta_small
                          W.gamma 0 W.chart W.level_closed 0)
                        (ε * W.rho / (512 * Real.pi))) := by
  obtain ⟨εGT, hεGT, K, ρ₀, hρ₀, Ccurve, hCcurve, C, hC, hEstimate⟩ :=
    costaActualGTFlatObliqueProblem_global_corrected_schauder_estimate hHM α hα hα1 hGT
  obtain ⟨εBoundary, hεBoundary, hBoundary⟩ :=
    costaPhysicalHoleBoundary_exists_global_article_parameter hHM
  obtain ⟨εRoot, hεRoot, hRoot⟩ :=
    saddleRescaledSphereLevel_existsUnique_radial_root
  let ε₀ := min εGT (min εBoundary εRoot)
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hεGT (lt_min hεBoundary hεRoot)
  refine ⟨ε₀, hε₀, K, C, hC, ρ₀, hρ₀, Ccurve, hCcurve, ?_⟩
  intro ε hε hεsmall u q hq
  have hεsmall' : ε < min εBoundary εRoot :=
    (lt_min_iff.mp hεsmall).2
  have hεBoundary' : ε < εBoundary := (lt_min_iff.mp hεsmall').1
  have hεRoot' : ε < εRoot := (lt_min_iff.mp hεsmall').2
  have hεGT' : ε < εGT :=
    lt_of_lt_of_le hεsmall (min_le_left _ _)
  obtain ⟨y, hy, radius, hradius, hrootBoundary, hboundaryPoint⟩ :=
    hBoundary ε hε hεBoundary' q.val hq
  obtain ⟨W, hDirection, hWρ, hWcurve, hConclusion⟩ :=
    hEstimate ε hε hεGT' y hy u 0
  obtain ⟨_rRoot, _hrRoot, hUnique⟩ := hRoot ε hε hεRoot' y hy
  have hrootW := W.boundaryRadius_spec 0
  rw [hDirection] at hrootW
  have hrootW' :
      W.boundaryRadius 0 ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • W.boundaryRadius 0 • y ∈ saddleHorizontalChart.target ∧
        ‖ε • W.boundaryRadius 0 • y‖ ^ 2 +
          saddleGraphHeight (ε • W.boundaryRadius 0 • y) ^ 2 = ε ^ 2 := by
    simpa [saddleUnitCircleDirection] using hrootW
  have hrootBoundary' :
      radius 0 ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • radius 0 • y ∈ saddleHorizontalChart.target ∧
        ‖ε • radius 0 • y‖ ^ 2 + saddleGraphHeight (ε • radius 0 • y) ^ 2 = ε ^ 2 := by
    simpa [saddleUnitCircleDirection] using hrootBoundary
  have hradiusEq : W.boundaryRadius 0 = radius 0 :=
    (hUnique (W.boundaryRadius 0) hrootW').trans
      (hUnique (radius 0) hrootBoundary').symm
  have hgamma0 : W.gamma 0 =
      saddleRescaledBoundaryArticleCoordinate ε radius y 0 := by
    calc
      W.gamma 0 =
          saddleRescaledBoundaryArticleCoordinate ε W.boundaryRadius W.direction 0 :=
        congrFun W.gamma_eq 0
      _ = saddleRescaledBoundaryArticleCoordinate ε radius y 0 := by
        unfold saddleRescaledBoundaryArticleCoordinate
        rw [hDirection, hradiusEq]
  let carrier := costaGTPhysicalArticleCarrierMap ε W.rho W.delta
    W.rho_pos W.delta_pos W.rho_eq W.delta_small W.gamma 0 W.chart W.level_closed
  have hzero : (0 : CostaGTPlane) ∈ costaGTOuterHalfSquare := by
    change (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) ∧
      (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) 0
    norm_num
  have hcenter : (carrier 0).val = costaTorusProjection
      (costaArticleGraphAffineMap W.gamma 0 (ε / Real.pi) omega
        (0 : CostaGTPlane)) := by
    simp only [carrier, costaGTPhysicalArticleCarrierMap, dite_eq_left hzero]
    rw [costaGTPhysicalArticleMap]
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add]
    rw [CostaBoundaryProjectionFlatteningChart.graph_value_center W.gamma 0 W.chart]
    rfl
  have hcenterQ : (carrier 0).val = q.val := by
    calc
      (carrier 0).val =
          costaTorusProjection
            (costaArticleGraphAffineMap W.gamma 0 (ε / Real.pi) omega
              (0 : CostaGTPlane)) := hcenter
      _ = costaTorusProjection
          (omega + ((ε / Real.pi : ℝ) : ℂ) * W.gamma 0) := by
            simp [costaArticleGraphAffineMap, costaArticleGraphFrameLinearMap]
      _ = costaTorusProjection
          (omega + ((ε / Real.pi : ℝ) : ℂ) *
            saddleRescaledBoundaryArticleCoordinate ε radius y 0) := by
              rw [hgamma0]
      _ = q.val := hboundaryPoint.symm
  have hcenterEq : q = carrier 0 := by
    apply Subtype.ext
    exact hcenterQ.symm
  have hKalpha := W.alpha_eq
  cases hKalpha
  have hKα : K.alpha ≤ 1 := by
    exact hα1.le
  have hball :=
    costaActualGTFlatObliqueProblem_reconstructed_physical_hessian_holder_boundary_ball_article_data
      hHM ε hε K C hKα u 0 W hConclusion
  refine ⟨W, hcenterEq, hWρ, hWcurve, hConclusion, ?_⟩
  simpa using hball

/-- Compactness turns the pointwise boundary chart construction into a
finite source-specific cover. Each selected chart carries the explicit
article-data Holder modulus, including its actual Robin boundary-data slot. -/

theorem costaActualGTBoundary_hessian_holder_covers_low_weight_collar_corrected
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (hGT : GilbargTrudinger1983FlatObliqueSchauderHolder) :
    ∃ c η ε₀ : ℝ, 0 < c ∧ 0 < η ∧ 0 < ε₀ ∧
      ∃ K : CostaGTFlatObliqueControls, ∃ C : ℝ≥0, 0 < C ∧
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∃ Ccurve : ℝ≥0, 0 < Ccurve ∧
      ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ →
        ∀ u : CostaPhysicalHoleWeightedSource hHM ε hε α,
          ∀ q : CostaPhysicalHoleCarrier ε,
            costaPhysicalHoleWeight hHM ε q ≤ (1 + η) * ε →
              ∃ W : CostaActualGTChartAssembly hHM ε hε α u 0 K,
                W.rho = ρ₀ ∧
                W.curve_third_derivative_bound_constant = Ccurve ∧
                HolderOnWith
                  (costaActualGTReconstructedPhysicalHessianBoundaryBallConstant
                    hHM ε hε K C α u 0 W) α
                  (costaActualGTPhysicalHessianCarrierField hHM ε hε α u)
                  (ball q (c * costaPhysicalHoleWeight hHM ε q)) ∧
                ∀ x ∈ ball q (c * costaPhysicalHoleWeight hHM ε q),
                  ‖costaActualGTPhysicalHessianCarrierField hHM ε hε α u x‖ ≤
                    costaActualGTReconstructedPhysicalHessianPointwiseArticleDataBoundOfSource
                      hHM ε hε K C α u 0 W := by
  obtain ⟨εBoundary, hεBoundary, K, C, hC, ρ₀, hρ₀, Ccurve, hCcurve, hPoint⟩ :=
    costaActualGTBoundaryPoint_has_reconstructed_hessian_ball_corrected
      hHM α hα hα1 hGT
  let σ : ℝ := ρ₀ / (2048 * Real.pi)
  have hσ : 0 < σ := by dsimp [σ]; positivity
  obtain ⟨η, εProximity, hη, hεProximity, hProximity⟩ :=
    costaPhysicalHoleCarrier_near_boundary_of_weight_near_level hHM σ hσ
  let c : ℝ := ρ₀ / (2048 * Real.pi * (1 + η))
  let ε₀ : ℝ := min εBoundary εProximity
  have hc : 0 < c := by dsimp [c]; positivity
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hεBoundary hεProximity
  refine ⟨c, η, ε₀, hc, hη, hε₀, K, C, hC, ρ₀, hρ₀,
    Ccurve, hCcurve, ?_⟩
  intro ε hε hεsmall u q hweight
  have hεBoundary' : ε < εBoundary := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεProximity' : ε < εProximity := lt_of_lt_of_le hεsmall (min_le_right _ _)
  obtain ⟨p, hpfront, hqp⟩ := hProximity ε hε hεProximity' q hweight
  have hclosed : closure (costaPhysicalHoleDomain ε) = costaPhysicalHoleDomain ε :=
    closure_eq_iff_isClosed.mpr (costaPhysicalHoleDomain_isClosed ε)
  have hpDomain : p ∈ costaPhysicalHoleDomain ε :=
    hclosed ▸ frontier_subset_closure hpfront
  let qB : CostaPhysicalHoleCarrier ε := ⟨p, hpDomain⟩
  have hqBdist : dist q qB < ρ₀ * ε / (2048 * Real.pi) := by
    have hdist : dist q qB < σ * ε := by
      change dist q.val p < σ * ε
      exact hqp
    calc
      dist q qB < σ * ε := hdist
      _ = ρ₀ * ε / (2048 * Real.pi) := by dsimp [σ]; ring
  obtain ⟨W, hcenter, hWρ, hWcurve, hConclusion, hball⟩ :=
    hPoint ε hε hεBoundary' u qB hpfront
  have hAlphaEq := W.alpha_eq
  have hKα : K.alpha ≤ 1 := by rw [hAlphaEq]; exact hα1.le
  have hCombined :=
    costaActualGTFlatObliqueProblem_reconstructed_physical_hessian_holder_boundary_ball_and_pointwise_article_data_bound
      hHM ε hε K C hKα α hAlphaEq u 0 W hConclusion
  have hρeq : W.rho = ρ₀ := hWρ
  let Rsmall : ℝ := ρ₀ * ε / (2048 * Real.pi)
  have hRsmall : 0 < Rsmall := by dsimp [Rsmall]; positivity
  have hradius : c * costaPhysicalHoleWeight hHM ε q ≤ Rsmall := by
    have hc' : 0 ≤ c := hc.le
    calc
      c * costaPhysicalHoleWeight hHM ε q ≤ c * ((1 + η) * ε) :=
        mul_le_mul_of_nonneg_left hweight hc'
      _ = Rsmall := by dsimp [c, Rsmall]; field_simp
  have hlarge : 2 * Rsmall < ε * W.rho / (512 * Real.pi) := by
    rw [hρeq]
    have htemp :
        (2 * (ρ₀ * ε)) / (2048 * Real.pi) <
          (ε * ρ₀) / (512 * Real.pi) := by
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [mul_pos (mul_pos hρ₀ hε) Real.pi_pos]
    dsimp [Rsmall]
    calc
      2 * (ρ₀ * ε / (2048 * Real.pi)) =
          (2 * (ρ₀ * ε)) / (2048 * Real.pi) := by ring
      _ < (ε * ρ₀) / (512 * Real.pi) := htemp
  have hballSubset :
      ball q (c * costaPhysicalHoleWeight hHM ε q) ⊆
        ball qB (ε * W.rho / (512 * Real.pi)) := by
    intro x hx
    have hxq : dist x q < c * costaPhysicalHoleWeight hHM ε q :=
      Metric.mem_ball.mp hx
    have htriangle : dist x qB ≤ dist x q + dist q qB := dist_triangle x q qB
    apply Metric.mem_ball.mpr
    calc
      dist x qB ≤ dist x q + dist q qB := htriangle
      _ < Rsmall + Rsmall := add_lt_add_of_lt_of_lt (hxq.trans_le hradius) hqBdist
      _ = 2 * Rsmall := by ring
      _ < ε * W.rho / (512 * Real.pi) := hlarge
  refine ⟨W, hWρ, hWcurve, ?_, ?_⟩
  · intro x hx y hy
    apply hball
    · rw [← hcenter]
      exact hballSubset hx
    · rw [← hcenter]
      exact hballSubset hy
  · intro x hx
    have hx' : x ∈ ball
        (costaGTPhysicalArticleCarrierMap ε W.rho W.delta
          W.rho_pos W.delta_pos W.rho_eq W.delta_small
          W.gamma 0 W.chart W.level_closed 0)
        (ε * W.rho / (512 * Real.pi)) := by
      rw [← hcenter]
      exact hballSubset hx
    exact hCombined.2 x hx'

/-- A reconstructed physical Hessian estimate on a ball controls the exact
weighted quotient for every article pair contained in that ball. The center
weight and target exponent are the ones in the Costa local Holder space. -/

theorem costaActualGTBoundary_gradient_bound_covers_low_weight_collar_corrected
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (hGT : GilbargTrudinger1983FlatObliqueSchauderHolder) :
    ∃ c η ε₀ : ℝ, 0 < c ∧ 0 < η ∧ 0 < ε₀ ∧
      ∃ K : CostaGTFlatObliqueControls, ∃ C : ℝ≥0, 0 < C ∧
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∃ Ccurve : ℝ≥0, 0 < Ccurve ∧
      ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ →
        ∀ u : CostaPhysicalHoleWeightedSource hHM ε hε α,
          ∀ q : CostaPhysicalHoleCarrier ε,
            costaPhysicalHoleWeight hHM ε q ≤ (1 + η) * ε →
              ∃ W : CostaActualGTChartAssembly hHM ε hε α u 0 K,
                W.rho = ρ₀ ∧
                W.curve_third_derivative_bound_constant = Ccurve ∧
                ∀ x ∈ ball q (c * costaPhysicalHoleWeight hHM ε q),
                  ‖u.val.2.1 x‖ ≤
                    (4 * Real.pi / W.rho) * (C : ℝ) *
                      (((1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM) : ℝ) *
                          (3 / (32 * Real.pi))) + 1 / (4 * Real.pi ^ 2) + 22) *
                        (‖u.val.1‖ +
                          ‖costaWeightedHoleJacobi hHM ε hε W.epsilon_target α
                            (le_of_lt hα1) u‖ +
                          costaActualGTArticleRobinZData hHM ε hε W.epsilon_robin α
                            (le_of_lt hα1) u)) := by
  obtain ⟨εBoundary, hεBoundary, K, C, hC, ρ₀, hρ₀, Ccurve, hCcurve, hPoint⟩ :=
    costaActualGTBoundaryPoint_has_reconstructed_hessian_ball_corrected
      hHM α hα hα1 hGT
  let σ : ℝ := ρ₀ / (2048 * Real.pi)
  have hσ : 0 < σ := by dsimp [σ]; positivity
  obtain ⟨η, εProximity, hη, hεProximity, hProximity⟩ :=
    costaPhysicalHoleCarrier_near_boundary_of_weight_near_level hHM σ hσ
  let c : ℝ := ρ₀ / (2048 * Real.pi * (1 + η))
  let ε₀ : ℝ := min εBoundary εProximity
  have hc : 0 < c := by dsimp [c]; positivity
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hεBoundary hεProximity
  refine ⟨c, η, ε₀, hc, hη, hε₀, K, C, hC, ρ₀, hρ₀,
    Ccurve, hCcurve, ?_⟩
  intro ε hε hεsmall u q hweight
  have hεBoundary' : ε < εBoundary := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεProximity' : ε < εProximity := lt_of_lt_of_le hεsmall (min_le_right _ _)
  obtain ⟨p, hpfront, hqp⟩ := hProximity ε hε hεProximity' q hweight
  have hclosed : closure (costaPhysicalHoleDomain ε) =
      costaPhysicalHoleDomain ε :=
    closure_eq_iff_isClosed.mpr (costaPhysicalHoleDomain_isClosed ε)
  have hpDomain : p ∈ costaPhysicalHoleDomain ε :=
    hclosed ▸ frontier_subset_closure hpfront
  let qB : CostaPhysicalHoleCarrier ε := ⟨p, hpDomain⟩
  have hqBdist : dist q qB < ρ₀ * ε / (2048 * Real.pi) := by
    have hdist : dist q qB < σ * ε := by
      change dist q.val p < σ * ε
      exact hqp
    calc
      dist q qB < σ * ε := hdist
      _ = ρ₀ * ε / (2048 * Real.pi) := by dsimp [σ]; ring
  obtain ⟨W, hcenter, hWρ, hWcurve, hConclusion, _hHolder⟩ :=
    hPoint ε hε hεBoundary' u qB hpfront
  have hαEq : K.alpha = α := W.alpha_eq
  have hChartBound :=
    costaActualGTFlatObliqueProblem_physical_gradient_bound_by_article_XYZ_data
      hHM ε hε K C α hαEq u 0 W hConclusion
  have hρeq : W.rho = ρ₀ := hWρ
  let Rsmall : ℝ := ρ₀ * ε / (2048 * Real.pi)
  have hRsmall : 0 < Rsmall := by dsimp [Rsmall]; positivity
  have hradius : c * costaPhysicalHoleWeight hHM ε q ≤ Rsmall := by
    have hc' : 0 ≤ c := hc.le
    calc
      c * costaPhysicalHoleWeight hHM ε q ≤ c * ((1 + η) * ε) :=
        mul_le_mul_of_nonneg_left hweight hc'
      _ = Rsmall := by dsimp [c, Rsmall]; field_simp
  have hlarge : 2 * Rsmall < ε * W.rho / (512 * Real.pi) := by
    rw [hρeq]
    have htemp :
        (2 * (ρ₀ * ε)) / (2048 * Real.pi) <
          (ε * ρ₀) / (512 * Real.pi) := by
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [mul_pos (mul_pos hρ₀ hε) Real.pi_pos]
    dsimp [Rsmall]
    calc
      2 * (ρ₀ * ε / (2048 * Real.pi)) =
          (2 * (ρ₀ * ε)) / (2048 * Real.pi) := by ring
      _ < (ε * ρ₀) / (512 * Real.pi) := htemp
  have hballSubset :
      ball q (c * costaPhysicalHoleWeight hHM ε q) ⊆
        ball qB (ε * W.rho / (512 * Real.pi)) := by
    intro x hx
    have hxq : dist x q < c * costaPhysicalHoleWeight hHM ε q :=
      Metric.mem_ball.mp hx
    have htriangle : dist x qB ≤ dist x q + dist q qB := dist_triangle x q qB
    apply Metric.mem_ball.mpr
    calc
      dist x qB ≤ dist x q + dist q qB := htriangle
      _ < Rsmall + Rsmall := add_lt_add_of_lt_of_lt (hxq.trans_le hradius) hqBdist
      _ = 2 * Rsmall := by ring
      _ < ε * W.rho / (512 * Real.pi) := hlarge
  refine ⟨W, hWρ, hWcurve, ?_⟩
  intro x hx
  have hxChart : x ∈ ball
      (costaGTPhysicalArticleCarrierMap ε W.rho W.delta
        W.rho_pos W.delta_pos W.rho_eq W.delta_small
        W.gamma 0 W.chart W.level_closed 0)
      (ε * W.rho / (512 * Real.pi)) := by
    rw [← hcenter]
    exact hballSubset hx
  exact hChartBound x hxChart

/-- The low-weight boundary estimate and the separated-interior estimate give
one global bound for the actual physical weighted-source gradient. The
right-hand side is exactly the article's weighted value, Jacobi target, and
Robin `Z` data. -/

theorem costaActualGTStep1_global_gradient_bound_by_article_XYZ_data_corrected
    (hGTInterior : GilbargTrudinger1983InteriorSchauder)
    (hGTBoundary : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (α : ℝ≥0) (hαpos : 0 < α) (hαlt1 : α < 1) :
    ∃ Cglobal ε₀ : ℝ, 0 < Cglobal ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, (hε : 0 < ε) →
        (hεscale : ε < costaArticleScaleRadius hHM) →
        (hερ : ε < costaWeightedSourceValueHolderRadius hHM) →
        ε < ε₀ →
        ∀ u : CostaPhysicalHoleWeightedSource hHM ε hε α,
          ∃ hεop : ε < costaWeightedRobinOperatorRadius hHM,
            ∀ q : CostaPhysicalHoleCarrier ε,
              ‖u.val.2.1 q‖ ≤ Cglobal *
                (‖u.val.1‖ +
                  ‖costaWeightedHoleJacobi hHM ε hε hερ α
                    (le_of_lt hαlt1) u‖ +
                  costaActualGTArticleRobinZData hHM ε hε hεop α
                    (le_of_lt hαlt1) u) := by
  obtain ⟨c, η, ε₀, hc, hη, hε₀, K, C, hC, ρ₀, hρ₀,
      Ccurve, hCcurve, hboundary⟩ :=
    costaActualGTBoundary_gradient_bound_covers_low_weight_collar_corrected
      hHM α hαpos hαlt1 hGTBoundary
  let ηI : ℝ := min η 1
  have hηI : 0 < ηI := by
    dsimp [ηI]
    exact lt_min hη (by norm_num)
  have hηI1 : ηI ≤ 1 := by dsimp [ηI]; exact min_le_right _ _
  have hηIη : ηI ≤ η := by dsimp [ηI]; exact min_le_left _ _
  obtain ⟨Apoint, hApoint, hinterior⟩ :=
    costaActualGTInteriorChart_step1_gradient_bound
      hGTInterior hHM α (le_of_lt hαlt1) hαpos hαlt1 ηI hηI hηI1
  let Dxyz : ℝ :=
    (1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM) : ℝ) *
      (3 / (32 * Real.pi))) + 1 / (4 * Real.pi ^ 2) + 22
  let Clow : ℝ := (4 * Real.pi / ρ₀) * (C : ℝ) * Dxyz
  let Cglobal : ℝ := max Apoint Clow
  have hClow : 0 ≤ Clow := by dsimp [Clow, Dxyz]; positivity
  have hCglobal : 0 < Cglobal := by
    dsimp [Cglobal]
    exact lt_of_lt_of_le hApoint (le_max_left _ _)
  refine ⟨Cglobal, ε₀, hCglobal, hε₀, ?_⟩
  intro ε hε hεscale hερ hεsmall u
  have hfrontNonempty : (frontier (costaPhysicalHoleDomain ε)).Nonempty :=
    costaPhysicalHoleDomain_frontier_nonempty hHM ε hε hεscale
  obtain ⟨pBoundary, hpBoundary⟩ := hfrontNonempty
  have hclosed : closure (costaPhysicalHoleDomain ε) =
      costaPhysicalHoleDomain ε :=
    closure_eq_iff_isClosed.mpr (costaPhysicalHoleDomain_isClosed ε)
  have hpDomain : pBoundary ∈ costaPhysicalHoleDomain ε :=
    hclosed ▸ frontier_subset_closure hpBoundary
  let qBoundary : CostaPhysicalHoleCarrier ε := ⟨pBoundary, hpDomain⟩
  have hqBoundaryWeight : costaPhysicalHoleWeight hHM ε qBoundary = ε :=
    costaPhysicalHoleWeight_on_frontier hHM ε hεscale qBoundary hpBoundary
  have hboundaryLow :
      costaPhysicalHoleWeight hHM ε qBoundary ≤ (1 + η) * ε := by
    rw [hqBoundaryWeight]
    nlinarith [hε, hη]
  obtain ⟨Wboundary, _, _, _⟩ :=
    hboundary ε hε hεsmall u qBoundary hboundaryLow
  let hεop : ε < costaWeightedRobinOperatorRadius hHM :=
    Wboundary.epsilon_robin
  refine ⟨hεop, ?_⟩
  intro q
  let w : ℝ := costaPhysicalHoleWeight hHM ε q
  let U : ℝ := ‖u.val.1‖
  let T : ℝ := ‖costaWeightedHoleJacobi hHM ε hε hερ α
    (le_of_lt hαlt1) u‖
  let Z : ℝ := costaActualGTArticleRobinZData hHM ε hε hεop α
    (le_of_lt hαlt1) u
  let N : ℝ := U + T + Z
  have hw : 0 < w := costaPhysicalHoleWeight_pos hHM ε hε q
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hZ : 0 ≤ Z := by
    dsimp [Z, costaActualGTArticleRobinZData]
    positivity
  have hN : 0 ≤ N := by dsimp [N]; linarith
  by_cases hlow : w ≤ (1 + η) * ε
  · obtain ⟨W, hWρ, _hWcurve, hpointwise⟩ :=
      hboundary ε hε hεsmall u q hlow
    have hqball : q ∈ ball q (c * w) :=
      Metric.mem_ball_self (mul_pos hc hw)
    have hraw := hpointwise q hqball
    have hlowBound : ‖u.val.2.1 q‖ ≤ Clow * N := by
      rw [hWρ] at hraw
      have hproof : hεop = W.epsilon_robin := Subsingleton.elim _ _
      have hscaled :=
        (show ‖u.val.2.1 q‖ ≤
            (4 * Real.pi / ρ₀) * (C : ℝ) *
              (Dxyz * N) from by
          simpa [Dxyz, N, U, T, Z, hproof] using hraw)
      calc
        ‖u.val.2.1 q‖ ≤
            (4 * Real.pi / ρ₀) * (C : ℝ) * (Dxyz * N) := hscaled
        _ = Clow * N := by dsimp [Clow]; ring
    calc
      ‖u.val.2.1 q‖ ≤ Clow * N := hlowBound
      _ ≤ Cglobal * N :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hN
  · have hhigh : (1 + ηI) * ε ≤ w := by
      have hgt : (1 + η) * ε < w := lt_of_not_ge hlow
      nlinarith [hgt, hηIη, hε]
    have hinter := hinterior ε hε hεscale hερ u q hhigh
    have hUT : 0 ≤ U + T := add_nonneg hU hT
    have hUTN : U + T ≤ N := by
      dsimp [N]
      exact le_add_of_nonneg_right hZ
    calc
      ‖u.val.2.1 q‖ ≤ Apoint * (U + T) := by
        simpa [U, T] using hinter
      _ ≤ Apoint * N := mul_le_mul_of_nonneg_left hUTN hApoint.le
      _ ≤ Cglobal * N :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hN


end SteklovLean.Costa
