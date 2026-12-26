module

public import SteklovLean.Costa.ActualGTRobinPhysicalCurve

@[expose] public section

/-! Directly transfer the paper's intrinsic scaled boundary `Z` norm to
the actual Robin datum in tangent-flattened coordinates. This avoids a
comparison constant from an arbitrarily selected finite chart cover. -/

noncomputable section
set_option maxHeartbeats 20000000
namespace SteklovLean.Costa

open Set Manifold Bundle Metric
open scoped NNReal ContDiff Manifold Bundle

/-- The actual article Robin datum has uniform value and tangent-chart
derivative controls in the intrinsic article `Z` norm. In particular, the
constants do not depend on a finite cover or a chosen chart target. -/
theorem costaActualRobinBoundaryData_article_tangent_chart_Z_estimate
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (α : NNReal) (hα : 0 < α) (hα1 : α < 1) :
    ∃ ε₀ > 0, ∀ ε : ℝ, (hε : 0 < ε) → (hεsmall : ε < ε₀) →
      (hεop : ε < costaWeightedRobinOperatorRadius hHM) →
      ∀ y : ℂ, ‖y‖ = 1 →
        ∀ u : CostaPhysicalHoleWeightedSource hHM ε hε α,
          ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
            (∀ t : ℝ,
              radius t ∈ Ioo (1 / 2) (3 / 2) ∧
                ε • (radius t • saddleUnitCircleDirection y t) ∈
                  saddleHorizontalChart.target ∧
                ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
                  saddleGraphHeight
                    (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2) ∧
            ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
            ∃ hfront : ∀ s : ℝ,
              costaTorusProjection
                (omega + ((ε / Real.pi : ℝ) : ℂ) *
                  saddleRescaledBoundaryArticleCoordinate ε radius y s) ∈
                frontier (costaPhysicalHoleDomain ε),
              let hεnormal := hεop.trans_le (costaWeightedRobinOperatorRadius_le hHM)
              let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
              let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
                costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
              let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
                costaPhysicalBoundary_isManifold hHM ε hε hεatlas
              let := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
              let z : ℝ → ℂ := fun t => omega + ((ε / Real.pi : ℝ) : ℂ) *
                saddleRescaledBoundaryArticleCoordinate ε radius y t
              let q : ℝ → CostaPhysicalHoleBoundary ε :=
                costaPhysicalHoleFrontierCurve ε z hfront
              let f : C(CostaPhysicalHoleBoundary ε, ℝ) :=
                costaWeightedSourceBoundaryRobinContinuousOperator
                  hHM ε hε hεnormal α u
              let hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f :=
                (costaWeightedRobinOperator_function_class
                  hHM ε hε hεop α hα1.le u).1
              let b : ℝ → ℝ := fun t => f (q t)
              let Z : ℝ :=
                ‖f‖ + ε * ‖costaBoundaryArclengthDerivativeCMap
                  hHM ε hε hεnormal f hf‖ +
                ε ^ (1 + (α : ℝ)) *
                  (nnHolderNorm α
                    (costaBoundaryArclengthDerivative hHM ε hε hεnormal f) : ℝ)
              (∀ s : ℝ,
                b s = costaWeightedSourceBoundaryRobinReading
                  hHM ε hε hεatlas α u (q s)) ∧
              ∀ t₀ : ℝ,
                ∃ c : CostaBoundaryProjectionFlatteningChart
                    (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀,
                  ContDiffOn ℝ 1 (fun x => b (c.parameterChart.symm x))
                    c.parameterChart.target ∧
                  ContDiffOn ℝ 1 (fun x => b (c.parameterChart.symm x))
                    costaGTBoundaryIntervalInterior ∧
                  ContinuousOn (fun x => b (c.parameterChart.symm x))
                    costaGTBoundaryInterval ∧
                  (∀ x ∈ costaGTBoundaryInterval,
                    |b (c.parameterChart.symm x)| ≤ Z) ∧
                  (∀ x ∈ costaGTBoundaryInterval,
                    |deriv (fun x => b (c.parameterChart.symm x)) x| ≤
                      4 * Z) ∧
                  HolderOnWith (Real.toNNReal (152 * Z)) α
                    (deriv (fun x => b (c.parameterChart.symm x)))
                    costaGTBoundaryInterval ∧
                  ContinuousOn
                    (deriv (fun x => b (c.parameterChart.symm x)))
                    costaGTBoundaryInterval := by
  obtain ⟨εgeom, hεgeom, hgeom⟩ :=
    costaPhysicalHoleBoundary_article_curve_speed_controls hHM α hα1.le
  obtain ⟨εcharts, hεcharts, hcharts⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_uniform_flattening_charts
  obtain ⟨εnormal, hεnormalBound, hnormal⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_unit_normal α hα1.le
  obtain ⟨εroot, hεroot, hroot⟩ :=
    saddleRescaledSphereLevel_existsUnique_radial_root
  let ε₀ : ℝ := min εgeom (min εcharts (min εnormal εroot))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hεgeom (lt_min hεcharts (lt_min hεnormalBound hεroot))
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall hεop y hy u
  have hεgeom' : ε < εgeom := hεsmall.trans_le (by
    dsimp [ε₀]
    exact min_le_left _ _)
  have hεcharts' : ε < εcharts := hεsmall.trans_le (by
    dsimp [ε₀]
    exact le_trans (min_le_right _ _) (min_le_left _ _))
  have hεnormal' : ε < εnormal := hεsmall.trans_le (by
    dsimp [ε₀]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hεroot' : ε < εroot := hεsmall.trans_le (by
    dsimp [ε₀]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  obtain ⟨hεnormalGeom, radius, hradius, hspec, hcurve, hfront,
      _hnormalArticle, hqLip, hchain, hspeedHolder, hspeed⟩ :=
    hgeom ε hε hεgeom' y hy
  obtain ⟨radiusC, _hradiusC, _hperiodC, hcurveC, _hcurvePeriodC,
      hspecC, hchartFamily⟩ := hcharts ε hε hεcharts' y hy
  obtain ⟨radiusN, _hradiusN, _hperiodN, hspecN, hcurveN, _hcurvePeriodN,
      _hspeedLowerN, hderivHolderN, _hunitN, _hnormalHolderN⟩ :=
    hnormal ε hε hεnormal' y hy
  have hradiusC (t : ℝ) : radiusC t = radius t := by
    obtain ⟨_r₀, _hr₀, hunique⟩ :=
      hroot ε hε hεroot' (saddleUnitCircleDirection y t)
        (saddleUnitCircleDirection_norm hy t)
    have hspecRootC : radiusC t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • radiusC t • saddleUnitCircleDirection y t ∈ saddleHorizontalChart.target ∧
        ‖ε • radiusC t • saddleUnitCircleDirection y t‖ ^ 2 +
          saddleGraphHeight (ε • radiusC t • saddleUnitCircleDirection y t) ^ 2 = ε ^ 2 :=
      ⟨(hspecC t).1, (hspecC t).2.1, (hspecC t).2.2.1⟩
    exact (hunique (radiusC t) hspecRootC).trans
      (hunique (radius t) (hspec t)).symm
  have hradiusN (t : ℝ) : radiusN t = radius t := by
    obtain ⟨_r₀, _hr₀, hunique⟩ :=
      hroot ε hε hεroot' (saddleUnitCircleDirection y t)
        (saddleUnitCircleDirection_norm hy t)
    exact (hunique (radiusN t) (hspecN t)).trans
      (hunique (radius t) (hspec t)).symm
  let γ : ℝ → ℂ := saddleRescaledBoundaryArticleCoordinate ε radius y
  have hcurveCEq :
      saddleRescaledBoundaryArticleCoordinate ε radiusC y = γ := by
    funext t
    simp [γ, saddleRescaledBoundaryArticleCoordinate, hradiusC t]
  have hcurveNEq :
      saddleRescaledBoundaryArticleCoordinate ε radiusN y = γ := by
    funext t
    simp [γ, saddleRescaledBoundaryArticleCoordinate, hradiusN t]
  have hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2 := by
    intro t
    have hsecondEq := congrArg (fun γ : ℝ → ℂ => deriv (deriv γ) t) hcurveCEq
    rw [← hsecondEq]
    exact (hspecC t).2.2.2.2
  have hderivCurveNEq := congrArg deriv hcurveNEq
  have hγderivHolder : HolderWith (4 : NNReal) α (deriv γ) := by
    simpa only [hderivCurveNEq] using hderivHolderN
  have hγderivHolder' : ∀ s t : ℝ,
      ‖deriv γ s - deriv γ t‖ ≤ 4 * |s - t| ^ (α : ℝ) := by
    intro s t
    have h := hγderivHolder.dist_le s t
    calc
      ‖deriv γ s - deriv γ t‖ ≤
          ((4 : NNReal) : ℝ) * |s - t| ^ (α : ℝ) := by
        simpa only [dist_eq_norm, Real.dist_eq, Real.norm_eq_abs] using h
      _ = 4 * |s - t| ^ (α : ℝ) := by norm_num
  let hεnormal := hεop.trans_le (costaWeightedRobinOperatorRadius_le hHM)
  let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  let z : ℝ → ℂ := fun t => omega + ((ε / Real.pi : ℝ) : ℂ) * γ t
  let q : ℝ → CostaPhysicalHoleBoundary ε :=
    costaPhysicalHoleFrontierCurve ε z hfront
  let f : C(CostaPhysicalHoleBoundary ε, ℝ) :=
    costaWeightedSourceBoundaryRobinContinuousOperator hHM ε hε hεnormal α u
  let hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f :=
    (costaWeightedRobinOperator_function_class hHM ε hε hεop α hα1.le u).1
  let b : ℝ → ℝ := fun t => f (q t)
  let Z : ℝ := ‖f‖ + ε *
      ‖costaBoundaryArclengthDerivativeCMap hHM ε hε hεnormal f hf‖ +
    ε ^ (1 + (α : ℝ)) *
      (nnHolderNorm α (costaBoundaryArclengthDerivative hHM ε hε hεnormal f) : ℝ)
  have hZnonneg : 0 ≤ Z := by
    dsimp [Z]
    positivity
  have hDholder : MemHolder α
      (costaBoundaryArclengthDerivative hHM ε hε hεnormal f) := by
    exact (costaWeightedRobinOperator_function_class
      hHM ε hε hεop α hα1.le u).2
  have hDsup : ∀ s : ℝ, ε * abs
      (costaBoundaryArclengthDerivative hHM ε hε hεnormal f (q s)) ≤ Z := by
    intro s
    have hpoint : abs (costaBoundaryArclengthDerivative hHM ε hε hεnormal f (q s)) ≤
        ‖costaBoundaryArclengthDerivativeCMap hHM ε hε hεnormal f hf‖ := by
      calc
        _ = ‖costaBoundaryArclengthDerivativeCMap hHM ε hε hεnormal f hf (q s)‖ := by
          rw [Real.norm_eq_abs]
          rfl
        _ ≤ ‖costaBoundaryArclengthDerivativeCMap hHM ε hε hεnormal f hf‖ :=
          ContinuousMap.norm_coe_le_norm _ _
    have hεD : ε * abs
        (costaBoundaryArclengthDerivative hHM ε hε hεnormal f (q s)) ≤
          ε * ‖costaBoundaryArclengthDerivativeCMap hHM ε hε hεnormal f hf‖ :=
      mul_le_mul_of_nonneg_left hpoint hε.le
    calc
      ε * abs (costaBoundaryArclengthDerivative hHM ε hε hεnormal f (q s)) ≤
          ε * ‖costaBoundaryArclengthDerivativeCMap hHM ε hε hεnormal f hf‖ := hεD
      _ ≤ Z := by
        dsimp [Z]
        have hfirst : 0 ≤ ‖f‖ := norm_nonneg _
        have hthird : 0 ≤ ε ^ (1 + (α : ℝ)) *
            (nnHolderNorm α
              (costaBoundaryArclengthDerivative hHM ε hε hεnormal f) : ℝ) :=
          mul_nonneg (Real.rpow_nonneg hε.le _)
            (NNReal.coe_nonneg _)
        linarith
  have hDholderScaled : ε ^ (1 + (α : ℝ)) *
      (nnHolderNorm α
        (costaBoundaryArclengthDerivative hHM ε hε hεnormal f) : ℝ) ≤ Z := by
    dsimp [Z]
    have hfirst : 0 ≤ ‖f‖ := norm_nonneg _
    have hsecond : 0 ≤ ε *
        ‖costaBoundaryArclengthDerivativeCMap hHM ε hε hεnormal f hf‖ :=
      mul_nonneg hε.le (norm_nonneg _)
    linarith
  have hchain' : ∀ s : ℝ,
      deriv b s = costaBoundaryArclengthDerivative hHM ε hε hεnormal f (q s) *
        ‖deriv z s‖ := by
    intro s
    have h := hchain f hf s
    simpa [b, f, q, z, γ] using h
  have hspeed' : ∀ s : ℝ, |‖deriv z s‖| ≤ 2 * ε := by
    intro s
    rw [abs_of_nonneg (norm_nonneg _)]
    have hratio : ε / Real.pi ≤ ε := by
      rw [div_le_iff₀ Real.pi_pos]
      have hprod : 0 < ε * (Real.pi - 1) :=
        mul_pos hε (by linarith [Real.pi_gt_three])
      nlinarith
    calc
      ‖deriv z s‖ ≤ 2 * (ε / Real.pi) := hspeed s
      _ ≤ 2 * ε := mul_le_mul_of_nonneg_left hratio (by norm_num)
  have hspeedHolder' : ∀ s t : ℝ,
      |‖deriv z s‖ - ‖deriv z t‖| ≤ 2 * ε * |s - t| ^ (α : ℝ) := by
    intro s t
    have h := hspeedHolder.dist_le s t
    have hholder : |‖deriv z s‖ - ‖deriv z t‖| ≤
        (ε / Real.pi) * 4 * |s - t| ^ (α : ℝ) := by
      simpa [z, γ, Real.dist_eq, NNReal.coe_mul,
        Real.coe_toNNReal (ε / Real.pi) (le_of_lt (div_pos hε Real.pi_pos))] using h
    have hfactor : (ε / Real.pi) * 4 ≤ 2 * ε := by
      have hcoef : 4 / Real.pi ≤ 2 := by
        rw [div_le_iff₀ Real.pi_pos]
        nlinarith [Real.pi_gt_three]
      calc
        (ε / Real.pi) * 4 = ε * (4 / Real.pi) := by ring
        _ ≤ ε * 2 := mul_le_mul_of_nonneg_left hcoef hε.le
        _ = 2 * ε := by ring
    exact hholder.trans (mul_le_mul_of_nonneg_right hfactor
      (Real.rpow_nonneg (abs_nonneg _) _))
  have hDsupI : ∀ x ∈ (univ : Set ℝ), ε * abs
      (costaBoundaryArclengthDerivative hHM ε hε hεnormal f (q x)) ≤ Z := by
    intro x _
    exact hDsup x
  have hspeedI : ∀ x ∈ (univ : Set ℝ), |‖deriv z x‖| ≤ 2 * ε := by
    intro x _
    exact hspeed' x
  have hspeedHolderI : ∀ x ∈ (univ : Set ℝ), ∀ y ∈ (univ : Set ℝ),
      |‖deriv z x‖ - ‖deriv z y‖| ≤ 2 * ε * |x - y| ^ (α : ℝ) := by
    intro x _ y _
    exact hspeedHolder' x y
  have hchainI : ∀ x ∈ (univ : Set ℝ),
      deriv b x = costaBoundaryArclengthDerivative hHM ε hε hεnormal f (q x) *
        ‖deriv z x‖ := by
    intro x _
    exact hchain' x
  have htransport := costaActualRobinBoundaryData_derivative_transport_of_holder_norm
    hHM ε hε hεnormalGeom univ α hα1.le Z Z 2 2 hZnonneg hZnonneg f q
      (fun s => ‖deriv z s‖) b hDsupI hDholder hDholderScaled hqLip
      hspeedI hspeedHolderI hchainI
  have hb : ContDiff ℝ 1 b := by
    have hfMD : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f := hf
    have hqMD : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 q := by
      intro t
      have hqAt := contMDiffAt_costaPhysicalHoleFrontierCurve
        hHM ε hε hεatlas z (by dsimp [z]; fun_prop) hfront t
      exact hqAt.of_le (by norm_num)
    exact contMDiff_iff_contDiff.mp (hfMD.comp hqMD)
  have hread : ∀ s : ℝ, b s =
      costaWeightedSourceBoundaryRobinReading hHM ε hε hεatlas α u (q s) := by
    intro s
    change costaWeightedSourceBoundaryRobinContinuousOperator
      hHM ε hε hεnormal α u (q s) = _
    exact costaWeightedSourceBoundaryRobinContinuousOperator_apply
      hHM ε hε hεnormal α u (q s)
  refine ⟨radius, hradius, hspec, hcurve, hfront, hread, ?_⟩
  intro t₀
  have hspeed₀ : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖ := by
    rw [← congrFun (congrArg deriv hcurveCEq) t₀]
    exact (hspecC t₀).2.2.2.1
  obtain ⟨cC⟩ := hchartFamily t₀
  have c : CostaBoundaryProjectionFlatteningChart γ t₀ := by
    rw [← hcurveCEq]
    exact cC
  have hM : ∀ t : ℝ, |deriv b t| ≤ 2 * Z := by
    intro t
    exact htransport.1 t (Set.mem_univ t)
  have hK : ∀ s t : ℝ, |deriv b s - deriv b t| ≤
      6 * Z * |s - t| ^ (α : ℝ) := by
    intro s t
    have h := htransport.2 s (by simp : s ∈ univ) t (by simp : t ∈ univ)
    calc
      |deriv b s - deriv b t| ≤ (2 * (2 * Z) + Z * 2) *
          |s - t| ^ (α : ℝ) := h
      _ = 6 * Z * |s - t| ^ (α : ℝ) := by ring
  have htransportChart := costaActualRobinBoundaryData_tangent_chart_derivative_transport
    γ hcurve hsecond t₀ hspeed₀ c α hα1.le
    hγderivHolder' b hb (2 * Z) (6 * Z)
    (mul_nonneg (by norm_num) hZnonneg)
    (mul_nonneg (by norm_num) hZnonneg) hM hK
  have hintervalBall (x : ℝ) (hx : x ∈ costaGTBoundaryInterval) :
      x ∈ closedBall 0 (1 / 32 : ℝ) := by
    have hxIcc : x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) := by
      simpa [costaGTBoundaryInterval] using hx
    have hxabs : |x| ≤ 1 / 32 := abs_le.mpr hxIcc
    simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using hxabs
  have hintervalTarget (x : ℝ) (hx : x ∈ costaGTBoundaryInterval) :
      x ∈ c.parameterChart.target := c.target_uniform_radius (hintervalBall x hx)
  have hbChart : ContDiffOn ℝ 1 (fun x => b (c.parameterChart.symm x))
      c.parameterChart.target := by
    intro x hx
    have hinverse : ContDiffAt ℝ 1 c.parameterChart.symm x :=
      ((c.parameter_inverse_smooth x hx).contDiffAt
        (c.parameterChart.open_target.mem_nhds hx)).of_le (by norm_num)
    exact (hb.contDiffAt.comp x hinverse).contDiffWithinAt
  have hbBoundaryRegular : ContDiffOn ℝ 1
      (fun x => b (c.parameterChart.symm x)) costaGTBoundaryIntervalInterior :=
    hbChart.mono (fun x hx => hintervalTarget x (interior_subset hx))
  have hbContinuousTarget : ContinuousOn
      (fun x => b (c.parameterChart.symm x)) c.parameterChart.target :=
    contDiffOn_zero.mp (hbChart.of_le (by norm_num))
  have hbBoundaryContinuous : ContinuousOn
      (fun x => b (c.parameterChart.symm x)) costaGTBoundaryInterval :=
    hbContinuousTarget.mono hintervalTarget
  have hchartHolder : ∀ x ∈ closedBall 0 (1 / 32 : ℝ),
      ∀ y ∈ closedBall 0 (1 / 32 : ℝ),
        |deriv (fun x => b (c.parameterChart.symm x)) x -
          deriv (fun x => b (c.parameterChart.symm x)) y| ≤
          152 * Z * |x - y| ^ (α : ℝ) := by
    intro x hx y hy
    have h := htransportChart.2 x hx y hy
    calc
      |deriv (fun x => b (c.parameterChart.symm x)) x -
          deriv (fun x => b (c.parameterChart.symm x)) y| ≤
          (4 * (6 * Z) + 64 * (2 * Z)) * |x - y| ^ (α : ℝ) := h
      _ = 152 * Z * |x - y| ^ (α : ℝ) := by ring
  have hchartHolderOn : HolderOnWith (Real.toNNReal (152 * Z)) α
      (deriv (fun x => b (c.parameterChart.symm x))) costaGTBoundaryInterval := by
    intro x hx y hy
    rw [edist_dist, edist_dist, ENNReal.ofNNReal_toNNReal,
      ENNReal.ofReal_rpow_of_nonneg (dist_nonneg) α.coe_nonneg,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [Real.dist_eq] using
        hchartHolder x (hintervalBall x hx) y (hintervalBall y hy))
  have hvalue : ∀ x ∈ costaGTBoundaryInterval,
      |b (c.parameterChart.symm x)| ≤ Z := by
    intro x hx
    have hpoint : |f (q (c.parameterChart.symm x))| ≤ ‖f‖ := by
      rw [← Real.norm_eq_abs]
      exact ContinuousMap.norm_coe_le_norm _ _
    dsimp [b]
    have hZvalue : ‖f‖ ≤ Z := by
      dsimp [Z]
      have hsecond' : 0 ≤ ε *
          ‖costaBoundaryArclengthDerivativeCMap hHM ε hε hεnormal f hf‖ :=
        mul_nonneg hε.le (norm_nonneg _)
      have hthird' : 0 ≤ ε ^ (1 + (α : ℝ)) *
          (nnHolderNorm α
            (costaBoundaryArclengthDerivative hHM ε hε hεnormal f) : ℝ) :=
        mul_nonneg (Real.rpow_nonneg hε.le _) (NNReal.coe_nonneg _)
      linarith
    exact hpoint.trans hZvalue
  refine ⟨c, hbChart, hbBoundaryRegular, hbBoundaryContinuous,
    hvalue, ?_, hchartHolderOn, ?_⟩
  · intro x hx
    calc
      |deriv (fun x => b (c.parameterChart.symm x)) x| ≤ 2 * (2 * Z) :=
        htransportChart.1 x (hintervalBall x hx)
      _ = 4 * Z := by ring
  · exact hchartHolderOn.continuousOn hα

end SteklovLean.Costa
