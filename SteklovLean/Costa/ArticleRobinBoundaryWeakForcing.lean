module

public import SteklovLean.Costa.ArticleRobinShiftedEnergyTrace

@[expose] public section

/-! Continuous Robin boundary data define bounded functionals on the actual
shifted-energy source through the article's exact conformal coefficient and
boundary measure. Riesz representation then gives a unique weak energy
solution for each fixed sufficiently small hole. -/

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
set_option linter.style.haveILetI false
namespace SteklovLean.Costa

open MeasureTheory
open scoped NNReal

theorem costaArticlePhysicalHoleEnergyBoundaryForcing_integrable
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0)
    (g : C(CostaPhysicalHoleBoundary ε, ℝ))
    (u : costaArticlePhysicalHoleEnergySource
      hHM ε hε hεatlas hεnormal α) :
    Integrable
      (fun q => costaArticlePhysicalHoleShiftedRobinExponential
          hHM ε hε hεatlas q * g q *
        costaWeightedSourceBoundaryValue hHM ε hε α u.toSource q)
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas) := by
  let e := costaArticlePhysicalHoleShiftedRobinExponential hHM ε hε hεatlas
  let trace := costaWeightedSourceBoundaryValue hHM ε hε α u.toSource
  let μ := costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas
  letI := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  letI := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  letI := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  letI := costaBoundaryFlatContinuousRiemannianBundle hHM ε hε hεatlas
  have hc : Continuous (fun q => e q * g q * trace q) :=
    (e.continuous.mul g.continuous).mul trace.continuous
  let : IsFiniteMeasure μ :=
    costaPhysicalHoleBoundaryRiemannianMeasure_isFinite hHM ε hε hεatlas
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem costaArticlePhysicalHoleEnergyBoundaryTrace_add
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0)
    (u v : costaArticlePhysicalHoleEnergySource
      hHM ε hε hεatlas hεnormal α) :
    costaWeightedSourceBoundaryValue hHM ε hε α (u + v).toSource =
      costaWeightedSourceBoundaryValue hHM ε hε α u.toSource +
        costaWeightedSourceBoundaryValue hHM ε hε α v.toSource := by
  ext q
  change costaPhysicalHoleWeight hHM ε (costaPhysicalBoundaryToHole ε q) •
      (u + v).toSource.val.1 (costaPhysicalBoundaryToHole ε q) = _
  rw [show (u + v).toSource = u.toSource + v.toSource from rfl]
  rw [show (u.toSource + v.toSource).val.1 =
      u.toSource.val.1 + v.toSource.val.1 from rfl]
  simp [costaWeightedSourceBoundaryValue, localWeightedHolderScalarMultiplier_apply,
    smul_eq_mul]
  ring

theorem costaArticlePhysicalHoleEnergyBoundaryTrace_smul
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) (c : ℝ)
    (u : costaArticlePhysicalHoleEnergySource
      hHM ε hε hεatlas hεnormal α) :
    costaWeightedSourceBoundaryValue hHM ε hε α (c • u).toSource =
      c • costaWeightedSourceBoundaryValue hHM ε hε α u.toSource := by
  ext q
  change costaPhysicalHoleWeight hHM ε (costaPhysicalBoundaryToHole ε q) •
      (c • u).toSource.val.1 (costaPhysicalBoundaryToHole ε q) = _
  rw [show (c • u).toSource = c • u.toSource from rfl]
  rw [show (c • u.toSource).val.1 = c • u.toSource.val.1 from rfl]
  simp [costaWeightedSourceBoundaryValue, localWeightedHolderScalarMultiplier_apply,
    smul_eq_mul]
  ring

/-- The variational boundary forcing pairs the flat conormal datum
`exp(phi) * g` with the actual weighted source trace and integrates against the
canonical `tilde g` boundary measure. This definition does not contain the identification with the classical Green formula. -/
noncomputable def costaArticlePhysicalHoleBoundaryForcing
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (m : ℝ) (hm : 0 < m)
    (hfactor : ∀ q : CostaPhysicalHoleBoundary ε,
      m ≤ Real.exp (costaConformalLogFactor
        (costaPhysicalBoundaryToRegular hHM ε hεatlas q)))
    (α : ℝ≥0)
    (g : C(CostaPhysicalHoleBoundary ε, ℝ)) :
    costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α →L[ℝ] ℝ := by
  letI := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  letI := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  letI := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  letI := costaBoundaryFlatContinuousRiemannianBundle hHM ε hε hεatlas
  let μ := costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas
  let e := costaArticlePhysicalHoleShiftedRobinExponential hHM ε hε hεatlas
  let A := ‖e‖ * ‖g‖
  let mass := μ.real Set.univ
  let Ctrace := ε / m
  let K := A * Real.sqrt mass * Real.sqrt Ctrace
  let F : costaArticlePhysicalHoleEnergySource
      hHM ε hε hεatlas hεnormal α →ₗ[ℝ] ℝ := {
    toFun := fun u => ∫ q, e q * g q *
      costaWeightedSourceBoundaryValue hHM ε hε α u.toSource q ∂μ
    map_add' := by
      intro u v
      have hu := costaArticlePhysicalHoleEnergyBoundaryForcing_integrable
        hHM ε hε hεatlas hεnormal α g u
      have hv := costaArticlePhysicalHoleEnergyBoundaryForcing_integrable
        hHM ε hε hεatlas hεnormal α g v
      rw [costaArticlePhysicalHoleEnergyBoundaryTrace_add
        hHM ε hε hεatlas hεnormal α u v]
      change ∫ q, e q * g q *
          (costaWeightedSourceBoundaryValue hHM ε hε α u.toSource q +
            costaWeightedSourceBoundaryValue hHM ε hε α v.toSource q) ∂μ = _
      calc
        _ = ∫ q, (e q * g q *
              costaWeightedSourceBoundaryValue hHM ε hε α u.toSource q +
            e q * g q *
              costaWeightedSourceBoundaryValue hHM ε hε α v.toSource q) ∂μ := by
          congr 1
          funext q
          ring
        _ = _ := integral_add hu hv
    map_smul' := by
      intro c u
      have hu := costaArticlePhysicalHoleEnergyBoundaryForcing_integrable
        hHM ε hε hεatlas hεnormal α g u
      rw [costaArticlePhysicalHoleEnergyBoundaryTrace_smul
        hHM ε hε hεatlas hεnormal α c u]
      change ∫ q, e q * g q *
          (c • costaWeightedSourceBoundaryValue hHM ε hε α u.toSource q) ∂μ = _
      calc
        _ = ∫ q, c • (e q * g q *
              costaWeightedSourceBoundaryValue hHM ε hε α u.toSource q) ∂μ := by
          congr 1
          funext q
          simp only [smul_eq_mul]
          ring
        _ = c • ∫ q, e q * g q *
              costaWeightedSourceBoundaryValue hHM ε hε α u.toSource q ∂μ :=
          hu.integral_smul c
  }
  have hA : 0 ≤ A := by positivity
  have hmass : 0 ≤ mass := MeasureTheory.measureReal_nonneg
  have hCtrace : 0 ≤ Ctrace := div_nonneg hε.le hm.le
  have hK : 0 ≤ K := by positivity
  refine F.mkContinuous K ?_
  intro u
  let trace := costaWeightedSourceBoundaryValue hHM ε hε α u.toSource
  let datum := e * g
  have hdatum : ∀ q : CostaPhysicalHoleBoundary ε, ‖datum q‖ ≤ A := by
    intro q
    have he : ‖e q‖ ≤ ‖e‖ := e.norm_coe_le_norm q
    have hg : ‖g q‖ ≤ ‖g‖ := g.norm_coe_le_norm q
    calc
      ‖datum q‖ = ‖e q‖ * ‖g q‖ := norm_mul _ _
      _ ≤ A := by
        dsimp [A]
        exact mul_le_mul he hg (norm_nonneg (g q)) (norm_nonneg e)
  let : IsFiniteMeasure μ :=
    costaPhysicalHoleBoundaryRiemannianMeasure_isFinite hHM ε hε hεatlas
  have hdatumIntegrable : Integrable (fun q => ‖datum q‖ ^ 2) μ :=
    (datum.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hconstantIntegrable :
      Integrable (fun _ : CostaPhysicalHoleBoundary ε => A ^ 2) μ := integrable_const _
  have hdatumPoint : ∀ q : CostaPhysicalHoleBoundary ε, ‖datum q‖ ^ 2 ≤ A ^ 2 := by
    intro q
    nlinarith [hdatum q, norm_nonneg (datum q)]
  have hdatumSq : ∫ q, ‖datum q‖ ^ 2 ∂μ ≤ A ^ 2 * mass := by
    calc
      ∫ q, ‖datum q‖ ^ 2 ∂μ ≤ ∫ _q : CostaPhysicalHoleBoundary ε, A ^ 2 ∂μ :=
        integral_mono hdatumIntegrable hconstantIntegrable hdatumPoint
      _ = A ^ 2 * mass := by
        rw [integral_const]
        simp [mass, smul_eq_mul, mul_comm]
  have htraceSq :
      ∫ q, ‖trace q‖ ^ 2 ∂μ ≤ Ctrace * ‖u‖ ^ 2 := by
    have htraceBound :=
      costaArticlePhysicalHoleEnergySource_boundary_trace_l2_le_of_coefficient_lower_bound
        hHM ε hε hεatlas hεnormal α m hm hfactor u
    have htraceCoeff : 0 < ε⁻¹ * m := mul_pos (inv_pos.mpr hε) hm
    have hdiv :
        ∫ q, ‖trace q‖ ^ 2 ∂μ ≤ ‖u‖ ^ 2 / (ε⁻¹ * m) := by
      rw [le_div_iff₀ htraceCoeff]
      simpa [trace, μ, Real.norm_eq_abs, sq_abs, mul_comm] using htraceBound
    calc
      _ ≤ ‖u‖ ^ 2 / (ε⁻¹ * m) := hdiv
      _ = Ctrace * ‖u‖ ^ 2 := by
        dsimp [Ctrace]
        field_simp [ne_of_gt hε, ne_of_gt hm]
  have hdatumMem : MemLp (fun q : CostaPhysicalHoleBoundary ε => datum q)
      (ENNReal.ofReal (2 : ℝ)) μ :=
    MemLp.of_bound datum.continuous.aestronglyMeasurable A
      (Filter.Eventually.of_forall hdatum)
  have htraceMem : MemLp (fun q : CostaPhysicalHoleBoundary ε => trace q)
      (ENNReal.ofReal (2 : ℝ)) μ :=
    MemLp.of_bound trace.continuous.aestronglyMeasurable ‖trace‖
      (Filter.Eventually.of_forall fun q => trace.norm_coe_le_norm q)
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    change Real.HolderTriple 2 2 1
    exact ⟨by norm_num, by norm_num, by norm_num⟩
  have hCS := integral_mul_norm_le_Lp_mul_Lq hpq hdatumMem htraceMem
  have hCS' :
      ∫ q, ‖datum q‖ * ‖trace q‖ ∂μ ≤
        Real.sqrt (∫ q, ‖datum q‖ ^ (2 : ℝ) ∂μ) *
          Real.sqrt (∫ q, ‖trace q‖ ^ (2 : ℝ) ∂μ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    exact hCS
  have hdatumSqReal : ∫ q, ‖datum q‖ ^ (2 : ℝ) ∂μ ≤ A ^ 2 * mass := by
    calc
      ∫ q, ‖datum q‖ ^ (2 : ℝ) ∂μ = ∫ q, ‖datum q‖ ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with q
        exact Real.rpow_natCast _ 2
      _ ≤ A ^ 2 * mass := hdatumSq
  have htraceSqReal : ∫ q, ‖trace q‖ ^ (2 : ℝ) ∂μ ≤ Ctrace * ‖u‖ ^ 2 := by
    calc
      ∫ q, ‖trace q‖ ^ (2 : ℝ) ∂μ = ∫ q, ‖trace q‖ ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with q
        exact Real.rpow_natCast _ 2
      _ ≤ Ctrace * ‖u‖ ^ 2 := htraceSq
  have hdatumRootReal :
      Real.sqrt (∫ q, ‖datum q‖ ^ (2 : ℝ) ∂μ) ≤ A * Real.sqrt mass := by
    calc
      _ ≤ Real.sqrt (A ^ 2 * mass) := Real.sqrt_le_sqrt hdatumSqReal
      _ = A * Real.sqrt mass := by
        rw [Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq_eq_abs, abs_of_nonneg hA]
  have htraceRootReal :
      Real.sqrt (∫ q, ‖trace q‖ ^ (2 : ℝ) ∂μ) ≤ Real.sqrt Ctrace * ‖u‖ := by
    calc
      _ ≤ Real.sqrt (Ctrace * ‖u‖ ^ 2) := Real.sqrt_le_sqrt htraceSqReal
      _ = Real.sqrt Ctrace * ‖u‖ := by
        rw [show Ctrace * ‖u‖ ^ 2 = ‖u‖ ^ 2 * Ctrace by ring,
          Real.sqrt_mul (sq_nonneg ‖u‖), Real.sqrt_sq_eq_abs,
          abs_of_nonneg (norm_nonneg u)]
        exact mul_comm _ _
  have hCSbound :
      ∫ q, ‖datum q‖ * ‖trace q‖ ∂μ ≤ K * ‖u‖ := by
    calc
      _ ≤ Real.sqrt (∫ q, ‖datum q‖ ^ (2 : ℝ) ∂μ) *
            Real.sqrt (∫ q, ‖trace q‖ ^ (2 : ℝ) ∂μ) := hCS'
      _ ≤ (A * Real.sqrt mass) * (Real.sqrt Ctrace * ‖u‖) :=
        mul_le_mul hdatumRootReal htraceRootReal (by positivity) (by positivity)
      _ = K * ‖u‖ := by dsimp [K]; ring
  calc
    ‖F u‖ = ‖∫ q, e q * g q * trace q ∂μ‖ := rfl
    _ ≤ ∫ q, ‖e q * g q * trace q‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ q, ‖datum q‖ * ‖trace q‖ ∂μ := by
      congr 1
      funext q
      simp [datum, norm_mul, mul_left_comm, mul_comm]
    _ ≤ K * ‖u‖ := hCSbound


end SteklovLean.Costa
