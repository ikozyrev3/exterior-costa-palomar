module

public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.Costa.ArticleRobinShiftedYWeak

@[expose] public section

/-! For a fixed physical hole, the weak shifted-energy solution map on the
article's actual `Y` carrier factors through its compact continuous reading.
The continuous-data solver is bounded by the flat-area `L²` estimate, so this
factorization proves compactness of the weak `Y → Energy` map. -/

noncomputable section
set_option maxHeartbeats 3000000
namespace SteklovLean.Costa

open MeasureTheory
open scoped NNReal BoundedContinuousFunction

/-- The fixed-hole weak equation for a continuous datum, with its actual
source carrier and flat-area measure explicit. -/
def costaArticlePhysicalHoleContinuousWeakPredicate
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0)
    (f : C(CostaPhysicalHoleCarrier ε, ℝ))
    (U : costaArticlePhysicalHoleEnergyCompletion
      hHM ε hε hεatlas hεnormal α) : Prop :=
  ∀ v : costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α,
    inner ℝ U
      (costaArticlePhysicalHoleEnergyCompletionEmbedding
        hHM ε hε hεatlas hεnormal α v) =
      ∫ q, f q * costaPhysicalHoleWeightedSourceValue hHM ε hε α v.toSource q ∂
        costaPhysicalHoleFlatAreaMeasure ε

/-- The unique shifted weak solution for continuous data on the actual
physical-hole carrier. -/
noncomputable def costaArticlePhysicalHoleContinuousWeakSolution
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0)
    (f : C(CostaPhysicalHoleCarrier ε, ℝ)) :
    costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α :=
  Classical.choose (ExistsUnique.exists
    (costaArticlePhysicalHoleEnergyCompletion_weakSolution_forcing_existsUnique
      hHM ε hε hεatlas hεnormal α f))

theorem costaArticlePhysicalHoleContinuousWeakSolution_spec
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0)
    (f : C(CostaPhysicalHoleCarrier ε, ℝ)) :
    costaArticlePhysicalHoleContinuousWeakPredicate
      hHM ε hε hεatlas hεnormal α f
      (costaArticlePhysicalHoleContinuousWeakSolution
        hHM ε hε hεatlas hεnormal α f) :=
  Classical.choose_spec (ExistsUnique.exists
    (costaArticlePhysicalHoleEnergyCompletion_weakSolution_forcing_existsUnique
      hHM ε hε hεatlas hεnormal α f))

theorem costaArticlePhysicalHoleContinuousForcing_integrable
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0)
    (f : C(CostaPhysicalHoleCarrier ε, ℝ))
    (v : costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α) :
    Integrable
      (fun q => f q * costaPhysicalHoleWeightedSourceValue
        hHM ε hε α v.toSource q) (costaPhysicalHoleFlatAreaMeasure ε) := by
  let val : C(CostaPhysicalHoleCarrier ε, ℝ) :=
    costaPhysicalHoleWeightedSourceValue hHM ε hε α v.toSource
  have hcont : Continuous (fun q => f q * val q) := f.continuous.mul val.continuous
  let : IsFiniteMeasure (costaPhysicalHoleFlatAreaMeasure ε) :=
    costaPhysicalHoleFlatAreaMeasure_isFinite ε
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The continuous-data weak solution is linear, by uniqueness of the exact
weak equation on the shifted energy completion. -/
noncomputable def costaArticlePhysicalHoleContinuousWeakSolutionLinear
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) :
    C(CostaPhysicalHoleCarrier ε, ℝ) →ₗ[ℝ]
      costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α where
  toFun := costaArticlePhysicalHoleContinuousWeakSolution
    hHM ε hε hεatlas hεnormal α
  map_add' := by
    intro f g
    let μ := costaPhysicalHoleFlatAreaMeasure ε
    have hsum : costaArticlePhysicalHoleContinuousWeakPredicate
        hHM ε hε hεatlas hεnormal α (f + g)
        (costaArticlePhysicalHoleContinuousWeakSolution
          hHM ε hε hεatlas hεnormal α f +
          costaArticlePhysicalHoleContinuousWeakSolution
            hHM ε hε hεatlas hεnormal α g) := by
      intro v
      have hF := costaArticlePhysicalHoleContinuousWeakSolution_spec
        hHM ε hε hεatlas hεnormal α f v
      have hG := costaArticlePhysicalHoleContinuousWeakSolution_spec
        hHM ε hε hεatlas hεnormal α g v
      have hFint := costaArticlePhysicalHoleContinuousForcing_integrable
        hHM ε hε hεatlas hεnormal α f v
      have hGint := costaArticlePhysicalHoleContinuousForcing_integrable
        hHM ε hε hεatlas hεnormal α g v
      rw [inner_add_left, hF, hG]
      calc
        _ = ∫ q, (f q * costaPhysicalHoleWeightedSourceValue
              hHM ε hε α v.toSource q +
            g q * costaPhysicalHoleWeightedSourceValue
              hHM ε hε α v.toSource q) ∂μ := by
          symm
          exact integral_add hFint hGint
        _ = ∫ q, (f + g) q * costaPhysicalHoleWeightedSourceValue
              hHM ε hε α v.toSource q ∂μ := by
          congr 1
          funext q
          simp only [ContinuousMap.add_apply]
          ring
    exact (ExistsUnique.unique
      (costaArticlePhysicalHoleEnergyCompletion_weakSolution_forcing_existsUnique
        hHM ε hε hεatlas hεnormal α (f + g))
      hsum
      (costaArticlePhysicalHoleContinuousWeakSolution_spec
        hHM ε hε hεatlas hεnormal α (f + g))).symm
  map_smul' := by
    intro c f
    let μ := costaPhysicalHoleFlatAreaMeasure ε
    have hsmul : costaArticlePhysicalHoleContinuousWeakPredicate
        hHM ε hε hεatlas hεnormal α (c • f)
        (c • costaArticlePhysicalHoleContinuousWeakSolution
          hHM ε hε hεatlas hεnormal α f) := by
      intro v
      have hF := costaArticlePhysicalHoleContinuousWeakSolution_spec
        hHM ε hε hεatlas hεnormal α f v
      have hFint := costaArticlePhysicalHoleContinuousForcing_integrable
        hHM ε hε hεatlas hεnormal α f v
      rw [inner_smul_left_eq_smul, hF]
      calc
        _ = ∫ q, c • (f q * costaPhysicalHoleWeightedSourceValue
              hHM ε hε α v.toSource q) ∂μ := by
          symm
          exact hFint.integral_smul c
        _ = ∫ q, (c • f) q * costaPhysicalHoleWeightedSourceValue
              hHM ε hε α v.toSource q ∂μ := by
          congr 1
          funext q
          simp only [ContinuousMap.smul_apply, smul_eq_mul]
          ring
    exact (ExistsUnique.unique
      (costaArticlePhysicalHoleEnergyCompletion_weakSolution_forcing_existsUnique
        hHM ε hε hεatlas hεnormal α (c • f))
      hsmul
      (costaArticlePhysicalHoleContinuousWeakSolution_spec
        hHM ε hε hεatlas hεnormal α (c • f))).symm

theorem costaArticlePhysicalHoleContinuousData_l2_sq_le_sup_sq_mul_mass
    (ε : ℝ) (f : C(CostaPhysicalHoleCarrier ε, ℝ)) :
    ∫ q, ‖f q‖ ^ (2 : ℝ) ∂costaPhysicalHoleFlatAreaMeasure ε ≤
      ‖f‖ ^ 2 * (costaPhysicalHoleFlatAreaMeasure ε).real Set.univ := by
  let μ := costaPhysicalHoleFlatAreaMeasure ε
  let m := μ.real Set.univ
  let : IsFiniteMeasure μ := costaPhysicalHoleFlatAreaMeasure_isFinite ε
  have hreadIntegrable : Integrable (fun q => ‖f q‖ ^ 2) μ :=
    (f.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hconstantIntegrable : Integrable (fun _ : CostaPhysicalHoleCarrier ε => ‖f‖ ^ 2) μ :=
    integrable_const _
  have hpoint : ∀ q : CostaPhysicalHoleCarrier ε, ‖f q‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    intro q
    have hq := ContinuousMap.norm_coe_le_norm f q
    nlinarith [norm_nonneg (f q), norm_nonneg f]
  calc
    ∫ q, ‖f q‖ ^ (2 : ℝ) ∂μ = ∫ q, ‖f q‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with q
      exact Real.rpow_natCast _ 2
    _ ≤ ∫ _q : CostaPhysicalHoleCarrier ε, ‖f‖ ^ 2 ∂μ :=
      integral_mono hreadIntegrable hconstantIntegrable hpoint
    _ = ‖f‖ ^ 2 * m := by
      rw [integral_const]
      simp [m, smul_eq_mul, mul_comm]

/-- The continuous-data weak solution has a uniform fixed-hole operator
bound, obtained from its exact flat-area `L²` estimate. -/
theorem costaArticlePhysicalHoleContinuousWeakSolutionLinear_norm_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0)
    (f : C(CostaPhysicalHoleCarrier ε, ℝ)) :
    ‖costaArticlePhysicalHoleContinuousWeakSolutionLinear
      hHM ε hε hεatlas hεnormal α f‖ ≤
      Real.sqrt ((costaPhysicalHoleFlatAreaMeasure ε).real Set.univ) * ‖f‖ := by
  let μ := costaPhysicalHoleFlatAreaMeasure ε
  let m := μ.real Set.univ
  have hm : 0 ≤ m := MeasureTheory.measureReal_nonneg
  obtain ⟨U, hU, _⟩ :=
    costaArticlePhysicalHoleEnergyCompletion_weakSolution_forcing_norm_le
      hHM ε hε hεatlas hεnormal α f
  have hEq : U = costaArticlePhysicalHoleContinuousWeakSolution
      hHM ε hε hεatlas hεnormal α f :=
    ExistsUnique.unique
      (costaArticlePhysicalHoleEnergyCompletion_weakSolution_forcing_existsUnique
        hHM ε hε hεatlas hεnormal α f)
      hU.1
      (costaArticlePhysicalHoleContinuousWeakSolution_spec
        hHM ε hε hεatlas hεnormal α f)
  have hL2 := costaArticlePhysicalHoleContinuousData_l2_sq_le_sup_sq_mul_mass ε f
  have hroot :
      Real.sqrt (∫ q, ‖f q‖ ^ (2 : ℝ) ∂μ) ≤ Real.sqrt m * ‖f‖ := by
    calc
      _ ≤ Real.sqrt (‖f‖ ^ 2 * m) := Real.sqrt_le_sqrt hL2
      _ = Real.sqrt m * ‖f‖ := by
        rw [Real.sqrt_mul (sq_nonneg ‖f‖), Real.sqrt_sq_eq_abs,
          abs_of_nonneg (norm_nonneg f)]
        ring
  change ‖costaArticlePhysicalHoleContinuousWeakSolution
      hHM ε hε hεatlas hεnormal α f‖ ≤ _
  rw [← hEq]
  exact hU.2.trans hroot

/-- Continuous linear extension of the fixed-hole continuous-data weak
solution map. -/
noncomputable def costaArticlePhysicalHoleContinuousWeakSolutionCLM
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) :
    C(CostaPhysicalHoleCarrier ε, ℝ) →L[ℝ]
      costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α :=
  LinearMap.mkContinuous
    (costaArticlePhysicalHoleContinuousWeakSolutionLinear
      hHM ε hε hεatlas hεnormal α)
    (Real.sqrt ((costaPhysicalHoleFlatAreaMeasure ε).real Set.univ))
    (fun f => costaArticlePhysicalHoleContinuousWeakSolutionLinear_norm_le
      hHM ε hε hεatlas hεnormal α f)

/-- Forgetting boundedness is a norm-nonincreasing map from bounded continuous
functions to continuous functions on this compact carrier. -/
noncomputable def costaPhysicalHoleBoundedToContinuousCLM
    (ε : ℝ) :
    (CostaPhysicalHoleCarrier ε →ᵇ ℝ) →L[ℝ]
      C(CostaPhysicalHoleCarrier ε, ℝ) := by
  let R := BoundedContinuousFunction.toContinuousMapLinearMap
    (CostaPhysicalHoleCarrier ε) ℝ ℝ
  refine LinearMap.mkContinuous R 1 ?_
  intro f
  calc
    ‖R f‖ ≤ ‖f‖ := (ContinuousMap.norm_le (R f) (norm_nonneg f)).2 fun q => by
      change ‖f q‖ ≤ ‖f‖
      exact BoundedContinuousFunction.norm_coe_le_norm f q
    _ = 1 * ‖f‖ := by ring


end SteklovLean.Costa
