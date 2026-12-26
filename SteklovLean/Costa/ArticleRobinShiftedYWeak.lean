module

public import SteklovLean.Costa.ArticleRobinShiftedRiesz

@[expose] public section

/-! Every fixed-hole article `Y` datum defines a bounded weak source for the
actual shifted Robin energy. The estimate is the L² Cauchy--Schwarz inequality
and the already established coercive control of the physical-hole H¹ energy. -/

noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option linter.style.haveILetI false
namespace SteklovLean.Costa

open MeasureTheory
open scoped NNReal

theorem costaArticlePhysicalHoleEnergy_value_sq_integral_le_norm_sq
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0)
    (u : costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α) :
    ∫ q, (costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource q) ^ 2 ∂
        costaPhysicalHoleFlatAreaMeasure ε ≤ ‖u‖ ^ 2 := by
  let μ := costaPhysicalHoleFlatAreaMeasure ε
  let val := costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource
  let grad := u.toSource.val.2.1
  let den := costaArticlePhysicalHoleH1Density hHM ε hε α u.toSource
  let : IsFiniteMeasure μ := costaPhysicalHoleFlatAreaMeasure_isFinite ε
  have hval : Continuous val := by
    exact costaPhysicalHoleWeightedSourceValue_continuous hHM ε hε α u.toSource
  have hgrad : Continuous (fun q : CostaPhysicalHoleCarrier ε => ‖grad q‖) :=
    grad.continuous.norm
  have hden : Continuous den := by
    change Continuous (fun q => ‖grad q‖ ^ 2 + (val q) ^ 2)
    exact (hgrad.pow 2).add (hval.pow 2)
  have hvalInt : Integrable (fun q : CostaPhysicalHoleCarrier ε => (val q) ^ 2) μ := by
    exact (hval.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdenInt : Integrable den μ :=
    hden.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpoint : ∀ q : CostaPhysicalHoleCarrier ε, (val q) ^ 2 ≤ den q := by
    intro q
    change (val q) ^ 2 ≤ ‖grad q‖ ^ 2 + (val q) ^ 2
    nlinarith [sq_nonneg (‖grad q‖)]
  have hH1 : ∫ q, (val q) ^ 2 ∂μ ≤
      costaArticlePhysicalHoleH1Energy hHM ε hε α u.toSource := by
    change ∫ q, (val q) ^ 2 ∂μ ≤ ∫ q, den q ∂μ
    exact integral_mono hvalInt hdenInt hpoint
  have henergy : costaArticlePhysicalHoleH1Energy hHM ε hε α u.toSource ≤
      costaArticlePhysicalHoleShiftedBilinForm hHM ε hε hεatlas α
        u.toSource u.toSource :=
    costaArticlePhysicalHoleShiftedBilinForm_controls_h1
      hHM ε hε hεatlas α u.toSource
  have hnorm : costaArticlePhysicalHoleShiftedBilinForm hHM ε hε hεatlas α
      u.toSource u.toSource = ‖u‖ ^ 2 := by
    change costaArticlePhysicalHoleEnergyInner hHM ε hε hεatlas hεnormal α u u = _
    exact real_inner_self_eq_norm_sq u
  calc
    ∫ q, (costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource q) ^ 2 ∂
        costaPhysicalHoleFlatAreaMeasure ε = ∫ q, (val q) ^ 2 ∂μ := by rfl
    _ ≤ costaArticlePhysicalHoleH1Energy hHM ε hε α u.toSource := hH1
    _ ≤ costaArticlePhysicalHoleShiftedBilinForm hHM ε hε hεatlas α
        u.toSource u.toSource := henergy
    _ = ‖u‖ ^ 2 := hnorm

theorem costaArticlePhysicalHoleEnergyForcing_integrable
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0)
    (f : C(CostaPhysicalHoleCarrier ε, ℝ))
    (u : costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α) :
    Integrable
      (fun q => f q * costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource q)
      (costaPhysicalHoleFlatAreaMeasure ε) := by
  let hval : C(CostaPhysicalHoleCarrier ε, ℝ) :=
    costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource
  have hc : Continuous (fun q => f q * hval q) := f.continuous.mul hval.continuous
  let : IsFiniteMeasure (costaPhysicalHoleFlatAreaMeasure ε) :=
    costaPhysicalHoleFlatAreaMeasure_isFinite ε
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem costaArticlePhysicalHoleEnergySource_toSource_add
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0)
    (u v : costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α) :
    (u + v).toSource = u.toSource + v.toSource := rfl

theorem costaArticlePhysicalHoleEnergySource_toSource_smul
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) (c : ℝ)
    (u : costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α) :
    (c • u).toSource = c • u.toSource := rfl

theorem costaArticlePhysicalHoleEnergyForcingValue_add
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u v : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaPhysicalHoleWeightedSourceValue hHM ε hε α (u + v) =
      costaPhysicalHoleWeightedSourceValue hHM ε hε α u +
        costaPhysicalHoleWeightedSourceValue hHM ε hε α v := by
  ext q
  simp only [costaPhysicalHoleWeightedSourceValue_apply, ContinuousMap.add_apply]
  change costaPhysicalHoleWeight hHM ε q * (u.val.1 + v.val.1) q = _
  simp only [ContinuousMap.add_apply]
  ring

theorem costaArticlePhysicalHoleEnergyForcingValue_smul
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) (c : ℝ)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaPhysicalHoleWeightedSourceValue hHM ε hε α (c • u) =
      c • costaPhysicalHoleWeightedSourceValue hHM ε hε α u := by
  ext q
  change costaPhysicalHoleWeight hHM ε q * (c • u.val.1) q =
    c • (costaPhysicalHoleWeight hHM ε q * u.val.1 q)
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  ring

/-- The actual flat-area forcing from a continuous datum is continuous on the
form-generated energy source. Its operator norm is bounded by the L² norm of
the datum; no fixed-epsilon comparison with the inherited Hölder norm is used. -/
noncomputable def costaArticlePhysicalHoleEnergyForcing
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0)
    (f : C(CostaPhysicalHoleCarrier ε, ℝ)) :
    costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α →L[ℝ] ℝ := by
  let μ := costaPhysicalHoleFlatAreaMeasure ε
  let F : costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α →ₗ[ℝ] ℝ := {
    toFun := fun u => ∫ q, f q *
      costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource q ∂μ
    map_add' := by
      intro u v
      have hu := costaArticlePhysicalHoleEnergyForcing_integrable
        hHM ε hε hεatlas hεnormal α f u
      have hv := costaArticlePhysicalHoleEnergyForcing_integrable
        hHM ε hε hεatlas hεnormal α f v
      rw [costaArticlePhysicalHoleEnergySource_toSource_add,
        costaArticlePhysicalHoleEnergyForcingValue_add]
      change ∫ q, f q *
          (costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource q +
            costaPhysicalHoleWeightedSourceValue hHM ε hε α v.toSource q) ∂μ = _
      calc
        _ = ∫ q, (f q * costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource q +
            f q * costaPhysicalHoleWeightedSourceValue hHM ε hε α v.toSource q) ∂μ := by
              congr 1
              funext q
              ring
        _ = _ := integral_add hu hv
    map_smul' := by
      intro c u
      have hu := costaArticlePhysicalHoleEnergyForcing_integrable
        hHM ε hε hεatlas hεnormal α f u
      rw [costaArticlePhysicalHoleEnergySource_toSource_smul,
        costaArticlePhysicalHoleEnergyForcingValue_smul]
      change ∫ q, f q * (c *
        costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource q) ∂μ = _
      calc
        _ = ∫ q, c • (f q *
            costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource q) ∂μ := by
              congr 1
              funext q
              simp only [smul_eq_mul]
              ring
        _ = c • ∫ q, f q *
            costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource q ∂μ :=
              integral_smul _ _
  }
  let K := Real.sqrt (∫ q, ‖f q‖ ^ (2 : ℝ) ∂μ)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  refine F.mkContinuous K ?_
  intro u
  let val := costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource
  have hval := costaPhysicalHoleWeightedSourceValue_continuous hHM ε hε α u.toSource
  letI : IsFiniteMeasure μ := costaPhysicalHoleFlatAreaMeasure_isFinite ε
  have hfMem : MemLp (fun q : CostaPhysicalHoleCarrier ε => f q)
      (ENNReal.ofReal (2 : ℝ)) μ :=
    MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (Filter.Eventually.of_forall fun q => f.norm_coe_le_norm q)
  have hvalMem : MemLp (fun q : CostaPhysicalHoleCarrier ε => val q)
      (ENNReal.ofReal (2 : ℝ)) μ :=
    MemLp.of_bound hval.aestronglyMeasurable ‖val‖
      (Filter.Eventually.of_forall fun q => val.norm_coe_le_norm q)
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    change Real.HolderTriple 2 2 1
    exact ⟨by norm_num, by norm_num, by norm_num⟩
  have hCS := integral_mul_norm_le_Lp_mul_Lq hpq hfMem hvalMem
  have hCS' : ∫ q, ‖f q‖ * ‖val q‖ ∂μ ≤
      K * Real.sqrt (∫ q, ‖val q‖ ^ (2 : ℝ) ∂μ) := by
    change ∫ q, ‖f q‖ * ‖val q‖ ∂μ ≤
      Real.sqrt (∫ q, ‖f q‖ ^ (2 : ℝ) ∂μ) *
        Real.sqrt (∫ q, ‖val q‖ ^ (2 : ℝ) ∂μ)
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    exact hCS
  have hvalEnergy := costaArticlePhysicalHoleEnergy_value_sq_integral_le_norm_sq
    hHM ε hε hεatlas hεnormal α u
  have hvalNormEnergy : ∫ q, ‖val q‖ ^ (2 : ℝ) ∂μ ≤ ‖u‖ ^ 2 := by
    calc
      ∫ q, ‖val q‖ ^ (2 : ℝ) ∂μ =
          ∫ q, (costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource q) ^ 2 ∂μ := by
            apply integral_congr_ae
            filter_upwards [] with q
            calc
              ‖val q‖ ^ (2 : ℝ) = ‖val q‖ ^ (2 : ℕ) := Real.rpow_natCast _ _
              _ = (costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource q) ^ 2 := by
                rw [Real.norm_eq_abs, sq_abs]
      _ ≤ ‖u‖ ^ 2 := hvalEnergy
  have hroot : Real.sqrt (∫ q, ‖val q‖ ^ (2 : ℝ) ∂μ) ≤ ‖u‖ := by
    calc
      _ ≤ Real.sqrt (‖u‖ ^ 2) := Real.sqrt_le_sqrt hvalNormEnergy
      _ = ‖u‖ := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  calc
    ‖F u‖ = ‖∫ q, f q * val q ∂μ‖ := by rfl
    _ ≤ ∫ q, ‖f q * val q‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ q, ‖f q‖ * ‖val q‖ ∂μ := by
      congr 1
      funext q
      exact norm_mul _ _
    _ ≤ K * Real.sqrt (∫ q, ‖val q‖ ^ 2 ∂μ) := hCS'
    _ ≤ K * ‖u‖ := mul_le_mul_of_nonneg_left hroot hK

/-- Every continuous datum on the actual fixed-hole carrier, and hence every
article weighted-Hölder `Y` datum, has a unique weak solution for the shifted
Costa form. The right-hand side is its exact flat-area pairing with the actual
weighted source value. -/
theorem costaArticlePhysicalHoleEnergyCompletion_weakSolution_forcing_existsUnique
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0)
    (f : C(CostaPhysicalHoleCarrier ε, ℝ)) :
    ∃! U : costaArticlePhysicalHoleEnergyCompletion
        hHM ε hε hεatlas hεnormal α,
      ∀ v : costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α,
        inner ℝ U
          (costaArticlePhysicalHoleEnergyCompletionEmbedding
            hHM ε hε hεatlas hεnormal α v) =
          ∫ q, f q * costaPhysicalHoleWeightedSourceValue hHM ε hε α v.toSource q ∂
            costaPhysicalHoleFlatAreaMeasure ε := by
  obtain ⟨U, hU, hUuniq⟩ :=
    costaArticlePhysicalHoleEnergyCompletion_weakSolution_existsUnique
      hHM ε hε hεatlas hεnormal α
      (costaArticlePhysicalHoleEnergyForcing hHM ε hε hεatlas hεnormal α f)
  refine ⟨U, ?_, ?_⟩
  · intro v
    simpa [costaArticlePhysicalHoleEnergyForcing] using hU v
  · intro V hV
    apply hUuniq V
    intro v
    simpa [costaArticlePhysicalHoleEnergyForcing] using hV v


theorem costaArticlePhysicalHoleCompletion_fromCompletion_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (K : ℝ) (hK : 0 ≤ K) (hL : ‖L‖ ≤ K) :
    ‖L.fromCompletion‖ ≤ K := by
  apply ContinuousLinearMap.opNorm_le_bound L.fromCompletion hK
  intro x
  refine UniformSpace.Completion.induction_on x ?_ ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · intro y
    rw [ContinuousLinearMap.fromCompletion_apply_coe]
    calc
      ‖L y‖ ≤ ‖L‖ * ‖y‖ := L.le_opNorm y
      _ ≤ K * ‖y‖ := by gcongr
      _ = K * ‖(y : UniformSpace.Completion E)‖ := by
        simp [UniformSpace.Completion.norm_coe]

theorem costaArticlePhysicalHoleEnergyForcing_norm_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) (f : C(CostaPhysicalHoleCarrier ε, ℝ)) :
    ‖costaArticlePhysicalHoleEnergyForcing
      hHM ε hε hεatlas hεnormal α f‖ ≤
        Real.sqrt (∫ q, ‖f q‖ ^ (2 : ℝ) ∂costaPhysicalHoleFlatAreaMeasure ε) := by
  unfold costaArticlePhysicalHoleEnergyForcing
  exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- The fixed-hole weak solution for a continuous datum has energy norm at
most the datum's flat-area `L²` norm. This is the norm-preserving Riesz
representation estimate on the actual shifted-energy completion; it does
not assert regularity back into the article's classical `X` carrier. -/
theorem costaArticlePhysicalHoleEnergyCompletion_weakSolution_forcing_norm_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0)
    (f : C(CostaPhysicalHoleCarrier ε, ℝ)) :
    ∃! U : costaArticlePhysicalHoleEnergyCompletion
        hHM ε hε hεatlas hεnormal α,
      (∀ v : costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α,
        inner ℝ U
          (costaArticlePhysicalHoleEnergyCompletionEmbedding
            hHM ε hε hεatlas hεnormal α v) =
          ∫ q, f q * costaPhysicalHoleWeightedSourceValue hHM ε hε α v.toSource q ∂
            costaPhysicalHoleFlatAreaMeasure ε) ∧
      ‖U‖ ≤ Real.sqrt
        (∫ q, ‖f q‖ ^ (2 : ℝ) ∂costaPhysicalHoleFlatAreaMeasure ε) := by
  let L := costaArticlePhysicalHoleEnergyForcing hHM ε hε hεatlas hεnormal α f
  let K := Real.sqrt
    (∫ q, ‖f q‖ ^ (2 : ℝ) ∂costaPhysicalHoleFlatAreaMeasure ε)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hL : ‖L‖ ≤ K := by
    exact costaArticlePhysicalHoleEnergyForcing_norm_le
      hHM ε hε hεatlas hεnormal α f
  let Lc := L.fromCompletion
  let U := (InnerProductSpace.toDual ℝ
    (costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α)).symm Lc
  have hLc : ‖Lc‖ ≤ K := by
    exact costaArticlePhysicalHoleCompletion_fromCompletion_norm_le L K hK hL
  have hUnorm : ‖U‖ ≤ K := by
    calc
      ‖U‖ = ‖Lc‖ := (InnerProductSpace.toDual ℝ
        (costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α)).symm.norm_map Lc
      _ ≤ K := hLc
  obtain ⟨U₀, hU₀, hU₀_unique⟩ :=
    costaArticlePhysicalHoleEnergyCompletion_weakSolution_forcing_existsUnique
      hHM ε hε hεatlas hεnormal α f
  have hU : ∀ v : costaArticlePhysicalHoleEnergySource
      hHM ε hε hεatlas hεnormal α,
      inner ℝ U
        (costaArticlePhysicalHoleEnergyCompletionEmbedding
          hHM ε hε hεatlas hεnormal α v) = L v := by
    intro v
    rw [InnerProductSpace.toDual_symm_apply]
    change Lc (costaArticlePhysicalHoleEnergyCompletionEmbedding
      hHM ε hε hεatlas hεnormal α v) = L v
    exact ContinuousLinearMap.fromCompletion_apply_coe L v
  have hEq : U = U₀ := hU₀_unique U hU
  refine ⟨U₀, ⟨hU₀, ?_⟩, ?_⟩
  · rw [← hEq]
    simpa [K] using hUnorm
  · intro V hV
    exact hU₀_unique V hV.1


end SteklovLean.Costa
