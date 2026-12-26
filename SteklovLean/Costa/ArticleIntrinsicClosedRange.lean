module

public import SteklovLean.Costa.ArticleUniformEstimate
public import SteklovLean.Costa.ArticleUniformSequenceExtraction
public import SteklovLean.Costa.EquivariantWeightedHoleRestrictions
public import SteklovLean.Costa.WeightedRobinArticleNorm

@[expose] public section

/-! The Robin range can be measured intrinsically by its actual boundary
value and arclength derivative, without selecting a finite boundary-chart
cover. This gives a small-hole lower bound in a fixed article-scale product
norm, which is the quantitative input needed before any Fredholm argument. -/

noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Costa

open Manifold Bundle
open scoped Topology NNReal ContDiff Manifold Bundle

attribute [local instance] boundaryHessianCovectorNormedAddCommGroup
  boundaryHessianCovectorNormedSpace boundaryHessianTensorNormedAddCommGroup
  boundaryHessianTensorNormedSpace weightedRobinSourceNormedAddCommGroup
  weightedRobinSourceNormedSpace weightedRobinSourceCompleteSpace
  weightedHoleTargetNormedAddCommGroup weightedHoleTargetNormedSpace
  weightedHoleTargetCompleteSpace

/-- The intrinsic Robin data carrier keeps the actual continuous boundary
value and the actual Holder graph of its arclength derivative. The second
factor is scaled by the physical hole radius, as in the article's `Z` norm. -/
abbrev CostaIntrinsicRobinData (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) :=
  C(CostaPhysicalHoleBoundary ε, ℝ) ×
    CompactHolderSpace (X := CostaPhysicalHoleBoundary ε) (F := ℝ) α

/-- The Holder graph of the actual arclength derivative of the Robin trace. -/
noncomputable def costaArticleIntrinsicRobinDerivativeData
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεop : ε < costaWeightedRobinOperatorRadius hHM) (α : ℝ≥0)
    (hα : α ≤ 1) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    CompactHolderSpace (X := CostaPhysicalHoleBoundary ε) (F := ℝ) α := by
  let hεnormal := hεop.trans_le (costaWeightedRobinOperatorRadius_le hHM)
  let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let f := costaWeightedSourceBoundaryRobinContinuousOperator
    hHM ε hε hεnormal α u
  let hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f :=
    (costaWeightedRobinOperator_function_class hHM ε hε hεop α hα u).1
  let d := costaBoundaryArclengthDerivativeCMap hHM ε hε hεnormal f hf
  have hd : MemHolder α d :=
    (costaWeightedRobinOperator_function_class hHM ε hε hεop α hα u).2
  exact compactHolderOfMemHolder α d hd

lemma costaArticleIntrinsicRobinDerivativeData_add
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεop : ε < costaWeightedRobinOperatorRadius hHM) (α : ℝ≥0)
    (hα : α ≤ 1) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaArticleIntrinsicRobinDerivativeData hHM ε hε hεop α hα (u + v) =
      costaArticleIntrinsicRobinDerivativeData hHM ε hε hεop α hα u +
        costaArticleIntrinsicRobinDerivativeData hHM ε hε hεop α hα v := by
  apply compactHolderToContinuous_injective α
  apply ContinuousMap.ext
  intro q
  let hεnormal := hεop.trans_le (costaWeightedRobinOperatorRadius_le hHM)
  let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let R := costaWeightedSourceBoundaryRobinContinuousOperator
    hHM ε hε hεnormal α
  have huRead := (costaWeightedRobinOperator_function_class hHM ε hε
    hεop α hα u).1
  have hvRead := (costaWeightedRobinOperator_function_class hHM ε hε
    hεop α hα v).1
  have huEq : R u = costaWeightedSourceBoundaryRobinReading hHM ε hε
      hεatlas α u := by
    ext q
    exact costaWeightedRobinContinuousOperator_is_article_reading
      hHM ε hε hεnormal α u q
  have hvEq : R v = costaWeightedSourceBoundaryRobinReading hHM ε hε
      hεatlas α v := by
    ext q
    exact costaWeightedRobinContinuousOperator_is_article_reading
      hHM ε hε hεnormal α v q
  have hu : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (R u) := by
    rw [huEq]
    exact huRead
  have hv : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (R v) := by
    rw [hvEq]
    exact hvRead
  change costaBoundaryArclengthDerivative hHM ε hε hεnormal
      (R (u + v)) q =
    costaBoundaryArclengthDerivative hHM ε hε hεnormal (R u) q +
      costaBoundaryArclengthDerivative hHM ε hε hεnormal (R v) q
  rw [R.map_add]
  exact scalarFieldDerivative_add_rule
    (costaBoundaryCanonicalTangent hHM ε hε hεnormal)
    (R u) (R v) q
    (hu.mdifferentiableAt (by norm_num))
    (hv.mdifferentiableAt (by norm_num))

lemma costaArticleIntrinsicRobinDerivativeData_smul
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεop : ε < costaWeightedRobinOperatorRadius hHM) (α : ℝ≥0)
    (hα : α ≤ 1) (a : ℝ) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaArticleIntrinsicRobinDerivativeData hHM ε hε hεop α hα (a • u) =
      a • costaArticleIntrinsicRobinDerivativeData hHM ε hε hεop α hα u := by
  apply compactHolderToContinuous_injective α
  apply ContinuousMap.ext
  intro q
  let hεnormal := hεop.trans_le (costaWeightedRobinOperatorRadius_le hHM)
  let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let R := costaWeightedSourceBoundaryRobinContinuousOperator
    hHM ε hε hεnormal α
  have huRead := (costaWeightedRobinOperator_function_class hHM ε hε
    hεop α hα u).1
  have huEq : R u = costaWeightedSourceBoundaryRobinReading hHM ε hε
      hεatlas α u := by
    ext q
    exact costaWeightedRobinContinuousOperator_is_article_reading
      hHM ε hε hεnormal α u q
  have hu : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (R u) := by
    rw [huEq]
    exact huRead
  change costaBoundaryArclengthDerivative hHM ε hε hεnormal
      (R (a • u)) q = a *
        costaBoundaryArclengthDerivative hHM ε hε hεnormal (R u) q
  rw [R.map_smul]
  exact scalarFieldDerivative_const_mul_rule
    (costaBoundaryCanonicalTangent hHM ε hε hεnormal) a (R u) q
    (hu.mdifferentiableAt (by norm_num))

/-- The actual Robin value and scaled Holder derivative of that same value.
The boundary carrier and its canonical arclength derivative are retained. -/
noncomputable def costaArticleIntrinsicRobinDataValue
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεop : ε < costaWeightedRobinOperatorRadius hHM) (α : ℝ≥0)
    (hα : α ≤ 1) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    CostaIntrinsicRobinData hHM ε hε α := by
  let hεnormal := hεop.trans_le (costaWeightedRobinOperatorRadius_le hHM)
  let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let f := costaWeightedSourceBoundaryRobinContinuousOperator
    hHM ε hε hεnormal α u
  exact (f, (ε : ℝ) • costaArticleIntrinsicRobinDerivativeData
    hHM ε hε hεop α hα u)


/-- The intrinsic Robin data map is a genuine continuous linear map. Its
operator bound may depend on the fixed hole, while its scaled norm is exactly
the article's intrinsic boundary scale. -/
noncomputable def costaArticleIntrinsicRobinDataMap
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεop : ε < costaWeightedRobinOperatorRadius hHM) (α : ℝ≥0)
    (hα : α ≤ 1) :
    CostaPhysicalHoleWeightedSource hHM ε hε α →L[ℝ]
      CostaIntrinsicRobinData hHM ε hε α := by
  let hεnormal := hεop.trans_le (costaWeightedRobinOperatorRadius_le hHM)
  let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  letI : RiemannianBundle (fun p : CostaPhysicalHoleBoundary ε =>
      TangentSpace 𝓘(ℝ, ℝ) p) :=
    costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  let R := costaWeightedSourceBoundaryRobinContinuousOperator
    hHM ε hε hεnormal α
  let L : CostaPhysicalHoleWeightedSource hHM ε hε α →ₗ[ℝ]
      CostaIntrinsicRobinData hHM ε hε α := {
    toFun := costaArticleIntrinsicRobinDataValue hHM ε hε hεop α hα
    map_add' := by
      intro u v
      apply Prod.ext
      · exact R.map_add u v
      · change (ε : ℝ) • costaArticleIntrinsicRobinDerivativeData
            hHM ε hε hεop α hα (u + v) =
          (ε : ℝ) • costaArticleIntrinsicRobinDerivativeData
              hHM ε hε hεop α hα u +
            (ε : ℝ) • costaArticleIntrinsicRobinDerivativeData
              hHM ε hε hεop α hα v
        rw [costaArticleIntrinsicRobinDerivativeData_add]
        rw [smul_add]
    map_smul' := by
      intro a u
      apply Prod.ext
      · exact R.map_smul a u
      · change (ε : ℝ) • costaArticleIntrinsicRobinDerivativeData
            hHM ε hε hεop α hα (a • u) =
          a • ((ε : ℝ) • costaArticleIntrinsicRobinDerivativeData
            hHM ε hε hεop α hα u)
        rw [costaArticleIntrinsicRobinDerivativeData_smul]
        module }
  let hscaled := costaWeightedRobin_global_scaled_article_norm_bound
    hHM ε hε hεop α hα
  let C := Classical.choose hscaled
  have hC : 0 < C := (Classical.choose_spec hscaled).1
  have hbound := (Classical.choose_spec hscaled).2
  let M : ℝ := max 1 (ε / ε ^ (1 + (α : ℝ)))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hMone : 1 ≤ M := le_max_left _ _
  have hMratio : ε / ε ^ (1 + (α : ℝ)) ≤ M := le_max_right _ _
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hMone
  refine L.mkContinuous (4 * C * M) ?_
  intro u
  let f := R u
  let hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f :=
    (costaWeightedRobinOperator_function_class hHM ε hε hεop α hα u).1
  let d := costaBoundaryArclengthDerivativeCMap hHM ε hε hεnormal f hf
  let H : ℝ := nnHolderNorm α
    (costaBoundaryArclengthDerivative hHM ε hε hεnormal f)
  let Z : ℝ := ‖f‖ + ε * ‖d‖ + ε ^ (1 + (α : ℝ)) * H
  have hZ : Z ≤ C * costaPhysicalHoleWeightedArticleSize hHM ε hε α u := by
    simpa only [Z, f, hf, d, H] using hbound u
  have harticle := (costaPhysicalHoleWeightedArticleSize_comparison
    hHM ε hε α u).2
  have hZ' : Z ≤ (4 * C) * ‖u‖ := by
    dsimp [Z] at hZ ⊢
    calc
      _ ≤ C * costaPhysicalHoleWeightedArticleSize hHM ε hε α u := hZ
      _ ≤ C * (4 * ‖u‖) := mul_le_mul_of_nonneg_left harticle hC.le
      _ = (4 * C) * ‖u‖ := by ring
  have hnormHolder : ‖compactHolderOfMemHolder α d
        ((costaWeightedRobinOperator_function_class hHM ε hε
          hεop α hα u).2)‖ =
      max ‖d‖ H := by
    rw [compactHolderSpace_norm_eq]
    rfl
  have hnormOutput : ‖L u‖ = max ‖f‖ (ε * max ‖d‖ H) := by
    change ‖costaArticleIntrinsicRobinDataValue hHM ε hε hεop α hα u‖ = _
    rw [Prod.norm_def, costaArticleIntrinsicRobinDataValue]
    simp only [norm_smul, Real.norm_of_nonneg hε.le]
    rw [costaArticleIntrinsicRobinDerivativeData]
    rw [hnormHolder]
  have hZterm1 : 0 ≤ ‖f‖ := norm_nonneg _
  have hZterm2 : 0 ≤ ε * ‖d‖ := mul_nonneg hε.le (norm_nonneg _)
  have hZterm3 : 0 ≤ ε ^ (1 + (α : ℝ)) * H :=
    mul_nonneg (Real.rpow_nonneg hε.le _) (NNReal.coe_nonneg _)
  have hZnonneg : 0 ≤ Z := by
    dsimp [Z]
    exact add_nonneg (add_nonneg hZterm1 hZterm2) hZterm3
  have hfirst : ‖f‖ ≤ M * Z := by
    have hval : ‖f‖ ≤ Z := by
      dsimp [Z]
      calc
        ‖f‖ ≤ ‖f‖ + ε * ‖d‖ := le_add_of_nonneg_right hZterm2
        _ ≤ (‖f‖ + ε * ‖d‖) + ε ^ (1 + (α : ℝ)) * H :=
          le_add_of_nonneg_right hZterm3
    calc
      ‖f‖ ≤ Z := hval
      _ = 1 * Z := by ring
      _ ≤ M * Z := mul_le_mul_of_nonneg_right hMone hZnonneg
  have hsecond : ε * max ‖d‖ H ≤ M * Z := by
    have hderiv : ε * ‖d‖ ≤ Z := by
      dsimp [Z]
      calc
        ε * ‖d‖ ≤ ‖f‖ + ε * ‖d‖ := le_add_of_nonneg_left hZterm1
        _ ≤ (‖f‖ + ε * ‖d‖) + ε ^ (1 + (α : ℝ)) * H :=
          le_add_of_nonneg_right hZterm3
    have hholdterm : ε * H ≤ M * Z := by
      have hp : 0 < ε ^ (1 + (α : ℝ)) := Real.rpow_pos_of_pos hε _
      have hbase : ε ^ (1 + (α : ℝ)) * H ≤ Z := by
        dsimp [Z]
        exact le_add_of_nonneg_left (add_nonneg hZterm1 hZterm2)
      have hratioNonneg : 0 ≤ ε / ε ^ (1 + (α : ℝ)) :=
        div_nonneg hε.le hp.le
      have hratioZ : (ε / ε ^ (1 + (α : ℝ))) * Z ≤ M * Z :=
        mul_le_mul_of_nonneg_right hMratio hZnonneg
      have hcancel : ε * H =
          (ε / ε ^ (1 + (α : ℝ))) *
            (ε ^ (1 + (α : ℝ)) * H) := by
        field_simp
      calc
        ε * H = (ε / ε ^ (1 + (α : ℝ))) *
            (ε ^ (1 + (α : ℝ)) * H) := hcancel
        _ ≤ (ε / ε ^ (1 + (α : ℝ))) * Z :=
          mul_le_mul_of_nonneg_left hbase hratioNonneg
        _ ≤ M * Z := hratioZ
    have hZleM : Z ≤ M * Z := by
      calc
        Z = 1 * Z := by ring
        _ ≤ M * Z := mul_le_mul_of_nonneg_right hMone hZnonneg
    by_cases hdH : ‖d‖ ≤ H
    · rw [max_eq_right hdH]
      exact hholdterm
    · rw [max_eq_left (le_of_not_ge hdH)]
      exact hderiv.trans hZleM
  have hscaledZ : M * Z ≤ (4 * C * M) * ‖u‖ := by
    calc
      M * Z ≤ M * ((4 * C) * ‖u‖) := mul_le_mul_of_nonneg_left hZ' hM
      _ = (4 * C * M) * ‖u‖ := by ring
  rw [hnormOutput]
  apply max_le
  · exact hfirst.trans hscaledZ
  · exact hsecond.trans hscaledZ
/-- The actual Jacobi map paired with the intrinsic Robin data map. Unlike
the finite-chart version, this codomain carries no selected chart cover. -/
noncomputable def costaArticleIntrinsicJacobiRobinProductMap
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : α ≤ 1)
    (e : CostaSmallParameter (costaUniformSequenceCutoff hHM)) :
    CostaUniformSequenceSource hHM α e →L[ℝ]
      (costaPhysicalHoleArticleWeightedTarget hHM e.val e.property.1 α ×
        CostaIntrinsicRobinData hHM e.val e.property.1 α) := by
  let hεJ := (costaUniformSequenceParameter_lt_boundaryRadius hHM e).trans_le
    (costaWeightedHoleBoundaryRadius_le_value hHM)
  let hεR := (costaUniformSequenceParameter_lt_boundaryRadius hHM e).trans_le
    (costaWeightedHoleBoundaryRadius_le_Robin hHM)
  let hεnormal := hεR.trans_le (costaWeightedRobinOperatorRadius_le hHM)
  exact (costaWeightedHoleJacobiArticleRestriction hHM e.val e.property.1
      hεJ hεnormal α hα).prod
    ((costaArticleIntrinsicRobinDataMap hHM e.val e.property.1
      hεR α hα).comp
      (costaPhysicalHoleArticleWeightedSource hHM e.val e.property.1 α).subtypeL)


end SteklovLean.Costa
