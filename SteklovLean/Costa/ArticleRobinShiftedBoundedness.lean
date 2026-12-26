module

public import SteklovLean.Costa.ArticleRobinShiftedForm

@[expose] public section

/-! A fixed-geometry continuity bound for the actual shifted Robin pairing.
The constants depend on the physical hole and boundary geometry; this is not
the article's uniform-in-epsilon estimate. -/

noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1600000
set_option linter.style.haveILetI false
namespace SteklovLean.Costa

open MeasureTheory
open scoped Topology NNReal

/-- The actual compactified-potential coefficient in the shifted interior
pairing, as a continuous function on the physical-hole carrier. -/
def costaArticlePhysicalHoleShiftedPotentialCoefficient
    (ε : ℝ) : C(CostaPhysicalHoleCarrier ε, ℝ) :=
  ⟨fun q => costaCompactifiedPotentialSup + 1 - costaPhysicalHolePotential ε q,
    continuous_const.sub (costaPhysicalHolePotential ε).continuous⟩

/-- The article's positive exponential Robin coefficient on the genuine
physical-hole frontier. -/
def costaArticlePhysicalHoleShiftedRobinExponential
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM) :
    C(CostaPhysicalHoleBoundary ε, ℝ) := by
  letI := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  letI := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  letI := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  letI := costaBoundaryFlatContinuousRiemannianBundle hHM ε hε hεatlas
  let hphi : Continuous (fun q : CostaPhysicalHoleBoundary ε =>
      costaConformalLogFactor (costaPhysicalBoundaryToRegular hHM ε hεatlas q)) :=
    contMDiff_costaConformalLogFactor.continuous.comp
      (contMDiff_costaPhysicalBoundaryToRegular hHM ε hε hεatlas).continuous
  exact ⟨fun q => Real.exp
      (costaConformalLogFactor (costaPhysicalBoundaryToRegular hHM ε hεatlas q)),
    Real.continuous_exp.comp hphi⟩

theorem costaArticlePhysicalHoleShiftedJetValue_norm_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖u.val.2.1 q z‖ ≤ ‖u‖ := by
  have hsource : ‖u.val.2.1‖ ≤ ‖u‖ := by
    change ‖u.val.2.1‖ ≤ max ‖u.val.1‖ (max ‖u.val.2.1‖ ‖u.val.2.2‖)
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  calc
    ‖u.val.2.1 q z‖ ≤ ‖u.val.2.1 q‖ * ‖z‖ :=
      (u.val.2.1 q).le_opNorm z
    _ ≤ ‖u.val.2.1‖ * 1 := by
      exact mul_le_mul (u.val.2.1.norm_coe_le_norm q) hz
        (norm_nonneg z) (norm_nonneg (u.val.2.1))
    _ ≤ ‖u‖ := by simpa using hsource

/-- Pointwise bound for the polarized shifted interior density in terms of
the actual source norm. The two derivative directions are unit vectors, and
the zeroth-order coefficient and weight are bounded by their compact-carrier
supremum norms. -/
theorem costaArticlePhysicalHoleShiftedInteriorPairingDensity_norm_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε) :
    ‖costaArticlePhysicalHoleShiftedInteriorPairingDensity
        hHM ε hε α u v q‖ ≤
      (2 + ‖costaArticlePhysicalHoleShiftedPotentialCoefficient ε‖ *
        ‖costaPhysicalHoleWeight hHM ε‖ ^ 2) * ‖u‖ * ‖v‖ := by
  let c := costaArticlePhysicalHoleShiftedPotentialCoefficient ε
  let w := costaPhysicalHoleWeight hHM ε
  have hgradU1 := costaArticlePhysicalHoleShiftedJetValue_norm_le
    hHM ε hε α u q 1 (by norm_num)
  have hgradV1 := costaArticlePhysicalHoleShiftedJetValue_norm_le
    hHM ε hε α v q 1 (by norm_num)
  have hgradUI := costaArticlePhysicalHoleShiftedJetValue_norm_le
    hHM ε hε α u q Complex.I (by simp)
  have hgradVI := costaArticlePhysicalHoleShiftedJetValue_norm_le
    hHM ε hε α v q Complex.I (by simp)
  have hwu : ‖costaPhysicalHoleWeightedSourceValue hHM ε hε α u q‖ ≤
      ‖w‖ * ‖u‖ := by
    have hwq : w q ≤ ‖w‖ := by
      calc
        w q = ‖w q‖ := (Real.norm_of_nonneg
          (costaPhysicalHoleWeight_pos hHM ε hε q).le).symm
        _ ≤ ‖w‖ := w.norm_coe_le_norm q
    calc
      _ ≤ w q * ‖u‖ := costaPhysicalHoleWeightedSourceValue_norm_le hHM ε hε α u q
      _ ≤ ‖w‖ * ‖u‖ := mul_le_mul_of_nonneg_right hwq (norm_nonneg u)
  have hwv : ‖costaPhysicalHoleWeightedSourceValue hHM ε hε α v q‖ ≤
      ‖w‖ * ‖v‖ := by
    have hwq : w q ≤ ‖w‖ := by
      calc
        w q = ‖w q‖ := (Real.norm_of_nonneg
          (costaPhysicalHoleWeight_pos hHM ε hε q).le).symm
        _ ≤ ‖w‖ := w.norm_coe_le_norm q
    calc
      _ ≤ w q * ‖v‖ := costaPhysicalHoleWeightedSourceValue_norm_le hHM ε hε α v q
      _ ≤ ‖w‖ * ‖v‖ := mul_le_mul_of_nonneg_right hwq (norm_nonneg v)
  have hc : ‖c q‖ ≤ ‖c‖ := c.norm_coe_le_norm q
  have hterm1 :
      ‖u.val.2.1 q 1 * v.val.2.1 q 1‖ ≤ ‖u‖ * ‖v‖ := by
    rw [norm_mul]
    exact mul_le_mul hgradU1 hgradV1 (norm_nonneg _) (norm_nonneg _)
  have hterm2 :
      ‖u.val.2.1 q Complex.I * v.val.2.1 q Complex.I‖ ≤ ‖u‖ * ‖v‖ := by
    rw [norm_mul]
    exact mul_le_mul hgradUI hgradVI (norm_nonneg _) (norm_nonneg _)
  have hterm3 :
      ‖c q * costaPhysicalHoleWeightedSourceValue hHM ε hε α u q *
          costaPhysicalHoleWeightedSourceValue hHM ε hε α v q‖ ≤
        ‖c‖ * ‖w‖ ^ 2 * ‖u‖ * ‖v‖ := by
    rw [norm_mul, norm_mul]
    calc
      ‖c q‖ * ‖costaPhysicalHoleWeightedSourceValue hHM ε hε α u q‖ *
          ‖costaPhysicalHoleWeightedSourceValue hHM ε hε α v q‖ ≤
        ‖c‖ * (‖w‖ * ‖u‖) * (‖w‖ * ‖v‖) := by
          exact mul_le_mul (mul_le_mul hc hwu (norm_nonneg _) (norm_nonneg _)) hwv
            (by positivity) (by positivity)
      _ = ‖c‖ * ‖w‖ ^ 2 * ‖u‖ * ‖v‖ := by ring
  rw [costaArticlePhysicalHoleShiftedInteriorPairingDensity]
  calc
    _ ≤ ‖u.val.2.1 q 1 * v.val.2.1 q 1‖ +
        ‖u.val.2.1 q Complex.I * v.val.2.1 q Complex.I‖ +
        ‖c q * costaPhysicalHoleWeightedSourceValue hHM ε hε α u q *
          costaPhysicalHoleWeightedSourceValue hHM ε hε α v q‖ := by
      calc
        _ ≤ ‖u.val.2.1 q 1 * v.val.2.1 q 1 +
            u.val.2.1 q Complex.I * v.val.2.1 q Complex.I‖ +
            ‖c q * costaPhysicalHoleWeightedSourceValue hHM ε hε α u q *
              costaPhysicalHoleWeightedSourceValue hHM ε hε α v q‖ := norm_add_le ..
        _ ≤ _ := add_le_add (norm_add_le ..) le_rfl
    _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ +
        ‖c‖ * ‖w‖ ^ 2 * ‖u‖ * ‖v‖ := add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = (2 + ‖c‖ * ‖w‖ ^ 2) * ‖u‖ * ‖v‖ := by ring

/-- Pointwise bound for the true Robin density. The boundary traces carry
the article's exact factor `epsilon`; this estimate requires the article
scale-radius hypothesis and is for fixed epsilon. -/
theorem costaArticlePhysicalHoleShiftedBoundaryPairingDensity_norm_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεscale : ε < costaArticleScaleRadius hHM)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleBoundary ε) :
    ‖costaArticlePhysicalHoleShiftedBoundaryPairingDensity
        hHM ε hε hεatlas α u v q‖ ≤
      (‖ε⁻¹‖ *
        ‖costaArticlePhysicalHoleShiftedRobinExponential hHM ε hε hεatlas‖ *
        ε ^ 2) * ‖u‖ * ‖v‖ := by
  let e := costaArticlePhysicalHoleShiftedRobinExponential hHM ε hε hεatlas
  have hu : ‖costaWeightedSourceBoundaryValue hHM ε hε α u q‖ ≤ ε * ‖u‖ := by
    calc
      _ ≤ ‖costaWeightedSourceBoundaryValue hHM ε hε α u‖ :=
        (costaWeightedSourceBoundaryValue hHM ε hε α u).norm_coe_le_norm q
      _ ≤ ε * ‖u‖ := costaWeightedSourceBoundaryValue_scaled_norm_bound
        hHM ε hε hεscale α u
  have hv : ‖costaWeightedSourceBoundaryValue hHM ε hε α v q‖ ≤ ε * ‖v‖ := by
    calc
      _ ≤ ‖costaWeightedSourceBoundaryValue hHM ε hε α v‖ :=
        (costaWeightedSourceBoundaryValue hHM ε hε α v).norm_coe_le_norm q
      _ ≤ ε * ‖v‖ := costaWeightedSourceBoundaryValue_scaled_norm_bound
        hHM ε hε hεscale α v
  have he : ‖Real.exp
      (costaConformalLogFactor (costaPhysicalBoundaryToRegular hHM ε hεatlas q))‖ ≤ ‖e‖ := by
    change ‖e q‖ ≤ ‖e‖
    exact e.norm_coe_le_norm q
  rw [costaArticlePhysicalHoleShiftedBoundaryPairingDensity]
  calc
    _ = ‖ε⁻¹‖ *
        ‖Real.exp (costaConformalLogFactor
          (costaPhysicalBoundaryToRegular hHM ε hεatlas q))‖ *
        ‖costaWeightedSourceBoundaryValue hHM ε hε α u q‖ *
        ‖costaWeightedSourceBoundaryValue hHM ε hε α v q‖ := by
      simp only [norm_mul]
    _ ≤ ‖ε⁻¹‖ * ‖e‖ * (ε * ‖u‖) * (ε * ‖v‖) := by
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left he (norm_nonneg _)) hu
        (by positivity) (by positivity)) hv (by positivity) (by positivity)
    _ = (‖ε⁻¹‖ * ‖e‖ * ε ^ 2) * ‖u‖ * ‖v‖ := by ring

/-- The actual shifted pairing has a finite bilinear bound on each fixed
physical-hole geometry. Its constant records both the flat area and the
canonical Riemannian boundary volume. -/
theorem costaArticlePhysicalHoleShiftedPairing_norm_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    ‖costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α u v‖ ≤
      ((2 + ‖costaArticlePhysicalHoleShiftedPotentialCoefficient ε‖ *
          ‖costaPhysicalHoleWeight hHM ε‖ ^ 2) *
          (costaPhysicalHoleFlatAreaMeasure ε).real Set.univ +
        (‖ε⁻¹‖ *
          ‖costaArticlePhysicalHoleShiftedRobinExponential hHM ε hε hεatlas‖ *
          ε ^ 2) *
          (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas).real Set.univ) *
        ‖u‖ * ‖v‖ := by
  let μI := costaPhysicalHoleFlatAreaMeasure ε
  let μB := costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas
  let KI := 2 + ‖costaArticlePhysicalHoleShiftedPotentialCoefficient ε‖ *
      ‖costaPhysicalHoleWeight hHM ε‖ ^ 2
  let KB := ‖ε⁻¹‖ *
      ‖costaArticlePhysicalHoleShiftedRobinExponential hHM ε hε hεatlas‖ * ε ^ 2
  have hscale : ε < costaArticleScaleRadius hHM :=
    hεatlas.trans_le ((costaBoundaryAtlasRadius_le hHM).trans
      (costaPhysicalHoleFrontierRadius_le hHM))
  letI : IsFiniteMeasure μI := costaPhysicalHoleFlatAreaMeasure_isFinite ε
  letI := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  letI := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  letI := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  letI := costaBoundaryFlatContinuousRiemannianBundle hHM ε hε hεatlas
  letI : IsFiniteMeasure μB :=
    costaPhysicalHoleBoundaryRiemannianMeasure_isFinite hHM ε hε hεatlas
  have hI' :
      ‖∫ q, costaArticlePhysicalHoleShiftedInteriorPairingDensity
          hHM ε hε α u v q ∂μI‖ ≤ (KI * ‖u‖ * ‖v‖) * μI.real Set.univ :=
    norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun q => by
      simpa only [KI] using costaArticlePhysicalHoleShiftedInteriorPairingDensity_norm_le
        hHM ε hε α u v q)
  have hB' :
      ‖∫ q, costaArticlePhysicalHoleShiftedBoundaryPairingDensity
          hHM ε hε hεatlas α u v q ∂μB‖ ≤ (KB * ‖u‖ * ‖v‖) * μB.real Set.univ :=
    norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun q => by
      simpa only [KB] using costaArticlePhysicalHoleShiftedBoundaryPairingDensity_norm_le
        hHM ε hε hεatlas hscale α u v q)
  have hI : ‖∫ q, costaArticlePhysicalHoleShiftedInteriorPairingDensity
      hHM ε hε α u v q ∂μI‖ ≤ (KI * μI.real Set.univ) * ‖u‖ * ‖v‖ := by
    calc
      _ ≤ (KI * ‖u‖ * ‖v‖) * μI.real Set.univ := hI'
      _ = _ := by ring
  have hB : ‖∫ q, costaArticlePhysicalHoleShiftedBoundaryPairingDensity
      hHM ε hε hεatlas α u v q ∂μB‖ ≤ (KB * μB.real Set.univ) * ‖u‖ * ‖v‖ := by
    calc
      _ ≤ (KB * ‖u‖ * ‖v‖) * μB.real Set.univ := hB'
      _ = _ := by ring
  unfold costaArticlePhysicalHoleShiftedPairing
  calc
    _ ≤ ‖∫ q, costaArticlePhysicalHoleShiftedInteriorPairingDensity
          hHM ε hε α u v q ∂μI‖ +
        ‖∫ q, costaArticlePhysicalHoleShiftedBoundaryPairingDensity
          hHM ε hε hεatlas α u v q ∂μB‖ := norm_add_le ..
    _ ≤ (KI * μI.real Set.univ) * ‖u‖ * ‖v‖ +
        (KB * μB.real Set.univ) * ‖u‖ * ‖v‖ := add_le_add hI hB
    _ = (KI * μI.real Set.univ + KB * μB.real Set.univ) * ‖u‖ * ‖v‖ := by ring

/-- The source-level shifted form extends continuously as a bilinear map for
each fixed hole size. This does not provide a uniform operator bound as the
hole shrinks. -/
local instance costaShiftedSourceNormedGroup
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) :
    NormedAddCommGroup (CostaPhysicalHoleWeightedSource hHM ε hε α) := by
  exact AddSubgroupClass.normedAddCommGroup
    (CostaPhysicalHoleWeightedSource hHM ε hε α)

local instance costaShiftedSourceNormedSpace
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) :
    NormedSpace ℝ (CostaPhysicalHoleWeightedSource hHM ε hε α) := by
  exact Submodule.normedSpace (𝕜 := ℝ) (R := ℝ)
    (E := WeightedOpenTwoJet (E := ℂ) (F := ℝ) α (costaPhysicalHoleWeight hHM ε))
    (CostaPhysicalHoleWeightedSource hHM ε hε α)


end SteklovLean.Costa
