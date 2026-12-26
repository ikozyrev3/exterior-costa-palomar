module

public import SteklovLean.Costa.ArticleRobinBoundaryRiemannianMeasure
public import SteklovLean.Costa.WeightedHoleJacobiReading

@[expose] public section

/-! The article's flat interior energy and actual Robin boundary energy provide
a coercive fixed-hole shift on the full derivative-compatible source carrier.
This is a quadratic-form estimate on those sources; it does not assert a
Green identity, a completed Hilbert form, or operator surjectivity. -/

noncomputable section
set_option linter.style.haveILetI false
namespace SteklovLean.Costa

open MeasureTheory
open scoped Topology NNReal

/-- Flat area on the actual closed physical-hole carrier, obtained by
restricting normalized Haar area to the geometric domain and pulling that
measure back along the carrier inclusion. -/
def costaPhysicalHoleFlatAreaMeasure (ε : ℝ) :
    Measure (CostaPhysicalHoleCarrier ε) :=
  (costaTorusHaarProbability.restrict (costaPhysicalHoleDomain ε)).comap
    (fun q : CostaPhysicalHoleCarrier ε => q.val)

theorem costaPhysicalHoleFlatAreaMeasure_map_subtypeVal (ε : ℝ) :
    (costaPhysicalHoleFlatAreaMeasure ε).map
        (fun q : CostaPhysicalHoleCarrier ε => q.val) =
      costaTorusHaarProbability.restrict (costaPhysicalHoleDomain ε) := by
  let hD : MeasurableSet (costaPhysicalHoleDomain ε) :=
    (costaPhysicalHoleDomain_isClosed ε).measurableSet
  let hEmb : MeasurableEmbedding
      (fun q : CostaPhysicalHoleCarrier ε => q.val) :=
    MeasurableEmbedding.subtype_coe hD
  have hrange : Set.range (fun q : CostaPhysicalHoleCarrier ε => q.val) =
      costaPhysicalHoleDomain ε := by
    ext q
    simp [CostaPhysicalHoleCarrier]
  ext s hs
  rw [Measure.map_apply_of_aemeasurable hEmb.measurable.aemeasurable hs]
  change (costaTorusHaarProbability.restrict (costaPhysicalHoleDomain ε)).comap
      (fun q : CostaPhysicalHoleCarrier ε => q.val)
      ((fun q : CostaPhysicalHoleCarrier ε => q.val) ⁻¹' s) = _
  rw [Measure.comap_apply _ hEmb.injective hEmb.measurableSet_image' _
    (hEmb.measurable hs)]
  rw [Set.image_preimage_eq_inter_range, hrange]
  rw [Measure.restrict_apply (hs.inter hD), Measure.restrict_apply hs]
  congr 1
  ext x
  simp


theorem costaPhysicalHoleFlatAreaMeasure_isFinite (ε : ℝ) :
    IsFiniteMeasure (costaPhysicalHoleFlatAreaMeasure ε) := by
  unfold costaPhysicalHoleFlatAreaMeasure
  infer_instance

/-- Article-coordinate Dirichlet density on the actual hole carrier. The
stored first jet is the derivative of the true weighted source readout on the
interior lift; its operator norm is the flat conformal-coordinate gradient
norm. -/
def costaArticlePhysicalHoleH1Density
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε) : ℝ :=
  ‖u.val.2.1 q‖ ^ 2 +
    (costaPhysicalHoleWeightedSourceValue hHM ε hε α u q) ^ 2

/-- The source-space first jet is exactly the derivative of the article's
actual weighted value along every point of the genuine interior lift. -/
theorem costaPhysicalHoleWeightedSource_value_hasFDerivAt
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (z : costaPhysicalHoleInteriorLift ε) :
    HasFDerivAt
      (openLiftReading (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε)
        (costaPhysicalHoleWeightedSourceValue hHM ε hε α u))
      (u.val.2.1 (costaPhysicalHoleInteriorReading ε z)) z.val := by
  change HasFDerivAt
    (openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1))
    (u.val.2.1 (costaPhysicalHoleInteriorReading ε z)) z.val
  exact weightedOpenC2Graph_first_derivative α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε) (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε) u z

/-- Add the positive shift `sup |V| + 1` to the exact flat Jacobi potential.
The boundary term is kept separate and uses the canonical Riemannian volume
on the actual physical frontier. -/
def costaArticlePhysicalHoleShiftedDensity
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε) : ℝ :=
  ‖u.val.2.1 q‖ ^ 2 +
    (costaCompactifiedPotentialSup + 1 - costaPhysicalHolePotential ε q) *
      (costaPhysicalHoleWeightedSourceValue hHM ε hε α u q) ^ 2

def costaArticlePhysicalHoleShiftedInteriorEnergy
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) : ℝ :=
  ∫ q, costaArticlePhysicalHoleShiftedDensity hHM ε hε α u q ∂
    costaPhysicalHoleFlatAreaMeasure ε

def costaArticlePhysicalHoleH1Energy
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) : ℝ :=
  ∫ q, costaArticlePhysicalHoleH1Density hHM ε hε α u q ∂
    costaPhysicalHoleFlatAreaMeasure ε

def costaArticlePhysicalHoleRobinBoundaryEnergy
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) : ℝ :=
  ∫ q, costaArticleRobinBoundaryQuadraticDensity hHM ε hε hεatlas α u q ∂
    costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas

theorem costaArticlePhysicalHoleShiftedDensity_ge_h1
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε) :
    costaArticlePhysicalHoleH1Density hHM ε hε α u q ≤
      costaArticlePhysicalHoleShiftedDensity hHM ε hε α u q := by
  have hpotential := costaPhysicalHolePotential_norm_le ε q
  rw [Real.norm_eq_abs] at hpotential
  have hpotentialUpper : costaPhysicalHolePotential ε q ≤
      costaCompactifiedPotentialSup :=
    (le_abs_self _).trans hpotential
  have hcoefficient : 1 ≤ costaCompactifiedPotentialSup + 1 -
      costaPhysicalHolePotential ε q := by
    linarith
  unfold costaArticlePhysicalHoleH1Density costaArticlePhysicalHoleShiftedDensity
  have hvalue : 0 ≤
      (costaPhysicalHoleWeightedSourceValue hHM ε hε α u q) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg (sub_nonneg.mpr (by linarith)) hvalue]

theorem costaArticlePhysicalHoleH1Density_integrable
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    Integrable (costaArticlePhysicalHoleH1Density hHM ε hε α u)
      (costaPhysicalHoleFlatAreaMeasure ε) := by
  have hgrad : Continuous (fun q : CostaPhysicalHoleCarrier ε => ‖u.val.2.1 q‖) :=
    (u.val.2.1).continuous.norm
  have hvalue : Continuous (costaPhysicalHoleWeightedSourceValue hHM ε hε α u) :=
    costaPhysicalHoleWeightedSourceValue_continuous hHM ε hε α u
  have hcont : Continuous (costaArticlePhysicalHoleH1Density hHM ε hε α u) := by
    exact (hgrad.pow 2).add (hvalue.pow 2)
  letI : IsFiniteMeasure (costaPhysicalHoleFlatAreaMeasure ε) :=
    costaPhysicalHoleFlatAreaMeasure_isFinite ε
  exact hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem costaArticlePhysicalHoleShiftedDensity_integrable
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    Integrable (costaArticlePhysicalHoleShiftedDensity hHM ε hε α u)
      (costaPhysicalHoleFlatAreaMeasure ε) := by
  have hgrad : Continuous (fun q : CostaPhysicalHoleCarrier ε => ‖u.val.2.1 q‖) :=
    (u.val.2.1).continuous.norm
  have hvalue : Continuous (costaPhysicalHoleWeightedSourceValue hHM ε hε α u) :=
    costaPhysicalHoleWeightedSourceValue_continuous hHM ε hε α u
  have hpotential : Continuous (costaPhysicalHolePotential ε) := by
    exact (costaPhysicalHolePotential ε).continuous
  have hcont : Continuous (costaArticlePhysicalHoleShiftedDensity hHM ε hε α u) := by
    have hcoefficient : Continuous (fun q : CostaPhysicalHoleCarrier ε =>
        costaCompactifiedPotentialSup + 1 - costaPhysicalHolePotential ε q) :=
      continuous_const.sub hpotential
    exact (hgrad.pow 2).add (hcoefficient.mul (hvalue.pow 2))
  letI : IsFiniteMeasure (costaPhysicalHoleFlatAreaMeasure ε) :=
    costaPhysicalHoleFlatAreaMeasure_isFinite ε
  exact hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem costaArticlePhysicalHoleShiftedInteriorEnergy_controls_h1
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaArticlePhysicalHoleH1Energy hHM ε hε α u ≤
      costaArticlePhysicalHoleShiftedInteriorEnergy hHM ε hε α u := by
  exact integral_mono
    (costaArticlePhysicalHoleH1Density_integrable hHM ε hε α u)
    (costaArticlePhysicalHoleShiftedDensity_integrable hHM ε hε α u)
    (costaArticlePhysicalHoleShiftedDensity_ge_h1 hHM ε hε α u)

theorem costaArticlePhysicalHoleRobinBoundaryEnergy_nonneg
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    0 ≤ costaArticlePhysicalHoleRobinBoundaryEnergy hHM ε hε hεatlas α u := by
  exact (costaArticleRobinBoundaryQuadraticDensity_rie_integrable_nonneg
    hHM ε hε hεatlas α u).2

theorem costaArticlePhysicalHoleShiftedEnergy_controls_h1
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaArticlePhysicalHoleH1Energy hHM ε hε α u ≤
      costaArticlePhysicalHoleShiftedInteriorEnergy hHM ε hε α u +
        costaArticlePhysicalHoleRobinBoundaryEnergy hHM ε hε hεatlas α u := by
  exact (costaArticlePhysicalHoleShiftedInteriorEnergy_controls_h1
      hHM ε hε α u).trans (by
    linarith [costaArticlePhysicalHoleRobinBoundaryEnergy_nonneg
      hHM ε hε hεatlas α u])

end SteklovLean.Costa
