module

public import SteklovLean.Costa.ArticleRobinShiftedEnergy

@[expose] public section

/-! The symmetric variational pairing associated with the actual shifted
Costa Jacobi energy. Its source and target carriers remain the article's
physical-hole source and geometric boundary. -/

noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1600000
set_option linter.style.haveILetI false
namespace SteklovLean.Costa

open MeasureTheory
open scoped Topology NNReal

/-- Interior density of the shifted form, polarized on the true weighted
source jets over the closed physical-hole carrier. -/
def costaArticlePhysicalHoleShiftedInteriorPairingDensity
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε) : ℝ :=
  (u.val.2.1 q 1) * (v.val.2.1 q 1) +
    (u.val.2.1 q Complex.I) * (v.val.2.1 q Complex.I) +
    (costaCompactifiedPotentialSup + 1 - costaPhysicalHolePotential ε q) *
      costaPhysicalHoleWeightedSourceValue hHM ε hε α u q *
      costaPhysicalHoleWeightedSourceValue hHM ε hε α v q

/-- Boundary density of the shifted form, using the article Robin
coefficient and the actual trace on the physical frontier. -/
def costaArticlePhysicalHoleShiftedBoundaryPairingDensity
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleBoundary ε) : ℝ :=
  ε⁻¹ * Real.exp
      (costaConformalLogFactor (costaPhysicalBoundaryToRegular hHM ε hεatlas q)) *
    costaWeightedSourceBoundaryValue hHM ε hε α u q *
    costaWeightedSourceBoundaryValue hHM ε hε α v q

/-- The article's shifted Jacobi pairing on genuine derivative-compatible
sources. The interior uses normalized flat area on the actual physical domain;
the boundary uses canonical Riemannian volume on its actual frontier. -/
def costaArticlePhysicalHoleShiftedPairing
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α) : ℝ :=
  (∫ q, costaArticlePhysicalHoleShiftedInteriorPairingDensity
      hHM ε hε α u v q ∂costaPhysicalHoleFlatAreaMeasure ε) +
    (∫ q, costaArticlePhysicalHoleShiftedBoundaryPairingDensity
      hHM ε hε hεatlas α u v q ∂
        costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas)

theorem costaPhysicalHoleWeightedSourceValue_add
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u v : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaPhysicalHoleWeightedSourceValue hHM ε hε α (u + v) =
        costaPhysicalHoleWeightedSourceValue hHM ε hε α u +
        costaPhysicalHoleWeightedSourceValue hHM ε hε α v := by
  ext q
  change costaPhysicalHoleWeight hHM ε q * (u + v).val.1 q =
    costaPhysicalHoleWeight hHM ε q * u.val.1 q +
      costaPhysicalHoleWeight hHM ε q * v.val.1 q
  rw [show (u + v).val.1 = u.val.1 + v.val.1 from rfl]
  simp only [ContinuousMap.add_apply]
  ring

theorem costaPhysicalHoleWeightedSourceValue_smul
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (c : ℝ) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaPhysicalHoleWeightedSourceValue hHM ε hε α (c • u) =
      c • costaPhysicalHoleWeightedSourceValue hHM ε hε α u := by
  ext q
  change costaPhysicalHoleWeight hHM ε q * (c • u).val.1 q =
    c * (costaPhysicalHoleWeight hHM ε q * u.val.1 q)
  rw [show (c • u).val.1 = c • u.val.1 from rfl]
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  ring

theorem costaWeightedSourceBoundaryValue_add
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u v : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaWeightedSourceBoundaryValue hHM ε hε α (u + v) =
        costaWeightedSourceBoundaryValue hHM ε hε α u +
        costaWeightedSourceBoundaryValue hHM ε hε α v := by
  ext q
  change costaPhysicalHoleWeight hHM ε (costaPhysicalBoundaryToHole ε q) •
      (u + v).val.1 (costaPhysicalBoundaryToHole ε q) =
    costaPhysicalHoleWeight hHM ε (costaPhysicalBoundaryToHole ε q) •
      u.val.1 (costaPhysicalBoundaryToHole ε q) +
    costaPhysicalHoleWeight hHM ε (costaPhysicalBoundaryToHole ε q) •
      v.val.1 (costaPhysicalBoundaryToHole ε q)
  rw [show (u + v).val.1 = u.val.1 + v.val.1 from rfl]
  simp only [ContinuousMap.add_apply, smul_eq_mul]
  ring

theorem costaWeightedSourceBoundaryValue_smul
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (c : ℝ) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaWeightedSourceBoundaryValue hHM ε hε α (c • u) =
      c • costaWeightedSourceBoundaryValue hHM ε hε α u := by
  ext q
  change costaPhysicalHoleWeight hHM ε (costaPhysicalBoundaryToHole ε q) •
      (c • u).val.1 (costaPhysicalBoundaryToHole ε q) =
    c • (costaPhysicalHoleWeight hHM ε (costaPhysicalBoundaryToHole ε q) •
      u.val.1 (costaPhysicalBoundaryToHole ε q))
  rw [show (c • u).val.1 = c • u.val.1 from rfl]
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  ring

theorem costaWeightedSourceJetGradient_add
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u v : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    (u + v).val.2.1 = u.val.2.1 + v.val.2.1 := rfl

theorem costaWeightedSourceJetGradient_smul
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (c : ℝ) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    (c • u).val.2.1 = c • u.val.2.1 := rfl

theorem costaArticlePhysicalHoleShiftedInteriorPairingDensity_integrable
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u v : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    Integrable (costaArticlePhysicalHoleShiftedInteriorPairingDensity
      hHM ε hε α u v) (costaPhysicalHoleFlatAreaMeasure ε) := by
  let μ := costaPhysicalHoleFlatAreaMeasure ε
  letI : IsFiniteMeasure μ := costaPhysicalHoleFlatAreaMeasure_isFinite ε
  have hu1 : Continuous (fun q : CostaPhysicalHoleCarrier ε => u.val.2.1 q 1) :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous).comp u.val.2.1.continuous
  have hv1 : Continuous (fun q : CostaPhysicalHoleCarrier ε => v.val.2.1 q 1) :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous).comp v.val.2.1.continuous
  have huI : Continuous (fun q : CostaPhysicalHoleCarrier ε =>
      u.val.2.1 q Complex.I) :=
    ((ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous).comp u.val.2.1.continuous
  have hvI : Continuous (fun q : CostaPhysicalHoleCarrier ε =>
      v.val.2.1 q Complex.I) :=
    ((ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous).comp v.val.2.1.continuous
  have hcoeff : Continuous (fun q : CostaPhysicalHoleCarrier ε =>
      costaCompactifiedPotentialSup + 1 - costaPhysicalHolePotential ε q) :=
    continuous_const.sub (costaPhysicalHolePotential ε).continuous
  have huval := costaPhysicalHoleWeightedSourceValue_continuous hHM ε hε α u
  have hvval := costaPhysicalHoleWeightedSourceValue_continuous hHM ε hε α v
  have hcont : Continuous
      (costaArticlePhysicalHoleShiftedInteriorPairingDensity hHM ε hε α u v) := by
    unfold costaArticlePhysicalHoleShiftedInteriorPairingDensity
    exact ((hu1.mul hv1).add (huI.mul hvI)).add
      ((hcoeff.mul huval).mul hvval)
  exact hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem costaArticlePhysicalHoleShiftedBoundaryPairingDensity_integrable
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    Integrable (costaArticlePhysicalHoleShiftedBoundaryPairingDensity
      hHM ε hε hεatlas α u v)
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas) := by
  letI := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  letI := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  letI := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  letI := costaBoundaryFlatContinuousRiemannianBundle hHM ε hε hεatlas
  let μ := costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas
  letI : IsFiniteMeasure μ :=
    costaPhysicalHoleBoundaryRiemannianMeasure_isFinite hHM ε hε hεatlas
  have hphi : Continuous (fun q : CostaPhysicalHoleBoundary ε =>
      costaConformalLogFactor (costaPhysicalBoundaryToRegular hHM ε hεatlas q)) :=
    contMDiff_costaConformalLogFactor.continuous.comp
      (contMDiff_costaPhysicalBoundaryToRegular hHM ε hε hεatlas).continuous
  have hu := (costaWeightedSourceBoundaryValue hHM ε hε α u).continuous
  have hv := (costaWeightedSourceBoundaryValue hHM ε hε α v).continuous
  have hcont : Continuous
      (costaArticlePhysicalHoleShiftedBoundaryPairingDensity
        hHM ε hε hεatlas α u v) := by
    unfold costaArticlePhysicalHoleShiftedBoundaryPairingDensity
    exact ((continuous_const.mul (Real.continuous_exp.comp hphi)).mul hu).mul hv
  exact hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Additivity of the polarized interior density in its first source. -/
theorem costaArticlePhysicalHoleShiftedInteriorPairingDensity_add_left
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u v w : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε) :
    costaArticlePhysicalHoleShiftedInteriorPairingDensity hHM ε hε α (u + v) w q =
        costaArticlePhysicalHoleShiftedInteriorPairingDensity hHM ε hε α u w q +
        costaArticlePhysicalHoleShiftedInteriorPairingDensity hHM ε hε α v w q := by
  change ((u + v).val.2.1 q 1 * (w.val.2.1 q 1) +
      (u + v).val.2.1 q Complex.I * (w.val.2.1 q Complex.I) +
      (costaCompactifiedPotentialSup + 1 - costaPhysicalHolePotential ε q) *
        costaPhysicalHoleWeightedSourceValue hHM ε hε α (u + v) q *
        costaPhysicalHoleWeightedSourceValue hHM ε hε α w q) =
    ((u.val.2.1 q 1 * (w.val.2.1 q 1) +
        u.val.2.1 q Complex.I * (w.val.2.1 q Complex.I) +
        (costaCompactifiedPotentialSup + 1 - costaPhysicalHolePotential ε q) *
          costaPhysicalHoleWeightedSourceValue hHM ε hε α u q *
          costaPhysicalHoleWeightedSourceValue hHM ε hε α w q) +
      (v.val.2.1 q 1 * (w.val.2.1 q 1) +
        v.val.2.1 q Complex.I * (w.val.2.1 q Complex.I) +
        (costaCompactifiedPotentialSup + 1 - costaPhysicalHolePotential ε q) *
          costaPhysicalHoleWeightedSourceValue hHM ε hε α v q *
          costaPhysicalHoleWeightedSourceValue hHM ε hε α w q))
  rw [costaWeightedSourceJetGradient_add,
    costaPhysicalHoleWeightedSourceValue_add]
  simp only [ContinuousMap.add_apply, add_apply]
  ring

/-- Real homogeneity of the polarized interior density in its first source. -/
theorem costaArticlePhysicalHoleShiftedInteriorPairingDensity_smul_left
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (c : ℝ) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε) :
    costaArticlePhysicalHoleShiftedInteriorPairingDensity hHM ε hε α (c • u) v q =
      c * costaArticlePhysicalHoleShiftedInteriorPairingDensity hHM ε hε α u v q := by
  change ((c • u).val.2.1 q 1 * (v.val.2.1 q 1) +
      (c • u).val.2.1 q Complex.I * (v.val.2.1 q Complex.I) +
      (costaCompactifiedPotentialSup + 1 - costaPhysicalHolePotential ε q) *
        costaPhysicalHoleWeightedSourceValue hHM ε hε α (c • u) q *
        costaPhysicalHoleWeightedSourceValue hHM ε hε α v q) =
    c * ((u.val.2.1 q 1 * (v.val.2.1 q 1) +
        u.val.2.1 q Complex.I * (v.val.2.1 q Complex.I) +
        (costaCompactifiedPotentialSup + 1 - costaPhysicalHolePotential ε q) *
          costaPhysicalHoleWeightedSourceValue hHM ε hε α u q *
          costaPhysicalHoleWeightedSourceValue hHM ε hε α v q))
  rw [costaWeightedSourceJetGradient_smul,
    costaPhysicalHoleWeightedSourceValue_smul]
  simp only [ContinuousMap.smul_apply, smul_apply, smul_eq_mul]
  ring

/-- Additivity of the article Robin boundary density in its first source. -/
theorem costaArticlePhysicalHoleShiftedBoundaryPairingDensity_add_left
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (α : ℝ≥0) (u v w : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleBoundary ε) :
    costaArticlePhysicalHoleShiftedBoundaryPairingDensity hHM ε hε hεatlas α (u + v) w q =
      costaArticlePhysicalHoleShiftedBoundaryPairingDensity hHM ε hε hεatlas α u w q +
        costaArticlePhysicalHoleShiftedBoundaryPairingDensity hHM ε hε hεatlas α v w q := by
  change ε⁻¹ * Real.exp
      (costaConformalLogFactor (costaPhysicalBoundaryToRegular hHM ε hεatlas q)) *
      costaWeightedSourceBoundaryValue hHM ε hε α (u + v) q *
      costaWeightedSourceBoundaryValue hHM ε hε α w q =
    (ε⁻¹ * Real.exp
      (costaConformalLogFactor (costaPhysicalBoundaryToRegular hHM ε hεatlas q)) *
      costaWeightedSourceBoundaryValue hHM ε hε α u q *
      costaWeightedSourceBoundaryValue hHM ε hε α w q) +
    (ε⁻¹ * Real.exp
      (costaConformalLogFactor (costaPhysicalBoundaryToRegular hHM ε hεatlas q)) *
      costaWeightedSourceBoundaryValue hHM ε hε α v q *
      costaWeightedSourceBoundaryValue hHM ε hε α w q)
  rw [costaWeightedSourceBoundaryValue_add]
  simp only [ContinuousMap.add_apply]
  ring

/-- Real homogeneity of the article Robin boundary density in its first
source. -/
theorem costaArticlePhysicalHoleShiftedBoundaryPairingDensity_smul_left
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (α : ℝ≥0) (c : ℝ) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleBoundary ε) :
    costaArticlePhysicalHoleShiftedBoundaryPairingDensity hHM ε hε hεatlas α (c • u) v q =
      c * costaArticlePhysicalHoleShiftedBoundaryPairingDensity hHM ε hε hεatlas α u v q := by
  rw [costaArticlePhysicalHoleShiftedBoundaryPairingDensity,
    costaArticlePhysicalHoleShiftedBoundaryPairingDensity,
    costaWeightedSourceBoundaryValue_smul]
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  ring

/-- Additivity of the actual shifted Costa pairing in its first source.
Continuity of the jet densities and finiteness of the two geometric measures
justify splitting both Bochner integrals. -/
theorem costaArticlePhysicalHoleShiftedPairing_add_left
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (α : ℝ≥0)
    (u v w : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α (u + v) w =
      costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α u w +
        costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α v w := by
  unfold costaArticlePhysicalHoleShiftedPairing
  have hInteriorU := costaArticlePhysicalHoleShiftedInteriorPairingDensity_integrable
    hHM ε hε α u w
  have hInteriorV := costaArticlePhysicalHoleShiftedInteriorPairingDensity_integrable
    hHM ε hε α v w
  have hBoundaryU := costaArticlePhysicalHoleShiftedBoundaryPairingDensity_integrable
    hHM ε hε hεatlas α u w
  have hBoundaryV := costaArticlePhysicalHoleShiftedBoundaryPairingDensity_integrable
    hHM ε hε hεatlas α v w
  have hInterior :
      (∫ q, costaArticlePhysicalHoleShiftedInteriorPairingDensity
        hHM ε hε α (u + v) w q ∂costaPhysicalHoleFlatAreaMeasure ε) =
        ∫ q, costaArticlePhysicalHoleShiftedInteriorPairingDensity
          hHM ε hε α u w q +
          costaArticlePhysicalHoleShiftedInteriorPairingDensity hHM ε hε α v w q
          ∂costaPhysicalHoleFlatAreaMeasure ε := by
    apply integral_congr_ae
    filter_upwards with q
    exact costaArticlePhysicalHoleShiftedInteriorPairingDensity_add_left
      hHM ε hε α u v w q
  have hBoundary :
      (∫ q, costaArticlePhysicalHoleShiftedBoundaryPairingDensity
        hHM ε hε hεatlas α (u + v) w q ∂
          costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas) =
        ∫ q, costaArticlePhysicalHoleShiftedBoundaryPairingDensity
          hHM ε hε hεatlas α u w q +
          costaArticlePhysicalHoleShiftedBoundaryPairingDensity
            hHM ε hε hεatlas α v w q ∂
          costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas := by
    apply integral_congr_ae
    filter_upwards with q
    exact costaArticlePhysicalHoleShiftedBoundaryPairingDensity_add_left
      hHM ε hε hεatlas α u v w q
  rw [hInterior, hBoundary,
    integral_add hInteriorU hInteriorV,
    integral_add hBoundaryU hBoundaryV]
  ring

/-- Real homogeneity of the actual shifted Costa pairing in its first source. -/
theorem costaArticlePhysicalHoleShiftedPairing_smul_left
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (α : ℝ≥0) (c : ℝ)
    (u v : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α (c • u) v =
      c * costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α u v := by
  unfold costaArticlePhysicalHoleShiftedPairing
  have hInterior :
      (∫ q, costaArticlePhysicalHoleShiftedInteriorPairingDensity
        hHM ε hε α (c • u) v q ∂costaPhysicalHoleFlatAreaMeasure ε) =
        c * ∫ q, costaArticlePhysicalHoleShiftedInteriorPairingDensity
          hHM ε hε α u v q ∂costaPhysicalHoleFlatAreaMeasure ε := by
    calc
      _ = ∫ q, c * costaArticlePhysicalHoleShiftedInteriorPairingDensity
          hHM ε hε α u v q ∂costaPhysicalHoleFlatAreaMeasure ε := by
        apply integral_congr_ae
        filter_upwards with q
        exact costaArticlePhysicalHoleShiftedInteriorPairingDensity_smul_left
          hHM ε hε α c u v q
      _ = _ := integral_const_mul _ _
  have hBoundary :
      (∫ q, costaArticlePhysicalHoleShiftedBoundaryPairingDensity
        hHM ε hε hεatlas α (c • u) v q ∂
          costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas) =
        c * ∫ q, costaArticlePhysicalHoleShiftedBoundaryPairingDensity
          hHM ε hε hεatlas α u v q ∂
          costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas := by
    calc
      _ = ∫ q, c * costaArticlePhysicalHoleShiftedBoundaryPairingDensity
          hHM ε hε hεatlas α u v q ∂
          costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas := by
        apply integral_congr_ae
        filter_upwards with q
        exact costaArticlePhysicalHoleShiftedBoundaryPairingDensity_smul_left
          hHM ε hε hεatlas α c u v q
      _ = _ := integral_const_mul _ _
  rw [hInterior, hBoundary]
  ring

theorem costaArticlePhysicalHoleShiftedPairing_symm_aux
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α u v =
      costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α v u := by
  unfold costaArticlePhysicalHoleShiftedPairing
  congr 1
  · apply integral_congr_ae
    filter_upwards with q
    simp only [costaArticlePhysicalHoleShiftedInteriorPairingDensity]
    ring
  · apply integral_congr_ae
    filter_upwards with q
    simp only [costaArticlePhysicalHoleShiftedBoundaryPairingDensity]
    ring

/-- Additivity in the second source follows from the proved symmetry and
first-source additivity. -/
theorem costaArticlePhysicalHoleShiftedPairing_add_right
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (α : ℝ≥0)
    (u v w : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α u (v + w) =
    costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α u v +
        costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α u w := by
  calc
    _ = costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α (v + w) u :=
      costaArticlePhysicalHoleShiftedPairing_symm_aux hHM ε hε hεatlas α u (v + w)
    _ = costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α v u +
        costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α w u :=
      costaArticlePhysicalHoleShiftedPairing_add_left hHM ε hε hεatlas α v w u
    _ = costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α u v +
        costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α u w := by
      rw [costaArticlePhysicalHoleShiftedPairing_symm_aux hHM ε hε hεatlas α v u,
        costaArticlePhysicalHoleShiftedPairing_symm_aux hHM ε hε hεatlas α w u]

/-- Real homogeneity in the second source follows from the proved symmetry
and first-source homogeneity. -/
theorem costaArticlePhysicalHoleShiftedPairing_smul_right
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (α : ℝ≥0) (c : ℝ)
    (u v : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α u (c • v) =
      c • costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α u v := by
  calc
    _ = costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α (c • v) u :=
      costaArticlePhysicalHoleShiftedPairing_symm_aux hHM ε hε hεatlas α u (c • v)
    _ = c * costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α v u :=
      costaArticlePhysicalHoleShiftedPairing_smul_left hHM ε hε hεatlas α c v u
    _ = c * costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α u v := by
      rw [costaArticlePhysicalHoleShiftedPairing_symm_aux hHM ε hε hεatlas α v u]
    _ = c • costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α u v := by
      simp only [smul_eq_mul]

/-- The actual shifted-energy pairing, bundled as a real bilinear form on the
article's derivative-compatible physical-hole source space. -/
def costaArticlePhysicalHoleShiftedBilinForm
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (α : ℝ≥0) :
    LinearMap.BilinForm ℝ (CostaPhysicalHoleWeightedSource hHM ε hε α) :=
  LinearMap.mk₂ ℝ
    (costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α)
    (fun u v w => costaArticlePhysicalHoleShiftedPairing_add_left
      hHM ε hε hεatlas α u v w)
    (fun c u v => by
      simpa only [smul_eq_mul] using costaArticlePhysicalHoleShiftedPairing_smul_left
        hHM ε hε hεatlas α c u v)
    (fun u v w => costaArticlePhysicalHoleShiftedPairing_add_right
      hHM ε hε hεatlas α u v w)
    (fun c u v => costaArticlePhysicalHoleShiftedPairing_smul_right
      hHM ε hε hεatlas α c u v)

@[simp]
theorem costaArticlePhysicalHoleShiftedBilinForm_apply
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaArticlePhysicalHoleShiftedBilinForm hHM ε hε hεatlas α u v =
    costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α u v := rfl

/-- The bundled source-level variational form is symmetric. -/
theorem costaArticlePhysicalHoleShiftedBilinForm_symm
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaArticlePhysicalHoleShiftedBilinForm hHM ε hε hεatlas α u v =
      costaArticlePhysicalHoleShiftedBilinForm hHM ε hε hεatlas α v u := by
  rw [costaArticlePhysicalHoleShiftedBilinForm_apply,
    costaArticlePhysicalHoleShiftedBilinForm_apply]
  exact costaArticlePhysicalHoleShiftedPairing_symm_aux hHM ε hε hεatlas α u v


/-- On the diagonal the polarized pairing is exactly the shifted interior
energy plus the article Robin energy on the genuine frontier. -/
theorem costaArticlePhysicalHoleShiftedPairing_self_eq_energy
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α u u =
      costaArticlePhysicalHoleShiftedInteriorEnergy hHM ε hε α u +
        costaArticlePhysicalHoleRobinBoundaryEnergy hHM ε hε hεatlas α u := by
  unfold costaArticlePhysicalHoleShiftedPairing
  congr 1
  · apply integral_congr_ae
    filter_upwards with q
    rw [costaArticlePhysicalHoleShiftedInteriorPairingDensity,
      costaArticlePhysicalHoleShiftedDensity]
    have hgrad := Complex.orthonormalBasisOneI.norm_dual (u.val.2.1 q)
    have hgrad' : ‖u.val.2.1 q‖ ^ 2 =
        (u.val.2.1 q 1) ^ 2 + (u.val.2.1 q Complex.I) ^ 2 := by
      simpa [Complex.coe_orthonormalBasisOneI] using hgrad
    rw [costaPhysicalHoleWeightedSourceValue_apply, hgrad']
    ring
  · apply integral_congr_ae
    filter_upwards with q
    rw [costaArticlePhysicalHoleShiftedBoundaryPairingDensity,
      costaArticleRobinBoundaryQuadraticDensity]
    ring

/-- The actual shifted pairing controls the flat article `H¹` energy of each
source. The estimate is on the true geometric carrier and uses the actual
Robin trace form. -/
theorem costaArticlePhysicalHoleShiftedPairing_coercive
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaArticlePhysicalHoleH1Energy hHM ε hε α u ≤
      costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α u u := by
  rw [costaArticlePhysicalHoleShiftedPairing_self_eq_energy]
  exact costaArticlePhysicalHoleShiftedEnergy_controls_h1
    hHM ε hε hεatlas α u

/-- The bundled source-level variational form controls the flat coordinate
`H¹` energy on the actual physical-hole carrier. -/
theorem costaArticlePhysicalHoleShiftedBilinForm_controls_h1
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaArticlePhysicalHoleH1Energy hHM ε hε α u ≤
      costaArticlePhysicalHoleShiftedBilinForm hHM ε hε hεatlas α u u := by
  rw [costaArticlePhysicalHoleShiftedBilinForm_apply]
  exact costaArticlePhysicalHoleShiftedPairing_coercive hHM ε hε hεatlas α u

end SteklovLean.Costa
