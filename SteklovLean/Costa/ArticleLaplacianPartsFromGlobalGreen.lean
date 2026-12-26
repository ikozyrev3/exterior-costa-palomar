module

public import SteklovLean.Costa.ArticleGreenLaplacian
public import SteklovLean.Costa.PhysicalBoundaryFlux
public import SteklovLean.Costa.PhysicalHoleGlobalGreen

@[expose] public section

/-! The actual full-carrier Green flux implies the article's LaplacianParts
identity on the same Costa source and target carriers. -/

noncomputable section
set_option maxHeartbeats 5000000
set_option linter.style.haveILetI false
namespace SteklovLean.Costa

open MeasureTheory
open scoped NNReal

/-- The proved full-carrier flux identity gives the exact integration by parts
formula for the actual weighted Costa source. The conclusion retains the
physical-hole carrier, flat-area measure, intrinsic boundary measure, actual
Jacobi Laplacian, and actual conormal readings. -/
theorem costaArticlePhysicalHoleLaplacianParts_of_globalGreen
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, ∃ hε₀atlas : ε₀ ≤ costaBoundaryAtlasRadius hHM,
      0 < ε₀ ∧
      ∀ (ε : ℝ) (hε : 0 < ε) (hεsmall : ε < ε₀)
        (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
        costaArticlePhysicalHoleLaplacianParts hHM ε hε
          (hεsmall.trans_le hε₀atlas) α u := by
  obtain ⟨ε₀, hε₀atlas, hε₀, hgreen⟩ :=
    costaPhysicalHoleFlatAreaMeasure_integral_eq_boundaryGreenPairing hHM
  refine ⟨ε₀, hε₀atlas, hε₀, ?_⟩
  intro ε hε hεsmall α u v
  let hεatlas : ε < costaBoundaryAtlasRadius hHM := hεsmall.trans_le hε₀atlas
  let μ := costaPhysicalHoleFlatAreaMeasure ε
  let ν := costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas
  let D : CostaPhysicalHoleCarrier ε → ℝ := fun q =>
    u.val.2.1 q 1 * v.val.2.1 q 1 +
      u.val.2.1 q Complex.I * v.val.2.1 q Complex.I
  let V : CostaPhysicalHoleCarrier ε → ℝ :=
    costaPhysicalHoleWeightedSourceValue hHM ε hε α v
  let L : CostaPhysicalHoleCarrier ε → ℝ := fun q =>
    costaPhysicalHoleHolderTargetToContinuous hHM ε hε α
      (costaWeightedHoleLaplacian hHM ε hε α u) q
  have hU1 : Continuous (fun q : CostaPhysicalHoleCarrier ε => u.val.2.1 q 1) :=
    u.val.2.1.continuous.clm_apply continuous_const
  have hV1 : Continuous (fun q : CostaPhysicalHoleCarrier ε => v.val.2.1 q 1) :=
    v.val.2.1.continuous.clm_apply continuous_const
  have hUI : Continuous (fun q : CostaPhysicalHoleCarrier ε => u.val.2.1 q Complex.I) :=
    u.val.2.1.continuous.clm_apply continuous_const
  have hVI : Continuous (fun q : CostaPhysicalHoleCarrier ε => v.val.2.1 q Complex.I) :=
    v.val.2.1.continuous.clm_apply continuous_const
  have hD : Continuous D := by
    dsimp [D]
    exact (hU1.mul hV1).add (hUI.mul hVI)
  have hV : Continuous V :=
    costaPhysicalHoleWeightedSourceValue_continuous hHM ε hε α v
  have hL : Continuous L :=
    (costaPhysicalHoleHolderTargetToContinuous hHM ε hε α
      (costaWeightedHoleLaplacian hHM ε hε α u)).continuous
  letI : IsFiniteMeasure μ := costaPhysicalHoleFlatAreaMeasure_isFinite ε
  letI : IsFiniteMeasure ν :=
    costaPhysicalHoleBoundaryRiemannianMeasure_isFinite hHM ε hε hεatlas
  have hDint : Integrable D μ :=
    hD.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hVLint : Integrable (fun q => V q * L q) μ :=
    (hV.mul hL).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgreen' := hgreen ε hε hεsmall α u v
  change (∫ q, D q + V q * L q ∂μ) =
    ∫ q, costaWeightedSourceBoundaryFlatNormalReading hHM ε hε α u q *
      costaWeightedSourceBoundaryValue hHM ε hε α v q ∂ν at hgreen'
  have hsplit := integral_add hDint hVLint
  rw [hsplit] at hgreen'
  have hflux := costaPhysicalHoleBoundary_conformalFluxIntegral_eq_flat
    hHM ε hε hεatlas α u v
  have hproduct : (∫ q, V q * L q ∂μ) = ∫ q, L q * V q ∂μ := by
    apply integral_congr_ae
    filter_upwards with q
    dsimp [V, L]
    ring
  change (∫ q, D q ∂μ) =
    -(∫ q, L q * V q ∂μ) +
      ∫ q, Real.exp (costaConformalLogFactor
          (costaPhysicalBoundaryToRegular hHM ε hεatlas q)) *
        costaWeightedSourceBoundaryMNormalReading hHM ε hε hεatlas α u q *
        costaWeightedSourceBoundaryValue hHM ε hε α v q ∂ν
  rw [hproduct] at hgreen'
  linarith [hgreen', hflux]

/-- For every sufficiently small actual physical hole, the full-carrier
Green identity holds for the article's Jacobi and Robin operator readings.
This composes the geometric flux theorem with the exact LaplacianParts
adapter, without assuming a Green identity for the source. -/
theorem costaArticlePhysicalHoleGreenIdentity_of_globalGreen
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∃ hε₀normal : ε₀ ≤ costaBoundaryNormalRadius hHM,
      ∀ (ε : ℝ) (hε : 0 < ε) (hεsmall : ε < ε₀)
        (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
        let hεnormal : ε < costaBoundaryNormalRadius hHM := hεsmall.trans_le hε₀normal
        let hεatlas : ε < costaBoundaryAtlasRadius hHM :=
          hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
        costaArticlePhysicalHoleGreenIdentity hHM ε hε hεatlas
          α u (costaWeightedHoleJacobiContinuousOperator hHM ε hε α u)
            (costaWeightedSourceBoundaryRobinContinuousOperator hHM ε hε hεnormal α u) := by
  obtain ⟨εg, hεgatlas, hεg, hparts⟩ :=
    costaArticlePhysicalHoleLaplacianParts_of_globalGreen hHM
  let ε₀ := min εg (costaBoundaryNormalRadius hHM / 2)
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hεg (half_pos (costaBoundaryNormalRadius_pos hHM))
  have hε₀normal : ε₀ ≤ costaBoundaryNormalRadius hHM := by
    dsimp [ε₀]
    exact (min_le_right _ _).trans (half_le_self (costaBoundaryNormalRadius_pos hHM).le)
  refine ⟨ε₀, hε₀, hε₀normal, ?_⟩
  intro ε hε hεsmall α u
  have hεg' : ε < εg := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεnormal : ε < costaBoundaryNormalRadius hHM := hεsmall.trans_le hε₀normal
  have hεatlas : ε < costaBoundaryAtlasRadius hHM :=
    hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  have hparts' := hparts ε hε hεg' α u
  change costaArticlePhysicalHoleGreenIdentity hHM ε hε hεatlas α u
    (costaWeightedHoleJacobiContinuousOperator hHM ε hε α u)
    (costaWeightedSourceBoundaryRobinContinuousOperator hHM ε hε hεnormal α u)
  exact costaArticlePhysicalHoleGreenIdentity_of_laplacianParts
    hHM ε hε hεnormal α u hparts'

end SteklovLean.Costa


