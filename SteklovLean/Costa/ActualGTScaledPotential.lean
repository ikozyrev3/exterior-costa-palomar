module

public import SteklovLean.Costa.ActualGTScaledCoefficients
public import SteklovLean.Costa.ActualGTSourceHolder

@[expose] public section

/-! Uniform Holder and supremum controls for the actual compactified Jacobi
potential after the article-to-GT rescaling. -/

noncomputable section
namespace SteklovLean.Costa

open Set Metric
open scoped NNReal ContDiff Topology

/-- The potential term in the actual article-coordinate GT equation, including
the physical frame scale and the final GT dilation. -/
def costaGTScaledJacobiPotential
    (γ : ℝ → ℂ) (t₀ ε ρ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀) : CostaGTPlane → ℝ :=
  fun p => (ρ * ‖deriv γ t₀‖) ^ 2 * (ε / Real.pi) ^ 2 *
    costaCompactifiedPotentialCover (costaGTPhysicalArticleMap γ t₀ ε ρ c p)

/-- One exponent-dependent bound valid for the compactified potential on every
actual GT chart and every admissible article scale. -/
noncomputable def costaGTScaledPotentialUniformConstant
    (α : ℝ≥0) (hα : α ≤ 1) : ℝ≥0 :=
  Classical.choose (costaCompactifiedPotential_memHolder α hα) +
    ‖costaCompactC2ContinuousInclusion costaCompactPotentialScalar‖₊ + 1

/-- The compactified geometric potential has a uniform C⁰,α bound in every
actual scaled GT chart. The physical map, its speed and the scale restrictions
are the ones from the article; no extension of the potential or chart across
the physical boundary is assumed. -/
theorem costaGTActualScaledPotential_holder
    (ε ρ : ℝ) (hε : 0 < ε) (hεle : ε ≤ 1)
    (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8)
    (γ : ℝ → ℂ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hspeed : ‖deriv γ t₀‖ ≤ 2)
    (hgraphSlope : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
      ‖deriv c.graphFunction x‖ ≤ 1)
    (α : ℝ≥0) (hα : α ≤ 1) :
    0 < costaGTScaledPotentialUniformConstant α hα ∧
      HolderOnWith (costaGTScaledPotentialUniformConstant α hα) α
        (costaGTScaledJacobiPotential γ t₀ ε ρ c)
        costaGTOuterHalfSquare ∧
      ∀ p ∈ costaGTOuterHalfSquare,
        ‖costaGTScaledJacobiPotential γ t₀ ε ρ c p‖ ≤
          (costaGTScaledPotentialUniformConstant α hα : ℝ) := by
  let K : ℝ≥0 := Classical.choose (costaCompactifiedPotential_memHolder α hα)
  have hK : HolderWith K α costaCompactifiedPotential :=
    Classical.choose_spec (costaCompactifiedPotential_memHolder α hα)
  let B : ℝ≥0 :=
    ‖costaCompactC2ContinuousInclusion costaCompactPotentialScalar‖₊
  let M : ℝ≥0 := costaGTScaledPotentialUniformConstant α hα
  let scale : ℝ := (ρ * ‖deriv γ t₀‖) ^ 2 * (ε / Real.pi) ^ 2
  have hscaleNonneg : 0 ≤ scale := by
    dsimp [scale]
    positivity
  have hrhoSpeed : 0 ≤ ρ * ‖deriv γ t₀‖ ∧
      ρ * ‖deriv γ t₀‖ ≤ 1 / 4 := by
    constructor
    · positivity
    · nlinarith [hspeed]
  have hepsilonPi : 0 ≤ ε / Real.pi ∧ ε / Real.pi ≤ 1 / 3 := by
    constructor
    · positivity
    · apply (div_le_iff₀ Real.pi_pos).2
      nlinarith [Real.pi_gt_three]
  have hfirstSq : (ρ * ‖deriv γ t₀‖) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (1 / 4 - ρ * ‖deriv γ t₀‖)]
  have hsecondSq : (ε / Real.pi) ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (1 / 3 - ε / Real.pi)]
  have hscaleLeOne : scale ≤ 1 := by
    dsimp [scale]
    calc
      _ ≤ (1 / 4 : ℝ) ^ 2 * (1 / 3 : ℝ) ^ 2 :=
        mul_le_mul hfirstSq hsecondSq (sq_nonneg (ε / Real.pi)) (by positivity)
      _ ≤ 1 := by norm_num
  have hscaleNormLeOne : |scale| ≤ 1 := by
    rw [abs_of_nonneg hscaleNonneg]
    exact hscaleLeOne
  have hscaleNNLeOne : Real.toNNReal |scale| ≤ 1 := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (abs_nonneg scale)]
    exact hscaleNormLeOne
  have hpotentialBound (z : ℂ) :
      ‖costaCompactifiedPotentialCover z‖ ≤ (B : ℝ) := by
    have hcover : costaCompactifiedPotentialCover z =
        costaCompactifiedPotential (costaTorusProjection z) := by
      simpa [costaTorusProjection] using (costaCompactifiedPotential_coe z).symm
    rw [hcover]
    have hnorm :=
      (costaCompactC2ContinuousInclusion costaCompactPotentialScalar).norm_coe_le_norm
        (costaTorusProjection z)
    simpa [B, costaCompactC2ContinuousInclusion, costaCompactPotentialScalar] using hnorm
  have hphysical : LipschitzOnWith 1
      (costaGTPhysicalArticleMap γ t₀ ε ρ c) costaGTOuterHalfSquare :=
    costaGTPhysicalArticleMap_lipschitzOn ε ρ hε hεle hρ hρle γ t₀ c
      hspeed hgraphSlope
  have hpotentialCoverHolder : HolderOnWith K α costaCompactifiedPotentialCover Set.univ := by
    have h := (hK.holderOnWith Set.univ).comp
        (costaTorusProjection_lipschitz.holderWith.holderOnWith Set.univ)
        (by intro z hz; exact Set.mem_univ _)
    have hcoverEq : costaCompactifiedPotentialCover =
        fun z : ℂ => costaCompactifiedPotential (costaTorusProjection z) := by
      funext z
      simpa [costaTorusProjection] using (costaCompactifiedPotential_coe z).symm
    simpa [hcoverEq, Function.comp_def] using h
  have hpotentialPhysical : HolderOnWith K α
      (fun p : CostaGTPlane =>
        costaCompactifiedPotentialCover (costaGTPhysicalArticleMap γ t₀ ε ρ c p))
      costaGTOuterHalfSquare := by
    have h := hpotentialCoverHolder.comp hphysical.holderOnWith
      (by intro p hp; exact Set.mem_univ _)
    simpa [Function.comp_def] using h
  have hscaleLip : LipschitzWith (Real.toNNReal |scale|)
      (fun x : ℝ => scale * x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hcoe : (Real.toNNReal |scale| : ℝ) = |scale| :=
      Real.coe_toNNReal _ (abs_nonneg scale)
    rw [Real.dist_eq, Real.dist_eq, hcoe]
    calc
      |scale * x - scale * y| = |scale| * |x - y| := by
        rw [show scale * x - scale * y = scale * (x - y) by ring, abs_mul]
      _ ≤ |scale| * |x - y| := le_rfl
  have hscaledHolder : HolderOnWith (Real.toNNReal |scale| * K) α
      (costaGTScaledJacobiPotential γ t₀ ε ρ c) costaGTOuterHalfSquare := by
    have h := (hscaleLip.holderWith.holderOnWith Set.univ).comp hpotentialPhysical
      (by intro p hp; exact Set.mem_univ _)
    change HolderOnWith (Real.toNNReal |scale| * K) α
      (fun p : CostaGTPlane => scale * costaCompactifiedPotentialCover
        (costaGTPhysicalArticleMap γ t₀ ε ρ c p)) costaGTOuterHalfSquare
    simpa [Function.comp_def] using h
  have hKleM : K ≤ M := by
    dsimp [M, costaGTScaledPotentialUniformConstant, K, B]
    calc
      K ≤ K + B := le_add_of_nonneg_right (zero_le (a := B))
      _ ≤ K + B + 1 := le_add_of_nonneg_right (zero_le (a := (1 : ℝ≥0)))
  have hBleM : B ≤ M := by
    dsimp [M, costaGTScaledPotentialUniformConstant, K, B]
    calc
      _ ≤ Classical.choose (costaCompactifiedPotential_memHolder α hα) +
          ‖costaCompactC2ContinuousInclusion costaCompactPotentialScalar‖₊ :=
        le_add_of_nonneg_left (show 0 ≤
          Classical.choose (costaCompactifiedPotential_memHolder α hα) from zero_le)
      _ ≤ Classical.choose (costaCompactifiedPotential_memHolder α hα) +
          ‖costaCompactC2ContinuousInclusion costaCompactPotentialScalar‖₊ + 1 :=
        le_add_of_nonneg_right (zero_le (a := (1 : ℝ≥0)))
  have hscaledConst : Real.toNNReal |scale| * K ≤ M := by
    calc
      _ ≤ 1 * K :=
        mul_le_mul_of_nonneg_right hscaleNNLeOne (show 0 ≤ K from zero_le)
      _ = K := one_mul K
      _ ≤ M := hKleM
  have hMpos : 0 < M := by
    dsimp [M, costaGTScaledPotentialUniformConstant, K, B]
    positivity
  refine ⟨hMpos, hscaledHolder.mono_const hscaledConst, ?_⟩
  intro p hp
  calc
    ‖costaGTScaledJacobiPotential γ t₀ ε ρ c p‖ =
        |scale| * ‖costaCompactifiedPotentialCover
          (costaGTPhysicalArticleMap γ t₀ ε ρ c p)‖ := by
            change ‖scale * costaCompactifiedPotentialCover
              (costaGTPhysicalArticleMap γ t₀ ε ρ c p)‖ = _
            rw [norm_mul, Real.norm_eq_abs]
    _ ≤ 1 * (B : ℝ) :=
      mul_le_mul hscaleNormLeOne
        (hpotentialBound (costaGTPhysicalArticleMap γ t₀ ε ρ c p))
        (norm_nonneg _) (by norm_num)
    _ ≤ (M : ℝ) := by
      simpa only [one_mul] using
        (show (B : ℝ) ≤ (M : ℝ) by exact_mod_cast hBleM)

/-- The actual article radial-root family carries both the scaled flattened
operator controls and the scaled compactified Jacobi-potential controls on
the same chart. The speed estimate is transferred to the coefficient-family
root by uniqueness of the actual radial intersection. -/
theorem saddleRescaledSphereLevel_global_article_boundary_GT_scaled_operator_and_potential_controls
    (α : ℝ≥0) (hα : α ≤ 1) :
    ∃ C : ℝ≥0, 0 < C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ, ‖y‖ = 1 →
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          (∀ t : ℝ, radius (t + 2 * Real.pi) = radius t) ∧
          ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
          (∀ t : ℝ,
            saddleRescaledBoundaryArticleCoordinate ε radius y
              (t + 2 * Real.pi) = saddleRescaledBoundaryArticleCoordinate ε radius y t) ∧
          (∀ t : ℝ,
            radius t ∈ Ioo (1 / 2) (3 / 2) ∧
              ε • (radius t • saddleUnitCircleDirection y t) ∈
                saddleHorizontalChart.target ∧
              ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
                saddleGraphHeight
                  (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 ∧
              (1 / 2 : ℝ) ≤
                ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ∧
              ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) t‖ ≤ 2 ∧
              ‖iteratedDeriv 3 (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ≤ (C : ℝ)) ∧
          ∀ t₀ : ℝ,
            ∃ c : CostaBoundaryProjectionFlatteningChart
                (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀,
              (∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 8 →
                costaGTScaledFlattenedLaplacianControls
                  (Real.toNNReal ρ) α (32 * C + 4608) c.graphFunction) ∧
              (∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 8 →
                0 < costaGTScaledPotentialUniformConstant α hα ∧
                HolderOnWith (costaGTScaledPotentialUniformConstant α hα) α
                  (costaGTScaledJacobiPotential
                    (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀ ε ρ c)
                  costaGTOuterHalfSquare ∧
                ∀ p ∈ costaGTOuterHalfSquare,
                  ‖costaGTScaledJacobiPotential
                    (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀ ε ρ c p‖ ≤
                    (costaGTScaledPotentialUniformConstant α hα : ℝ)) := by
  obtain ⟨C, hC, εflat, hεflat, hflatFamily⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_GT_scaled_laplacian_coefficients_holder
      α hα
  obtain ⟨εspeed, hεspeed, hspeedFamily⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_speed_upper_bound
  obtain ⟨εroot, hεroot, hroot⟩ :=
    saddleRescaledSphereLevel_existsUnique_radial_root
  let ε₀ : ℝ := min εflat (min εspeed (min εroot (1 / 2)))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    positivity
  refine ⟨C, hC, ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  rcases lt_min_iff.mp hεsmall with ⟨hεflat', hεsmall⟩
  rcases lt_min_iff.mp hεsmall with ⟨hεspeed', hεsmall⟩
  rcases lt_min_iff.mp hεsmall with ⟨hεroot', hεhalf⟩
  have hεle : ε ≤ 1 := by linarith
  obtain ⟨radius, hradius, hperiod, hcurve, hcurvePeriod, hspec, hcharts⟩ :=
    hflatFamily ε hε hεflat' y hy
  obtain ⟨radiusSpeed, _hradiusSpeed, _hcurveSpeed, hspecSpeed, hspeedUpper⟩ :=
    hspeedFamily ε hε hεspeed' y hy
  have hradiusEq : radius = radiusSpeed := by
    funext t
    have hdirectionNorm : ‖saddleUnitCircleDirection y t‖ = 1 :=
      saddleUnitCircleDirection_norm hy t
    obtain ⟨_r, _hr, hunique⟩ :=
      hroot ε hε hεroot' (saddleUnitCircleDirection y t) hdirectionNorm
    rcases hspec t with ⟨hinterval, htarget, hsphere, _hspeed, _hsecond, _hthird⟩
    rcases hspecSpeed t with ⟨hintervalSpeed, htargetSpeed, hsphereSpeed⟩
    have hrootChart : radius t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radius t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
        ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 :=
      ⟨hinterval, htarget, hsphere⟩
    have hrootSpeed : radiusSpeed t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radiusSpeed t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
        ‖ε • (radiusSpeed t • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight (ε • (radiusSpeed t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 :=
      ⟨hintervalSpeed, htargetSpeed, hsphereSpeed⟩
    exact (hunique (radius t) hrootChart).trans
      (hunique (radiusSpeed t) hrootSpeed).symm
  have hcurveEq :
      saddleRescaledBoundaryArticleCoordinate ε radiusSpeed y =
        saddleRescaledBoundaryArticleCoordinate ε radius y := by
    rw [hradiusEq]
  have hcurveDerivEq := congrArg deriv hcurveEq
  have hspeedAt (t : ℝ) :
      ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ≤ 2 := by
    rw [← congrFun hcurveDerivEq t]
    exact hspeedUpper t
  refine ⟨radius, hradius, hperiod, hcurve, hcurvePeriod, hspec, ?_⟩
  intro t₀
  obtain ⟨c, hcoefficients⟩ := hcharts t₀
  refine ⟨c, ?_, ?_⟩
  · intro ρ hρ hρle
    exact hcoefficients ρ hρ hρle
  · intro ρ hρ hρle
    have hspeedLower : (1 / 2 : ℝ) ≤
        ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀‖ :=
      (hspec t₀).2.2.2.1
    have hcurveSecond : ∀ t : ℝ,
        ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) t‖ ≤ 2 :=
      fun t ↦ (hspec t).2.2.2.2.1
    have hSlope : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
        ‖deriv c.graphFunction x‖ ≤ 1 := by
      intro x hx
      exact c.graph_deriv_norm_le_one
        (saddleRescaledBoundaryArticleCoordinate ε radius y) hcurve hcurveSecond
        t₀ hspeedLower x hx
    exact costaGTActualScaledPotential_holder ε ρ hε hεle hρ hρle
      (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀ c (hspeedAt t₀)
      hSlope α hα

end SteklovLean.Costa


