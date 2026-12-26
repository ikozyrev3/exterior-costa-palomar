module

public import SteklovLean.Costa.ActualGTInteriorSchauderApplication
public import SteklovLean.Costa.ExternalInteriorSchauder

@[expose] public section

/-! Apply the explicitly named interior Schauder premise to the genuine
center-weight-normalized Costa source on its canonical unit-disk chart. -/

noncomputable section
set_option maxHeartbeats 4000000
namespace SteklovLean.Costa

open Metric Complex Laplacian
open scoped NNReal Laplacian

/-- Extend points of the open unit disk to a total map, choosing its center
outside the disk. This only totalizes coefficient and source functions, as the interior estimate requires; all estimates are restricted to the open disk. -/
noncomputable def costaUnitDiskRetraction (z : ℂ) : Metric.ball (0 : ℂ) 1 := by
  classical
  exact if hz : z ∈ Metric.ball (0 : ℂ) 1 then ⟨z, hz⟩ else 0

lemma costaUnitDiskRetraction_coe (y : Metric.ball (0 : ℂ) 1) :
    costaUnitDiskRetraction (y : ℂ) = y := by
  apply Subtype.ext
  simp [costaUnitDiskRetraction, y.property]


theorem costaActualGT_interior_chart_schauder_of_weight_ratio
    (hGT : GilbargTrudinger1983InteriorSchauder)
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (α : ℝ≥0) (hα : α ≤ 1) (hαpos : 0 < α) (hαlt1 : α < 1) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ ε : ℝ, (hε : 0 < ε) →
        (hεscale : ε < costaArticleScaleRadius hHM) →
        (hερ : ε < costaWeightedSourceValueHolderRadius hHM) →
        ∀ u : CostaPhysicalHoleWeightedSource hHM ε hε α,
        ∀ q : CostaPhysicalHoleCarrier ε,
        ∀ η : ℝ, 0 < η → η ≤ 1 →
        (1 + η) * ε ≤ costaPhysicalHoleWeight hHM ε q →
      ∃ chart : Metric.ball (0 : ℂ) 1 → Metric.ball q
        (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η * costaPhysicalHoleWeight hHM ε q),
        Function.Surjective chart ∧
        (∀ y z, dist (chart y) (chart z) =
          (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
            costaPhysicalHoleWeight hHM ε q) * dist y z) ∧
        (∀ y, ((chart y).val : CostaParameterTorus) = costaTorusProjection
          (Quotient.out q.val +
            (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
              costaPhysicalHoleWeight hHM ε q) • (y : ℂ))) ∧
        costaGTInteriorSchauderConclusion α C
          (Real.toNNReal ((9 / 8 : ℝ) * ‖u.val.1‖))
          (Real.toNNReal ((costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η) ^ 2 *
            ((8 / 7 : ℝ) *
              ‖costaWeightedHoleJacobi hHM ε hε hερ α hα u‖)))
          (Real.toNNReal ((8 / 7 : ℝ) ^ (1 + (α : ℝ)) *
              ‖costaWeightedHoleJacobi hHM ε hε hερ α hα u‖ *
              (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η) ^ (α : ℝ)) *
            ‖(costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η) ^ 2‖₊)
          (fun z : ℂ => (costaPhysicalHoleWeight hHM ε q)⁻¹ *
            openLiftReading (costaPhysicalHoleInteriorLift ε)
              (costaPhysicalHoleInteriorReading ε)
              (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
                u.val.1)
              (Quotient.out q.val +
                (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
                  costaPhysicalHoleWeight hHM ε q) • z)) := by
  let δbound : ℝ := costaActualGTInteriorJacobiBallScale hHM
  let W : ℝ := 3 * costaArticleScaleRadius hHM
  let R : ℝ := δbound * W
  let coefficientSup : ℝ≥0 := Real.toNNReal
    (R ^ 2 * costaCompactifiedPotentialSup)
  let coefficientHolder : ℝ≥0 := Real.toNNReal
    (R ^ 2 * (nnHolderNorm α costaCompactifiedPotential : ℝ) *
      R ^ (α : ℝ))
  obtain ⟨C, hC, hEstimate⟩ :=
    hGT α hαpos hαlt1 coefficientSup coefficientHolder
  refine ⟨C, hC, ?_⟩
  intro ε hε hεscale hερ u q η hη hη1 hweightRatio
  let δ : ℝ := costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η
  let w := costaPhysicalHoleWeight hHM ε
  let r := δ * w q
  let z₀ := Quotient.out q.val
  let S := costaPhysicalHoleInteriorLift ε
  let π := costaPhysicalHoleInteriorReading ε
  let f := openLiftReading S π (localWeightedHolderScalarMultiplier w u.val.1)
  let J := costaWeightedHoleJacobiContinuousOperator hHM ε hε α u
  let target := costaWeightedHoleJacobi hHM ε hε hερ α hα u
  let g : ℂ → ℝ := fun z => (w q)⁻¹ * f (z₀ + r • z)
  let rep := costaUnitDiskRetraction
  obtain ⟨chart, hchartSurj, hchartDistance, hJholder, hwJsup,
      hwJholder, hVsup, hVholder, hEquations, hchartFormula⟩ :=
    costaWeightedHoleJacobi_unit_disk_chart_holder_of_weight_ratio
      hHM ε hε hεscale hερ α hα u q η hη hη1 hweightRatio
  have hchartHessianHolder : HolderWith
      (Real.toNNReal ((8 / 7 : ℝ) ^ (1 + (α : ℝ)) * ‖u‖ *
        δ ^ (2 + (α : ℝ)))) α
      (fun y : Metric.ball (0 : ℂ) 1 => iteratedFDeriv ℝ 2 g (y : ℂ)) := by
    simpa [g, f, S, π, w, δ, r, z₀] using
      costaActualGT_normalized_chart_hessian_holder_of_weight_ratio
        hHM ε hε hεscale hερ α hα u q η hη hη1 hweightRatio
        chart hchartDistance hchartFormula
  have hwq : 0 < w q := costaPhysicalHoleWeight_pos hHM ε hε q
  have hδ : 0 < δ := by
    have hden : 0 < 1 + η := by linarith
    have hscale : 0 < costaActualGTInteriorWeightBallScale hHM := by
      dsimp [costaActualGTInteriorWeightBallScale]
      positivity [costaArticleScaleRadius_pos hHM]
    have hfrac : 0 < η / (1 + η) := div_pos hη hden
    dsimp [δ, costaActualGTInteriorJacobiBallScaleOfWeightRatio]
    apply lt_min
    · exact mul_pos (mul_pos (by norm_num) hscale) hfrac
    · positivity
  have hr : 0 < r := mul_pos hδ hwq
  have hW : 0 < W := by
    dsimp [W]
    positivity [costaArticleScaleRadius_pos hHM]
  have hδbound : 0 < δbound := by
    have hS : 0 < costaActualGTInteriorWeightBallScale hHM := by
      dsimp [costaActualGTInteriorWeightBallScale]
      positivity [costaArticleScaleRadius_pos hHM]
    dsimp [δbound, costaActualGTInteriorJacobiBallScale]
    apply lt_min
    · exact hS
    · positivity
  have hR : 0 < R := mul_pos hδbound hW
  have hwUpper : w q ≤ W := by
    simpa [w, W] using costaPhysicalHoleWeight_upper_bound hHM ε q
  have hδle : δ ≤ δbound := by
    have hden : 0 < 1 + η := by linarith
    have hfrac : η / (1 + η) ≤ 1 / 2 := by
      apply (div_le_iff₀ hden).2
      nlinarith
    have hS : 0 ≤ costaActualGTInteriorWeightBallScale hHM := by
      dsimp [costaActualGTInteriorWeightBallScale]
      positivity [costaArticleScaleRadius_pos hHM]
    have hfirst : 2 * costaActualGTInteriorWeightBallScale hHM *
        (η / (1 + η)) ≤ costaActualGTInteriorWeightBallScale hHM := by
      calc
        2 * costaActualGTInteriorWeightBallScale hHM * (η / (1 + η)) ≤
            2 * costaActualGTInteriorWeightBallScale hHM * (1 / 2) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = costaActualGTInteriorWeightBallScale hHM := by ring
    dsimp [δ, δbound, costaActualGTInteriorJacobiBallScaleOfWeightRatio,
      costaActualGTInteriorJacobiBallScale]
    exact min_le_min hfirst le_rfl
  have hrR : r ≤ R := by
    dsimp [r, R]
    calc
      δ * w q ≤ δbound * w q :=
        mul_le_mul_of_nonneg_right hδle hwq.le
      _ ≤ δbound * W := mul_le_mul_of_nonneg_left hwUpper hδbound.le
  have hpointInterior (y : Metric.ball (0 : ℂ) 1) :
      z₀ + r • (y : ℂ) ∈ S := by
    have hinside := costaWeightedHoleJacobi_unit_scale_holder_bound_of_weight_ratio
      hHM ε hε hεscale hερ α hα u q (chart y).val (chart y).val
      η hη hη1 hweightRatio
      (by simpa only [Metric.mem_ball] using (chart y).property)
      (by simpa only [Metric.mem_ball] using (chart y).property)
    change costaTorusProjection (z₀ + r • (y : ℂ)) ∈
      interior (costaPhysicalHoleDomain ε)
    rw [← hchartFormula y]
    exact hinside.1
  have hF : ContDiffOn ℝ 2 f S := by
    dsimp [f, S, π, w]
    exact costaPhysicalHoleWeightedSource_contDiffOn hHM ε hε α u
  have hAffine : ContDiff ℝ 2 (fun z : ℂ => z₀ + r • z) := by
    exact contDiff_const.add (r • ContinuousLinearMap.id ℝ ℂ).contDiff
  have hPullback : ContDiffOn ℝ 2 (fun z : ℂ => f (z₀ + r • z))
      (Metric.ball (0 : ℂ) 1) := by
    apply hF.comp hAffine.contDiffOn
    intro y hy
    exact hpointInterior ⟨y, hy⟩
  have hgC2 : ContDiffOn ℝ 2 g (Metric.ball (0 : ℂ) 1) := by
    dsimp [g]
    simpa only [smul_eq_mul, Complex.real_smul] using
      hPullback.const_smul ((w q)⁻¹)
  let coefficient : ℂ → ℝ := fun z =>
    r ^ 2 * costaPhysicalHolePotential ε (chart (rep z)).val
  let source : ℂ → ℝ := fun z =>
    δ ^ 2 * w q * J (chart (rep z)).val
  let sourceSup : ℝ≥0 := Real.toNNReal
    (δ ^ 2 * ((8 / 7 : ℝ) * ‖target‖))
  let sourceHolder : ℝ≥0 :=
    Real.toNNReal ((8 / 7 : ℝ) ^ (1 + (α : ℝ)) * ‖target‖ *
      δ ^ (α : ℝ)) * ‖δ ^ 2‖₊
  let solutionHolder : ℝ≥0 := Real.toNNReal
    ((8 / 7 : ℝ) ^ (1 + (α : ℝ)) * ‖u‖ *
      δ ^ (2 + (α : ℝ)))
  let solutionSup : ℝ≥0 := Real.toNNReal ((9 / 8 : ℝ) * ‖u.val.1‖)
  have hCoefficientHolderActual : HolderWith
      (Real.toNNReal (r ^ 2 * (nnHolderNorm α
        costaCompactifiedPotential : ℝ) * r ^ (α : ℝ))) α
      (fun y : Metric.ball (0 : ℂ) 1 => coefficient y) := by
    simpa [coefficient, rep, costaUnitDiskRetraction_coe,
      r, δ, w] using hVholder
  have hpotentialHolderNonneg :
      0 ≤ (nnHolderNorm α costaCompactifiedPotential : ℝ) :=
    NNReal.coe_nonneg _
  have hRpow : r ^ (α : ℝ) ≤ R ^ (α : ℝ) :=
    Real.rpow_le_rpow hr.le hrR (NNReal.coe_nonneg α)
  have hrSq : r ^ 2 ≤ R ^ 2 := by
    nlinarith [sq_nonneg (R - r)]
  have hholderControl :
      r ^ 2 * (nnHolderNorm α costaCompactifiedPotential : ℝ) *
        r ^ (α : ℝ) ≤
      R ^ 2 * (nnHolderNorm α costaCompactifiedPotential : ℝ) *
        R ^ (α : ℝ) := by
    calc
      _ ≤ (R ^ 2 * (nnHolderNorm α
          costaCompactifiedPotential : ℝ)) * r ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hrSq hpotentialHolderNonneg)
          (Real.rpow_nonneg hr.le _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hRpow
        (mul_nonneg (sq_nonneg R) hpotentialHolderNonneg)
  have hholderCoefficientLE :
      Real.toNNReal (r ^ 2 * (nnHolderNorm α
        costaCompactifiedPotential : ℝ) * r ^ (α : ℝ)) ≤ coefficientHolder := by
    apply Real.toNNReal_le_toNNReal
    exact hholderControl
  have hCoefficientHolder : HolderWith coefficientHolder α
      (fun y : Metric.ball (0 : ℂ) 1 => coefficient y) := by
    intro y z
    calc
      _ ≤ (Real.toNNReal (r ^ 2 * (nnHolderNorm α
          costaCompactifiedPotential : ℝ) * r ^ (α : ℝ)) : ℝ≥0) *
            edist y z ^ (α : ℝ) := hCoefficientHolderActual y z
      _ ≤ (coefficientHolder : ℝ≥0) * edist y z ^ (α : ℝ) := by
        gcongr
  have hSourceHolder : HolderWith sourceHolder α
      (fun y : Metric.ball (0 : ℂ) 1 => source y) := by
    have hscaled := hwJholder.smul (δ ^ 2)
    unfold HolderWith at hscaled ⊢
    intro y z
    simpa [source, sourceHolder, rep, costaUnitDiskRetraction_coe,
      δ, w, target, J, mul_assoc, edist_dist] using hscaled y z
  have hCoefficientSup : ∀ y : Metric.ball (0 : ℂ) 1,
      ‖coefficient y‖ ≤ (coefficientSup : ℝ) := by
    intro y
    have hactual : ‖coefficient y‖ ≤
        (Real.toNNReal (r ^ 2 * costaCompactifiedPotentialSup) : ℝ) := by
      have hnonneg : 0 ≤ r ^ 2 * costaCompactifiedPotentialSup := by
        positivity [costaCompactifiedPotentialSup_nonneg]
      rw [Real.coe_toNNReal _ hnonneg]
      simpa [coefficient, rep, costaUnitDiskRetraction_coe, r, δ, w] using hVsup y
    have hsupControl : r ^ 2 * costaCompactifiedPotentialSup ≤
        R ^ 2 * costaCompactifiedPotentialSup :=
      mul_le_mul_of_nonneg_right hrSq costaCompactifiedPotentialSup_nonneg
    have hactualToUniform :
        Real.toNNReal (r ^ 2 * costaCompactifiedPotentialSup) ≤ coefficientSup := by
      apply Real.toNNReal_le_toNNReal
      exact hsupControl
    calc
      _ ≤ (Real.toNNReal (r ^ 2 * costaCompactifiedPotentialSup) : ℝ) := hactual
      _ ≤ (coefficientSup : ℝ) := by exact_mod_cast hactualToUniform
  have hSourceSup : ∀ y : Metric.ball (0 : ℂ) 1,
      ‖source y‖ ≤ (sourceSup : ℝ) := by
    intro y
    have hnonneg : 0 ≤ δ ^ 2 * ((8 / 7 : ℝ) * ‖target‖) := by positivity
    rw [Real.coe_toNNReal _ hnonneg]
    have h := hwJsup y
    have hsq : 0 ≤ δ ^ 2 := sq_nonneg δ
    have heq : source y = δ ^ 2 * (w q * J (chart y).val) := by
      simp [source, rep, costaUnitDiskRetraction_coe, δ, w, J, mul_assoc]
    rw [heq, norm_mul, Real.norm_eq_abs, abs_of_nonneg hsq]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg δ)
  have hSolutionSup : ∀ y : Metric.ball (0 : ℂ) 1,
      ‖g y‖ ≤ (solutionSup : ℝ) := by
    intro y
    have hnonneg : 0 ≤ (9 / 8 : ℝ) * ‖u.val.1‖ := by positivity
    rw [Real.coe_toNNReal _ hnonneg]
    exact (hEquations y).2.2
  have hEquation : ∀ y : Metric.ball (0 : ℂ) 1,
      Δ g y + coefficient y * g y = source y := by
    intro y
    have heq := (hEquations y).2.1
    simpa [g, coefficient, source, rep, costaUnitDiskRetraction_coe,
      δ, r, w, z₀, f, S, π, J, mul_assoc] using heq
  refine ⟨chart, hchartSurj, hchartDistance, hchartFormula, ?_⟩
  exact hEstimate g coefficient source solutionSup sourceSup sourceHolder
    solutionHolder hgC2 hchartHessianHolder hCoefficientHolder hCoefficientSup
    hSourceHolder hSourceSup hSolutionSup hEquation

end SteklovLean.Costa
