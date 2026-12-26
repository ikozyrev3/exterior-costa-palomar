module

public import SteklovLean.Costa.ActualGTFlatEquation
public import SteklovLean.Costa.ActualGTHessianHolder
public import SteklovLean.Costa.ActualGTRobinPhysicalCurve
public import SteklovLean.Costa.ActualGTScaledPotential
public import SteklovLean.Costa.ActualGTScaledRobinData
public import SteklovLean.Costa.ActualGTScaledRobinVector
public import SteklovLean.Costa.ActualGTSourceSupBound
public import SteklovLean.Costa.ActualGTSourceTargetControls

@[expose] public section

/-! Assemble the actual chart solution and its individually proved GT
controls into one instance of the local oblique problem. The only
analytic premises of the constructor are the exact flattened equation
and the actual Robin trace identity. -/

noncomputable section
set_option maxHeartbeats 2000000
namespace SteklovLean.Costa

open Set Metric
open scoped NNReal ContDiff

/-- The six actual-data slots appearing on the right side of the flat GT
Schauder estimate. -/
def costaActualGTFlatObliqueDataSize {K : CostaGTFlatObliqueControls}
    (P : CostaGTFlatObliqueProblem K) : ℝ≥0 :=
  P.solutionSup + P.sourceSup + P.sourceHolder + P.boundarySup +
    P.boundaryDerivativeSup + P.boundaryDerivativeHolder

/-- Package the actual Costa chart fields as one flat GT oblique problem.
The coefficients, solution, forcing, potential, Robin datum and boundary
vector are the actual chart definitions. Every numerical input is an explicit
component estimate on those fields; no Schauder conclusion is assumed. -/
def costaActualGTFlatObliqueProblem_of_chart_estimates
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (hεle : ε ≤ 1)
    (hεscale : ε < costaArticleScaleRadius hHM)
    (hεtarget : ε < costaWeightedSourceValueHolderRadius hHM)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (radius : ℝ → ℝ) (y : ℂ)
    (hcurve : ContDiff ℝ ∞
      (saddleRescaledBoundaryArticleCoordinate ε radius y))
    (hsecond : ∀ t : ℝ,
      ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) t‖ ≤ 2)
    (hspeedLower : ∀ t : ℝ,
      (1 / 2 : ℝ) ≤
        ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖)
    (hspeedUpper : ∀ t : ℝ,
      ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ≤ 2)
    (t₀ ρ δ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart
      (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀)
    (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8)
    (hδ : 0 < δ) (hρeq : ρ = 16 * δ) (hδsmall : δ ≤ 1 / 128)
    (hclosed : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap
            (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀
            (ε / Real.pi) omega (x, r)) ↔ r ≤ c.graphFunction x))
    (hinterior : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε < (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap
            (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀
            (ε / Real.pi) omega (x, r)) ↔ r < c.graphFunction x))
    (H : ℝ≥0)
    (hcoeff : costaGTScaledFlattenedLaplacianControls
      (Real.toNNReal ρ) α H c.graphFunction)
    (Hβ₁ Hβ₂ Bβ₁ Bβ₂ : ℝ≥0) (μ : ℝ) (hμ : 0 < μ)
    (hβ₁ : HolderOnWith Hβ₁ α
      (costaGTScaledBeta1 ρ
        (costaGTActualFlattenedRobinBeta1 c.graphFunction
          (costaArticleRobinScaleOnTangentChart ε t₀
            (saddleRescaledBoundaryArticleCoordinate ε radius y) c)))
      costaGTBoundaryInterval)
    (hβ₂ : HolderOnWith Hβ₂ α
      (costaGTScaledBeta2 ρ
        (costaGTActualFlattenedRobinBeta2 c.graphFunction
          (costaArticleRobinScaleOnTangentChart ε t₀
            (saddleRescaledBoundaryArticleCoordinate ε radius y) c)))
      costaGTBoundaryInterval)
    (hβbounds : ∀ x ∈ costaGTBoundaryInterval,
      |costaGTScaledBeta1 ρ
          (costaGTActualFlattenedRobinBeta1 c.graphFunction
            (costaArticleRobinScaleOnTangentChart ε t₀
              (saddleRescaledBoundaryArticleCoordinate ε radius y) c)) x| ≤
          (Bβ₁ : ℝ) ∧
      |costaGTScaledBeta2 ρ
          (costaGTActualFlattenedRobinBeta2 c.graphFunction
            (costaArticleRobinScaleOnTangentChart ε t₀
              (saddleRescaledBoundaryArticleCoordinate ε radius y) c)) x| ≤
          (Bβ₂ : ℝ) ∧
      μ ≤ costaGTScaledBeta2 ρ
        (costaGTActualFlattenedRobinBeta2 c.graphFunction
          (costaArticleRobinScaleOnTangentChart ε t₀
            (saddleRescaledBoundaryArticleCoordinate ε radius y) c)) x)
    (b : ℝ → ℝ) (Z : ℝ) (hZ : 0 ≤ Z)
    (hbChart : ContDiffOn ℝ 1
      (fun x => b (c.parameterChart.symm x)) c.parameterChart.target)
    (hbValue : ∀ x ∈ costaGTBoundaryInterval,
      |b (c.parameterChart.symm x)| ≤ Z)
    (hbDerivative : ∀ x ∈ costaGTBoundaryInterval,
      |deriv (fun x => b (c.parameterChart.symm x)) x| ≤ 4 * Z)
    (hbDerivativeHolder : HolderOnWith (Real.toNNReal (152 * Z)) α
      (deriv (fun x => b (c.parameterChart.symm x))) costaGTBoundaryInterval)
    (hεop : ε < costaWeightedRobinOperatorRadius hHM)
    (hfront : ∀ s : ℝ,
      costaTorusProjection
        (omega + ((ε / Real.pi : ℝ) : ℂ) *
          saddleRescaledBoundaryArticleCoordinate ε radius y s) ∈
        frontier (costaPhysicalHoleDomain ε))
    (hnormal : ∀ s : ℝ,
      saddleRescaledBoundaryArticleUnitNormal ε radius y s =
        costaBoundaryFlatOutwardNormal ε
          (costaPhysicalHoleFrontierCurve ε
            (fun t => omega + ((ε / Real.pi : ℝ) : ℂ) *
              saddleRescaledBoundaryArticleCoordinate ε radius y t) hfront s))
    (hdataReading : ∀ s : ℝ,
      b s = costaWeightedSourceBoundaryRobinReading hHM ε hε
        ((hεop.trans_le (costaWeightedRobinOperatorRadius_le hHM)).trans_le
          (costaBoundaryNormalRadius_le hHM)) α u
        (costaPhysicalHoleFrontierCurve ε
          (fun t => omega + ((ε / Real.pi : ℝ) : ℂ) *
            saddleRescaledBoundaryArticleCoordinate ε radius y t) hfront s))
    :
    Σ K : CostaGTFlatObliqueControls,
      {P : CostaGTFlatObliqueProblem K //
        (costaActualGTFlatObliqueDataSize P : ℝ) ≤
          (1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM) : ℝ) *
            (3 / (32 * Real.pi))) * ‖u.val.1‖ +
            (1 / (4 * Real.pi ^ 2)) *
              ‖costaWeightedHoleJacobi hHM ε hε hεtarget α hα1.le u‖ +
            22 * (P.boundarySup : ℝ)} := by
  let γ := saddleRescaledBoundaryArticleCoordinate ε radius y
  let U := costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c
  let F := costaGTActualJacobiEquationSource hHM ε ρ δ hε hρ hδ
    hρeq hδsmall γ t₀ c hclosed α u
  let g := costaGTScaledGraph ρ c.graphFunction
  let a11 : CostaGTPlane → ℝ := fun _ => 1
  let a12 : CostaGTPlane → ℝ := costaFlattenedLaplacianA12 g
  let a22 : CostaGTPlane → ℝ := costaFlattenedLaplacianA22 g
  let b1 : CostaGTPlane → ℝ := fun _ => 0
  let b2 : CostaGTPlane → ℝ := costaFlattenedLaplacianB2 g
  let V := costaGTScaledJacobiPotential γ t₀ ε ρ c
  let β₁ := costaGTScaledBeta1 ρ
    (costaGTActualFlattenedRobinBeta1 c.graphFunction
      (costaArticleRobinScaleOnTangentChart ε t₀ γ c))
  let β₂ := costaGTScaledBeta2 ρ
    (costaGTActualFlattenedRobinBeta2 c.graphFunction
      (costaArticleRobinScaleOnTangentChart ε t₀ γ c))
  let B := costaGTScaledRobinBoundaryData ρ
    (fun z => b (c.parameterChart.symm z))
  let dB := deriv B
  let r := Real.toNNReal ρ
  let Mpot := costaGTScaledPotentialUniformConstant α hα1.le
  let Msource : ℝ := ‖costaWeightedHoleJacobi hHM ε hε hεtarget α hα1.le u‖
  let solutionSupReal : ℝ :=
    (1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM) : ℝ) *
      (12 * ρ / (16 * Real.pi))) * ‖u.val.1‖
  let Csource : ℝ := 1 / (16 * Real.pi ^ 2) +
    (1 / (16 * Real.pi ^ 2)) * (3 / (2 * Real.pi)) ^ (α : ℝ)
  let C₁ : ℝ≥0 := 32 * r ^ (α : ℝ)
  let C₂ : ℝ≥0 := 64 * r ^ (α : ℝ)
  let C₃ : ℝ≥0 := r * H * r ^ (α : ℝ)
  let K : CostaGTFlatObliqueControls := {
    alpha := α
    alpha_pos := hα
    alpha_lt_one := hα1
    ellipticityLower := 1 / 3
    ellipticityLower_pos := by norm_num
    ellipticityUpper := 3
    ellipticityUpper_pos := by norm_num
    coefficientBound := max 4 Mpot
    coefficientHolder := max (max C₁ C₂) (max C₃ Mpot)
    obliqueLower := μ
    obliqueLower_pos := hμ
    boundaryVectorBound := max Bβ₁ Bβ₂
    boundaryVectorHolder := max Hβ₁ Hβ₂
  }
  have hgraphSlope : ∀ x ∈ Metric.closedBall 0 (1 / 32 : ℝ),
      ‖deriv c.graphFunction x‖ ≤ 1 := by
    intro x hx
    exact c.graph_deriv_norm_le_one γ hcurve hsecond t₀ (hspeedLower t₀) x hx
  have houterSubsetCoeff : costaGTOuterHalfSquare ⊆
      (Metric.closedBall 0 (1 / 32 : ℝ) ×ˢ
        Metric.closedBall 0 (1 / 32 : ℝ)) := by
    intro p hp
    rcases hp with ⟨hx, hy⟩
    have hxabs : |p.1| ≤ 1 / 32 := abs_le.mpr hx
    have hyabs : |p.2| ≤ 1 / 32 :=
      abs_le.mpr ⟨hy.1, hy.2.trans (by norm_num)⟩
    constructor
    · simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using hxabs
    · simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using hyabs
  have hcoeff12 := hcoeff.1.mono houterSubsetCoeff
  have hcoeff22 := hcoeff.2.1.mono houterSubsetCoeff
  have hcoeffB2 := hcoeff.2.2.1.mono houterSubsetCoeff
  have hpotential := costaGTActualScaledPotential_holder ε ρ hε hεle hρ hρle
    γ t₀ c (hspeedUpper t₀) hgraphSlope α hα1.le
  have hsource := costaGTActualJacobiEquationSource_weightedTarget_C0alpha
    hHM ε ρ δ hε hρ hρle hδ hρeq hδsmall hεtarget γ t₀ c
    (hspeedUpper t₀) hgraphSlope hclosed α hα1.le u
  have hsolution := costaActualGTWeightedSourceLocalSolution_sup_bound_by_weighted_value
    hHM ε ρ δ hε hρ hδ hρeq hδsmall hεscale α u
    γ t₀ c (hspeedUpper t₀) hgraphSlope hclosed
  have hregular := costaActualGTWeightedSource_contDiffOn hHM ε hε α u
    γ t₀ ρ δ c hρ hδ hρeq hδsmall hclosed hinterior
  let jets := costaGTClosedOneSidedJets_of_contDiffOn U (by
    simpa only [U, costaActualGTWeightedSourceLocalSolution] using hregular)
  have hEquation : ∀ p ∈ costaGTOuterHalfSquareInterior,
      costaGTFlatOperator a11 a12 a22 b1 b2 V U p = F p := by
    intro p hp
    have hphysical := costaActualGTWeightedSource_flattenedJacobiEquation
      hHM ε hε α u γ t₀ ρ δ c hρ hδ hρeq hδsmall hclosed hinterior p hp
    have hsourceEq := costaGTActualJacobiEquationSource_eq_physicalInteriorReading
      hHM ε ρ δ hε hρ hδ hρeq hδsmall γ t₀ c hclosed hinterior α u p hp
    have hphysical' := hphysical
    change costaGTFlatOperator (fun _ => 1)
        (costaFlattenedLaplacianA12 g) (costaFlattenedLaplacianA22 g)
        (fun _ => 0) (costaFlattenedLaplacianB2 g)
        (costaGTScaledJacobiPotential γ t₀ ε ρ c) U p = _ at hphysical'
    calc
      costaGTFlatOperator a11 a12 a22 b1 b2 V U p =
          (ρ * ‖deriv γ t₀‖) ^ 2 * ((ε / Real.pi) ^ 2 / ε) *
            costaWeightedHoleJacobiContinuousOperator hHM ε hε α u
              (costaPhysicalHoleInteriorReading ε
                ⟨costaGTPhysicalArticleMap γ t₀ ε ρ c p,
                  costaGTPhysicalArticleMap_mem_interiorLift ε ρ δ hρ hδ hρeq
                    hδsmall γ t₀ c hinterior p hp⟩) := by
        simpa [a11, a12, a22, b1, b2, V, U, g] using hphysical'
      _ = F p := hsourceEq.symm
  have hdata := costaGTScaledRobinBoundaryData_chart_adapter α hα ρ Z
    hρ hρle hZ γ t₀ c b hbChart hbValue hbDerivative hbDerivativeHolder
  have hdataBound :
      (∀ x ∈ costaGTBoundaryInterval, ‖B x‖ ≤ (Real.toNNReal Z : ℝ)) ∧
      (∀ x ∈ costaGTBoundaryInterval,
        ‖dB x‖ ≤ (Real.toNNReal (4 * ρ * Z) : ℝ)) := by
    exact ⟨by simpa [B] using hdata.2.2.2.1,
      by simpa [B, dB] using hdata.2.2.2.2.1⟩
  have hεnormal : ε < costaBoundaryNormalRadius hHM :=
    hεop.trans_le (costaWeightedRobinOperatorRadius_le hHM)
  have hRobin : ∀ x ∈ costaGTBoundaryInterval,
      β₁ x * fderivWithin ℝ U costaGTOuterHalfSquare (x, 0) (1, 0) +
        β₂ x * fderivWithin ℝ U costaGTOuterHalfSquare (x, 0) (0, 1) + U (x, 0) =
      B x := by
    intro x hx
    have hxI : x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) := by
      simpa [costaGTBoundaryInterval] using hx
    let s : ℝ := c.parameterChart.symm (ρ * x)
    let z : ℝ → ℂ := fun t => omega + ((ε / Real.pi : ℝ) : ℂ) * γ t
    let q : CostaPhysicalHoleBoundary ε := costaPhysicalHoleFrontierCurve ε z hfront s
    have hspeed : 0 < ‖deriv γ s‖ := by
      exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hspeedLower s)
    have hq : q.val = costaTorusProjection
        (omega + ((ε / Real.pi : ℝ) : ℂ) * γ s) := rfl
    have hspeed₀ : 0 < ‖deriv γ t₀‖ := by
      exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hspeedLower t₀)
    have hactual := costaActualGTWeightedSourceLocalSolution_robin_boundary
      hHM ε hε hεscale hεnormal α u radius y t₀ hcurve hspeed₀
      ρ δ c hρ hδ hρeq hδsmall hclosed hinterior x hxI hspeed q hq (hnormal s)
    have hβ₁eq : β₁ x = ρ⁻¹ *
        costaGTActualFlattenedRobinBeta1 c.graphFunction
          (fun _ => costaArticleRobinScaleOnTangentChart ε t₀ γ c (ρ * x)) (ρ * x) := by
      change costaGTActualFlattenedRobinBeta1 c.graphFunction
          (costaArticleRobinScaleOnTangentChart ε t₀ γ c) (ρ * x) / ρ = _
      rw [div_eq_mul_inv, mul_comm]
      apply congrArg (fun z : ℝ => ρ⁻¹ * z)
      simp only [costaGTActualFlattenedRobinBeta1]
    have hβ₂eq : β₂ x = ρ⁻¹ *
        costaGTActualFlattenedRobinBeta2 c.graphFunction
          (fun _ => costaArticleRobinScaleOnTangentChart ε t₀ γ c (ρ * x)) (ρ * x) := by
      change costaGTActualFlattenedRobinBeta2 c.graphFunction
          (costaArticleRobinScaleOnTangentChart ε t₀ γ c) (ρ * x) / ρ = _
      rw [div_eq_mul_inv, mul_comm]
      apply congrArg (fun z : ℝ => ρ⁻¹ * z)
      simp only [costaGTActualFlattenedRobinBeta2]
    calc
      β₁ x * fderivWithin ℝ U costaGTOuterHalfSquare (x, 0) (1, 0) +
          β₂ x * fderivWithin ℝ U costaGTOuterHalfSquare (x, 0) (0, 1) + U (x, 0) =
        ρ⁻¹ * costaGTActualFlattenedRobinBeta1 c.graphFunction
            (fun _ => costaArticleRobinScaleOnTangentChart ε t₀ γ c (ρ * x))
            (ρ * x) * fderivWithin ℝ U costaGTOuterHalfSquare (x, 0) (1, 0) +
          ρ⁻¹ * costaGTActualFlattenedRobinBeta2 c.graphFunction
            (fun _ => costaArticleRobinScaleOnTangentChart ε t₀ γ c (ρ * x))
            (ρ * x) * fderivWithin ℝ U costaGTOuterHalfSquare (x, 0) (0, 1) + U (x, 0) := by
        rw [hβ₁eq, hβ₂eq]
      _ = costaWeightedSourceBoundaryRobinReading hHM ε hε
          (hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)) α u q := by
        exact hactual
      _ = B x := by
        dsimp [B, costaGTScaledRobinBoundaryData, s, q, z, γ]
        exact (hdataReading (c.parameterChart.symm (ρ * x))).symm
  have hsourceConstNonneg : 0 ≤ Csource * Msource := by
    apply mul_nonneg
    · dsimp [Csource]
      positivity
    · exact norm_nonneg _
  have hsolutionConstNonneg : 0 ≤ solutionSupReal := by
    dsimp [solutionSupReal]
    positivity
  have hpotBoundLe : Mpot ≤ max 4 Mpot := le_max_right _ _
  have hCoeffHolder₁ : C₁ ≤ K.coefficientHolder := by
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hCoeffHolder₂ : C₂ ≤ K.coefficientHolder := by
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hCoeffHolder₃ : C₃ ≤ K.coefficientHolder := by
    exact le_trans (le_max_left C₃ Mpot)
      (le_max_right (max C₁ C₂) (max C₃ Mpot))
  have hCoeffHolderPot : Mpot ≤ K.coefficientHolder := by
    exact le_trans (le_max_right C₃ Mpot)
      (le_max_right (max C₁ C₂) (max C₃ Mpot))
  let P : CostaGTFlatObliqueProblem K := {
    a11 := a11
    a12 := a12
    a22 := a22
    b1 := b1
    b2 := b2
    c := V
    beta1 := β₁
    beta2 := β₂
    solution := U
    solutionGradient := jets.gradient
    solutionHessian := jets.hessian
    source := F
    boundaryData := B
    boundaryDerivative := dB
    solutionSup := Real.toNNReal solutionSupReal
    sourceSup := Real.toNNReal (Csource * Msource)
    sourceHolder := Real.toNNReal (Csource * Msource)
    boundarySup := Real.toNNReal Z
    boundaryDerivativeSup := Real.toNNReal (4 * ρ * Z)
    boundaryDerivativeHolder := Real.toNNReal ρ *
      (Real.toNNReal (152 * Z) * (Real.toNNReal ρ) ^ (α : ℝ))
    solution_regular_interior := jets.regular_interior
    solution_continuous := jets.solution_continuous
    solution_gradient_continuous := jets.gradient_continuous
    solution_hessian_continuous := jets.hessian_continuous
    solution_hessian_holder := (costaActualGTWeightedSource_closed_hessian_holderClass hHM ε hε α
      hα1.le u γ hcurve t₀ ρ δ c hρ hδ hρeq hδsmall hclosed hinterior (hspeedLower t₀)
      (hspeedUpper t₀) hsecond).holder
    solution_gradient_eq_fderiv := jets.gradient_eq_fderiv
    solution_hessian_eq_iteratedFDeriv := jets.hessian_eq_iteratedFDeriv
    a11_bound := by
      intro p hp
      dsimp [a11, K]
      exact le_trans (by norm_num : ‖(1 : ℝ)‖ ≤ 4) (le_max_left _ _)
    a12_bound := by
      intro p hp
      have h := hcoeff.2.2.2.1 p (houterSubsetCoeff hp)
      change ‖costaFlattenedLaplacianA12 g p‖ ≤ (max 4 Mpot : ℝ)
      have hbound : ‖costaFlattenedLaplacianA12 g p‖ ≤ 4 := by
        have h₁ : ‖costaFlattenedLaplacianA12 g p‖ ≤ 1 := by
          simpa [g, Real.coe_toNNReal _ hρ.le] using h.1
        exact h₁.trans (by norm_num)
      exact hbound.trans (by exact_mod_cast (le_max_left (4 : ℝ≥0) Mpot))
    a22_bound := by
      intro p hp
      have h := hcoeff.2.2.2.1 p (houterSubsetCoeff hp)
      change ‖costaFlattenedLaplacianA22 g p‖ ≤ (max 4 Mpot : ℝ)
      have hbound : ‖costaFlattenedLaplacianA22 g p‖ ≤ 4 := by
        have h₂ : ‖costaFlattenedLaplacianA22 g p‖ ≤ 2 := by
          simpa [g, Real.coe_toNNReal _ hρ.le] using h.2.1
        linarith
      exact hbound.trans (by exact_mod_cast (le_max_left (4 : ℝ≥0) Mpot))
    b1_bound := by
      intro p hp
      simp [b1, K]
    b2_bound := by
      intro p hp
      have h := hcoeff.2.2.2.1 p (houterSubsetCoeff hp)
      change ‖costaFlattenedLaplacianB2 g p‖ ≤ (max 4 Mpot : ℝ)
      have hbound : ‖costaFlattenedLaplacianB2 g p‖ ≤ 4 := by
        simpa [g, Real.coe_toNNReal _ hρ.le] using h.2.2
      exact hbound.trans (by exact_mod_cast (le_max_left (4 : ℝ≥0) Mpot))
    c_bound := by
      intro p hp
      have h := hpotential.2.2 p hp
      change ‖V p‖ ≤ (max 4 Mpot : ℝ)
      have hpot : ‖V p‖ ≤ (Mpot : ℝ) := by
        simpa [V, Mpot] using h
      have hpot' : (Mpot : ℝ) ≤ ((max 4 Mpot : ℝ)) := by
        exact_mod_cast hpotBoundLe
      exact hpot.trans hpot'
    a11_holder := by
      intro p hp q hq
      simp [a11]
    a12_holder := by
      have h := hcoeff12.mono_const hCoeffHolder₁
      simpa [a12, g, C₁, Real.coe_toNNReal _ hρ.le] using h
    a22_holder := by
      have h := hcoeff22.mono_const hCoeffHolder₂
      simpa [a22, g, C₂, Real.coe_toNNReal _ hρ.le] using h
    b1_holder := by
      intro p hp q hq
      simp [b1]
    b2_holder := by
      have h := hcoeffB2.mono_const hCoeffHolder₃
      simpa [b2, g, C₃, Real.coe_toNNReal _ hρ.le] using h
    c_holder := by
      have h := hpotential.2.1.mono_const hCoeffHolderPot
      change HolderOnWith K.coefficientHolder K.alpha V costaGTOuterHalfSquare
      exact h
    elliptic := by
      intro p hp ξ
      have h := hcoeff.2.2.2.2 p (houterSubsetCoeff hp) ξ
      simpa [a11, a12, a22, g, K, costaFlattenedLaplacianPrincipalForm,
        Real.coe_toNNReal _ hρ.le] using h
    beta1_bound := by
      intro x hx
      rw [Real.norm_eq_abs]
      exact (hβbounds x hx).1.trans
        (show Bβ₁ ≤ max Bβ₁ Bβ₂ from le_max_left _ _)
    beta2_bound := by
      intro x hx
      rw [Real.norm_eq_abs]
      exact (hβbounds x hx).2.1.trans
        (show Bβ₂ ≤ max Bβ₁ Bβ₂ from le_max_right _ _)
    beta1_holder := hβ₁.mono_const (le_max_left _ _)
    beta2_holder := hβ₂.mono_const (le_max_right _ _)
    oblique := by
      intro x hx
      exact (hβbounds x hx).2.2
    solution_bound := by
      intro p hp
      rw [Real.coe_toNNReal _ hsolutionConstNonneg]
      exact hsolution p hp
    source_bound := by
      intro p hp
      have h := hsource.2 p hp
      rw [Real.coe_toNNReal _ hsourceConstNonneg]
      exact h
    source_holder := by
      exact hsource.1
    boundary_regular_interior := hdata.1
    boundary_continuous := hdata.2.1
    boundary_derivative_continuous := hdata.2.2.1
    boundary_derivative_eq_deriv := by intro x hx; rfl
    boundary_bound := by
      intro x hx
      exact hdataBound.1 x hx
    boundary_derivative_bound := by
      intro x hx
      exact hdataBound.2 x hx
    boundary_derivative_holder := hdata.2.2.2.2.2.1
    equation := by
      intro p hp
      simpa [a11, a12, a22, b1, b2, V, U, F, g] using hEquation p hp
    robin_boundary := by
      intro x hx
      have htrace := hRobin x hx
      change β₁ x * jets.gradient (x, 0) (1, 0) +
          β₂ x * jets.gradient (x, 0) (0, 1) + U (x, 0) = B x at htrace
      exact htrace
  }
  refine ⟨K, ⟨P, ?_⟩⟩
  let A : ℝ := 1 +
    (nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM) : ℝ) *
      (3 / (32 * Real.pi))
  let B : ℝ := 1 / (4 * Real.pi ^ 2)
  let target : ℝ := ‖costaWeightedHoleJacobi hHM ε hε hεtarget α hα1.le u‖
  let H : ℝ := nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM)
  have hρle' : ρ ≤ 1 / 8 := by
    rw [hρeq]
    nlinarith [hδsmall]
  have hHnonneg : 0 ≤ H := NNReal.coe_nonneg _
  have hρfactor : 12 * ρ / (16 * Real.pi) ≤ 3 / (32 * Real.pi) := by
    apply (div_le_div_iff₀ (by positivity : 0 < 16 * Real.pi)
      (by positivity : 0 < 32 * Real.pi)).2
    calc
      12 * ρ * (32 * Real.pi) ≤ 12 * (1 / 8) * (32 * Real.pi) := by
        gcongr
      _ = 3 * (16 * Real.pi) := by ring
  have hsolutionFactor :
      1 + H * (12 * ρ / (16 * Real.pi)) ≤ A := by
    dsimp [A]
    calc
      1 + H * (12 * ρ / (16 * Real.pi) : ℝ) ≤
          1 + H * (3 / (32 * Real.pi)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hρfactor hHnonneg) 1
      _ = 1 + H * (3 / (32 * Real.pi)) := rfl
  have hsolutionCast : (P.solutionSup : ℝ) = solutionSupReal := by
    dsimp [P]
    exact Real.coe_toNNReal _ hsolutionConstNonneg
  have hsolutionBound : (P.solutionSup : ℝ) ≤ A * ‖u.val.1‖ := by
    rw [hsolutionCast]
    change (1 + H * (12 * ρ / (16 * Real.pi))) * ‖u.val.1‖ ≤ A * ‖u.val.1‖
    calc
      (1 + H * (12 * ρ / (16 * Real.pi))) * ‖u.val.1‖ ≤
          A * ‖u.val.1‖ :=
        mul_le_mul_of_nonneg_right hsolutionFactor (norm_nonneg _)
      _ = A * ‖u.val.1‖ := rfl
  have hbase : 0 ≤ 3 / (2 * Real.pi) ∧ 3 / (2 * Real.pi) ≤ 1 := by
    constructor
    · positivity
    · apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).2
      nlinarith [Real.pi_gt_three]
  have hbasePow : (3 / (2 * Real.pi)) ^ (α : ℝ) ≤ 1 :=
    Real.rpow_le_one hbase.1 hbase.2 α.coe_nonneg
  have hCsourceBound : Csource ≤ 1 / (8 * Real.pi ^ 2) := by
    dsimp [Csource]
    have hS : 0 ≤ 1 / (16 * Real.pi ^ 2) := by positivity
    have hproduct :
        (1 / (16 * Real.pi ^ 2)) * (3 / (2 * Real.pi)) ^ (α : ℝ) ≤
          1 / (16 * Real.pi ^ 2) :=
      by simpa only [mul_one] using mul_le_mul_of_nonneg_left hbasePow hS
    calc
      1 / (16 * Real.pi ^ 2) +
          (1 / (16 * Real.pi ^ 2)) * (3 / (2 * Real.pi)) ^ (α : ℝ) ≤
        1 / (16 * Real.pi ^ 2) + 1 / (16 * Real.pi ^ 2) :=
          add_le_add_right hproduct _
      _ = 1 / (8 * Real.pi ^ 2) := by ring
  have hsourceSupCast : (P.sourceSup : ℝ) = Csource * Msource := by
    dsimp [P]
    exact Real.coe_toNNReal _ hsourceConstNonneg
  have hsourceHolderCast : (P.sourceHolder : ℝ) = Csource * Msource := by
    dsimp [P]
    exact Real.coe_toNNReal _ hsourceConstNonneg
  have hsourceCoefficient : 2 * Csource ≤ B := by
    dsimp [B]
    calc
      2 * Csource ≤ 2 * (1 / (8 * Real.pi ^ 2)) :=
        mul_le_mul_of_nonneg_left hCsourceBound (by norm_num)
      _ = 1 / (4 * Real.pi ^ 2) := by ring
  have hsourceBound :
      (P.sourceSup : ℝ) + (P.sourceHolder : ℝ) ≤ B * target := by
    rw [hsourceSupCast]
    dsimp [B, target, Msource]
    have hM : 0 ≤ ‖costaWeightedHoleJacobi hHM ε hε hεtarget α hα1.le u‖ :=
      norm_nonneg _
    calc
      Csource * ‖costaWeightedHoleJacobi hHM ε hε hεtarget α hα1.le u‖ +
          Csource * ‖costaWeightedHoleJacobi hHM ε hε hεtarget α hα1.le u‖ =
        (2 * Csource) *
          ‖costaWeightedHoleJacobi hHM ε hε hεtarget α hα1.le u‖ := by ring
      _ ≤ (1 / (4 * Real.pi ^ 2)) *
          ‖costaWeightedHoleJacobi hHM ε hε hεtarget α hα1.le u‖ :=
        mul_le_mul_of_nonneg_right hsourceCoefficient hM
  have hZcast : (Real.toNNReal Z : ℝ) = Z := Real.coe_toNNReal _ hZ
  have hboundarySupCast : (P.boundarySup : ℝ) = Z := by
    dsimp [P]
    exact hZcast
  have hboundaryDerivativeSupCast :
      (P.boundaryDerivativeSup : ℝ) = 4 * ρ * Z := by
    dsimp [P]
    exact Real.coe_toNNReal _ (by positivity)
  have hρpow : ρ ^ (α : ℝ) ≤ 1 :=
    Real.rpow_le_one hρ.le (by nlinarith [hρle']) α.coe_nonneg
  have hboundaryDerivativeHolderCast :
      (P.boundaryDerivativeHolder : ℝ) =
        ρ * ((152 * Z) * ρ ^ (α : ℝ)) := by
    dsimp [P]
    rw [max_eq_left hρ.le,
      max_eq_left (show 0 ≤ 152 * Z by positivity)]
  have hboundaryBound :
      (P.boundarySup : ℝ) + (P.boundaryDerivativeSup : ℝ) +
        (P.boundaryDerivativeHolder : ℝ) ≤ 22 * (P.boundarySup : ℝ) := by
    rw [hboundarySupCast, hboundaryDerivativeSupCast,
      hboundaryDerivativeHolderCast]
    have hρhalf : 4 * ρ ≤ 1 / 2 := by nlinarith [hρle']
    have hρpowProduct : ρ * ρ ^ (α : ℝ) ≤ 1 / 8 := by
      calc
        ρ * ρ ^ (α : ℝ) ≤ ρ * 1 :=
          mul_le_mul_of_nonneg_left hρpow hρ.le
        _ ≤ 1 / 8 := by simpa using hρle'
    nlinarith [hZ]
  change (costaActualGTFlatObliqueDataSize P : ℝ) ≤ _
  simp only [costaActualGTFlatObliqueDataSize, NNReal.coe_add]
  calc
    (P.solutionSup : ℝ) + (P.sourceSup : ℝ) + (P.sourceHolder : ℝ) +
        (P.boundarySup : ℝ) + (P.boundaryDerivativeSup : ℝ) +
        (P.boundaryDerivativeHolder : ℝ) =
      (P.solutionSup : ℝ) +
        ((P.sourceSup : ℝ) + (P.sourceHolder : ℝ)) +
          ((P.boundarySup : ℝ) + (P.boundaryDerivativeSup : ℝ) +
            (P.boundaryDerivativeHolder : ℝ)) := by ring
    _ = (P.solutionSup : ℝ) +
        ((P.sourceSup : ℝ) + (P.sourceHolder : ℝ)) +
          ((P.boundarySup : ℝ) + (P.boundaryDerivativeSup : ℝ) +
            (P.boundaryDerivativeHolder : ℝ)) := by ring
    _ ≤ A * ‖u.val.1‖ + (B * target + 22 * (P.boundarySup : ℝ)) := by
      have hsum := add_le_add hsolutionBound (add_le_add hsourceBound hboundaryBound)
      rw [add_assoc]
      exact hsum
    _ = A * ‖u.val.1‖ + B * target + 22 * (P.boundarySup : ℝ) := by ring

end SteklovLean.Costa
