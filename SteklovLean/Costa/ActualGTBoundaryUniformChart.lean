module

public import SteklovLean.Costa.ActualGTBoundaryArticleParameter
public import SteklovLean.Costa.ActualGTUniformProblemFamily

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric
open scoped NNReal Topology ContDiff
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

/-- Every true Costa-hole boundary point is the center of an actual chart
from a single uniformly scaled family. This geometry is independent of any
Schauder estimate. -/
theorem costaActualGTBoundaryPoint_has_uniform_chart
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∃ K : CostaGTFlatObliqueControls,
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∃ Ccurve : ℝ≥0, 0 < Ccurve ∧
      ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ →
      ∀ u : CostaPhysicalHoleWeightedSource hHM ε hε α,
      ∀ q : CostaPhysicalHoleCarrier ε,
        q.val ∈ frontier (costaPhysicalHoleDomain ε) →
        ∃ W : CostaActualGTChartAssembly hHM ε hε α u 0 K,
          q = costaGTPhysicalArticleCarrierMap ε W.rho W.delta
            W.rho_pos W.delta_pos W.rho_eq W.delta_small
            W.gamma 0 W.chart W.level_closed 0 ∧ W.rho = ρ₀ ∧
          W.curve_third_derivative_bound_constant = Ccurve := by
  obtain ⟨εGT, hεGT, K, ρ₀, hρ₀, Ccurve, hCcurve, hEstimate⟩ :=
    costaActualGTFlatObliqueProblem_global_chart hHM α hα hα1
  obtain ⟨εBoundary, hεBoundary, hBoundary⟩ :=
    costaPhysicalHoleBoundary_exists_global_article_parameter hHM
  obtain ⟨εRoot, hεRoot, hRoot⟩ :=
    saddleRescaledSphereLevel_existsUnique_radial_root
  let ε₀ := min εGT (min εBoundary εRoot)
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hεGT (lt_min hεBoundary hεRoot)
  refine ⟨ε₀, hε₀, K, ρ₀, hρ₀, Ccurve, hCcurve, ?_⟩
  intro ε hε hεsmall u q hq
  have hεsmall' : ε < min εBoundary εRoot :=
    (lt_min_iff.mp hεsmall).2
  have hεBoundary' : ε < εBoundary := (lt_min_iff.mp hεsmall').1
  have hεRoot' : ε < εRoot := (lt_min_iff.mp hεsmall').2
  have hεGT' : ε < εGT :=
    lt_of_lt_of_le hεsmall (min_le_left _ _)
  obtain ⟨y, hy, radius, hradius, hrootBoundary, hboundaryPoint⟩ :=
    hBoundary ε hε hεBoundary' q.val hq
  obtain ⟨W, hDirection, hWρ, hWcurve⟩ :=
    hEstimate ε hε hεGT' y hy u 0
  obtain ⟨_rRoot, _hrRoot, hUnique⟩ := hRoot ε hε hεRoot' y hy
  have hrootW := W.boundaryRadius_spec 0
  rw [hDirection] at hrootW
  have hrootW' :
      W.boundaryRadius 0 ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • W.boundaryRadius 0 • y ∈ saddleHorizontalChart.target ∧
        ‖ε • W.boundaryRadius 0 • y‖ ^ 2 +
          saddleGraphHeight (ε • W.boundaryRadius 0 • y) ^ 2 = ε ^ 2 := by
    simpa [saddleUnitCircleDirection] using hrootW
  have hrootBoundary' :
      radius 0 ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • radius 0 • y ∈ saddleHorizontalChart.target ∧
        ‖ε • radius 0 • y‖ ^ 2 + saddleGraphHeight (ε • radius 0 • y) ^ 2 = ε ^ 2 := by
    simpa [saddleUnitCircleDirection] using hrootBoundary
  have hradiusEq : W.boundaryRadius 0 = radius 0 :=
    (hUnique (W.boundaryRadius 0) hrootW').trans
      (hUnique (radius 0) hrootBoundary').symm
  have hgamma0 : W.gamma 0 =
      saddleRescaledBoundaryArticleCoordinate ε radius y 0 := by
    calc
      W.gamma 0 =
          saddleRescaledBoundaryArticleCoordinate ε W.boundaryRadius W.direction 0 :=
        congrFun W.gamma_eq 0
      _ = saddleRescaledBoundaryArticleCoordinate ε radius y 0 := by
        unfold saddleRescaledBoundaryArticleCoordinate
        rw [hDirection, hradiusEq]
  let carrier := costaGTPhysicalArticleCarrierMap ε W.rho W.delta
    W.rho_pos W.delta_pos W.rho_eq W.delta_small W.gamma 0 W.chart W.level_closed
  have hzero : (0 : CostaGTPlane) ∈ costaGTOuterHalfSquare := by
    change (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) ∧
      (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) 0
    norm_num
  have hcenter : (carrier 0).val = costaTorusProjection
      (costaArticleGraphAffineMap W.gamma 0 (ε / Real.pi) omega
        (0 : CostaGTPlane)) := by
    simp only [carrier, costaGTPhysicalArticleCarrierMap, dite_eq_left hzero]
    rw [costaGTPhysicalArticleMap]
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add]
    rw [CostaBoundaryProjectionFlatteningChart.graph_value_center W.gamma 0 W.chart]
    rfl
  have hcenterQ : (carrier 0).val = q.val := by
    calc
      (carrier 0).val =
          costaTorusProjection
            (costaArticleGraphAffineMap W.gamma 0 (ε / Real.pi) omega
              (0 : CostaGTPlane)) := hcenter
      _ = costaTorusProjection
          (omega + ((ε / Real.pi : ℝ) : ℂ) * W.gamma 0) := by
            simp [costaArticleGraphAffineMap, costaArticleGraphFrameLinearMap]
      _ = costaTorusProjection
          (omega + ((ε / Real.pi : ℝ) : ℂ) *
            saddleRescaledBoundaryArticleCoordinate ε radius y 0) := by
              rw [hgamma0]
      _ = q.val := hboundaryPoint.symm
  have hcenterEq : q = carrier 0 := by
    apply Subtype.ext
    exact hcenterQ.symm
  exact ⟨W, hcenterEq, hWρ, hWcurve⟩

end SteklovLean.Costa
