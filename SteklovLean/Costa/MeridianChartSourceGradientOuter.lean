module

public import SteklovLean.Costa.ActualGTGradientOuterHolder
public import SteklovLean.Costa.MeridianChartSourceHolder

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric
open scoped NNReal ENNReal
set_option maxHeartbeats 8000000

/-- The assembled weighted source gradient is Hölder on the entire closed
GT square, with the same scale-sensitive constant. -/
theorem costaActualGTChart_source_gradient_holder_outer
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : α ≤ 1)
    (K : CostaGTFlatObliqueControls) (s : ℝ) (hs : 0 < s)
    (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K) :
    HolderOnWith (Real.toNNReal (((144 / Real.pi^2) + (128 / Real.pi)) * W.rho^2 * ‖u‖))
      α W.problem.solutionGradient costaGTOuterHalfSquare := by
  let C : ℝ := ((144 / Real.pi^2) + (128 / Real.pi)) * W.rho^2 * ‖u‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb : ∀ p ∈ costaGTOuterHalfSquare,
      ‖costaGTClosedSquareHessian
        (costaActualGTWeightedSourceLocalSolution H s hs α u W.gamma t₀ W.rho W.chart) p‖ ≤
          (Real.toNNReal C : ℝ) := by
    intro p hp
    have hp' : p ∈ costaGTOuterHalfSquare := hp
    have hh := costaActualGTChart_source_hessian_norm_le H α K s hs u t₀ W p hp'
    rw [W.problem_hessian_eq,W.problem_solution_eq] at hh
    rw [Real.coe_toNNReal _ hC]
    exact hh
  rw [W.problem_gradient_eq]
  exact costaActualGTWeightedSourceLocalSolution_gradient_outer_holderOnWith H s hs α hα u
    W.gamma t₀ W.rho W.delta W.chart W.rho_pos W.delta_pos W.rho_eq W.delta_small
    W.level_closed W.level_interior (Real.toNNReal C) hb


end SteklovLean.Costa
