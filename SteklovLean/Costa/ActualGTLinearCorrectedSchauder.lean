module

public import SteklovLean.Costa.ActualGTLinearChartVectors
public import SteklovLean.Costa.ActualGTLinearVectorControls

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric Manifold Bundle
open scoped NNReal ContDiff Manifold Bundle
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 500000

/-- One corrected first-order oblique Schauder estimate applies uniformly to
actual linear Costa chart problems, with no extra boundary-vector assumption. -/
theorem costaActualGTFlatObliqueProblem_global_corrected_schauder_estimate
    (H : HoffmanMeeks1985CostaEmbeddedness)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∃ K : CostaGTFlatObliqueControls,
        ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
        ∃ Ccurve : ℝ≥0, 0 < Ccurve ∧
        ∃ C : ℝ≥0, 0 < C ∧
          ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ →
            ∀ y : ℂ, ‖y‖ = 1 →
              ∀ u : CostaPhysicalHoleWeightedSource H ε hε α,
                ∀ t₀ : ℝ,
                  ∃ W : CostaActualGTChartAssembly H ε hε α u t₀ K,
                    W.direction = y ∧ W.rho = ρ₀ ∧
                      W.curve_third_derivative_bound_constant = Ccurve ∧
                      costaGTFlatObliqueConclusion K W.problem C := by
  obtain ⟨a,ha,K,ρ,hρ,Ccurve,hCcurve,hchart⟩ :=
    costaActualGTFlatObliqueProblem_global_chart_with_vectors H α hα hα1
  obtain ⟨B,hB,b,hb,hvector⟩ :=
    costaActualGT_linearChart_first_order_controls H α hα hα1.le K
  obtain ⟨C,hC,hest⟩ := O.apply K (Real.toNNReal B) (Real.toNNReal B)
  refine ⟨min a b,lt_min ha hb,K,ρ,hρ,Ccurve,hCcurve,C,hC,?_⟩
  intro ε hε he y hy u t₀
  obtain ⟨W,hdir,hrho,hcurve,hβ1,hβ2⟩ :=
    hchart ε hε (he.trans_le (min_le_left _ _)) y hy u t₀
  have hctrl := hvector ε hε (he.trans_le (min_le_right _ _)) u t₀ W hβ1 hβ2
  exact ⟨W,hdir,hrho,hcurve,hest W.problem hctrl⟩

end SteklovLean.Costa
