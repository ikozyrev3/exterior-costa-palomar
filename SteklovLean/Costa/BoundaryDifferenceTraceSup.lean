module

public import SteklovLean.Costa.BoundaryTraceDerivative

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric
open scoped Topology ContDiff

/-- Tangential derivative of the one-sided solution value equals the
corresponding one-sided gradient trace on the open flat boundary. -/
theorem costaGTFlatObliqueProblem_boundaryValue_hasDerivAt
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (x : ℝ) (hx : x ∈ costaGTBoundaryIntervalInterior) :
    HasDerivAt (fun t => P.solution (t,0)) (P.solutionGradient (x,0) (1,0)) x := by
  apply costaGTBoundaryTrace_hasDerivAt P.solution P.solutionGradient
    P.solution_continuous P.solution_gradient_continuous
  · intro z hz
    have hc := P.solution_regular_interior.contDiffAt (isOpen_interior.mem_nhds hz)
    rw [P.solution_gradient_eq_fderiv z hz]
    exact (hc.differentiableAt (by norm_num)).hasFDerivAt
  · exact hx


end SteklovLean.Costa
