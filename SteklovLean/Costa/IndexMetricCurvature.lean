module

public import SteklovLean.Costa.IndexMetricConvergence

@[expose] public section

/-! The squared norm of a scalar second form in a general two-frame. -/
noncomputable section
namespace SteklovLean.Costa
open Set Filter MeasureTheory Manifold Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- The numerator of the squared norm of the second form with entries
(d,e,f) relative to a metric with entries (a,b,c). -/
def indexSecondFormNumerator (a b c d e f : ℝ) : ℝ :=
  c^2*d^2 + 2*(a*c+b^2)*e^2 + a^2*f^2 - 4*b*c*d*e - 4*a*b*e*f + 2*b^2*d*f

/-- The squared norm obtained by contracting twice with the inverse metric.
Clamping the determinant keeps the expression globally continuous. -/
def indexSecondFormNormSq (a b c d e f : ℝ) : ℝ :=
  indexSecondFormNumerator a b c d e f / (max (indexMetricDet a b c) (1/2))^2

theorem indexSecondFormNormSq_base (d e f : ℝ) :
    indexSecondFormNormSq 1 0 1 d e f = d^2+2*e^2+f^2 := by
  norm_num [indexSecondFormNormSq, indexSecondFormNumerator, indexMetricDet]


/-- The contraction in the Costa orthonormal frame equals the squared
norm of the actual second fundamental form. -/
theorem costaIndexSecondFormNormSq_base (x : costaRegularTorusOpen) :
    indexSecondFormNormSq 1 0 1 (costaIndexConformalShape x 0 0)
      (costaIndexConformalShape x 0 1) (costaIndexConformalShape x 1 1) =
      costaSquaredSecondFundamentalForm x := by
  rw [indexSecondFormNormSq_base, costaIndexConformalShape_trace]
  have hn := costaIndexConformalShape_norm x
  simp only [Fin.sum_univ_two, costaIndexConformalShape_symm,
    costaIndexConformalShape_trace] at hn
  nlinarith only [hn]


end SteklovLean.Costa
