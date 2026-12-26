module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import SteklovLean.Costa.CostaPotentialIntegrability
public import SteklovLean.Costa.IndexConformalFrame

@[expose] public section

/-! Convergence of the Jacobi integral in a fixed orthonormal base frame. -/
noncomputable section
set_option linter.style.haveILetI false
namespace SteklovLean.Costa
open Set Filter MeasureTheory Manifold Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Determinant of the pulled-back metric in a two-frame. -/
def indexMetricDet (a b c : ℝ) : ℝ := a*c-b^2

/-- The Dirichlet density, relative to the base area, for a metric with
matrix entries a, b, c and a test with differential components p, q.
The denominator is clamped for continuity away from positive metrics. -/
def indexMetricDirichlet (a b c p q : ℝ) : ℝ :=
  (c*p^2-2*b*p*q+a*q^2) / Real.sqrt (max (indexMetricDet a b c) (1/2))

/-- The full interior Jacobi density relative to base area, with the same
clamped determinant in its area factor. -/
def indexMetricJacobi (a b c p q u w : ℝ) : ℝ :=
  indexMetricDirichlet a b c p q -
    Real.sqrt (max (indexMetricDet a b c) (1/2)) * w * u^2

theorem indexMetricJacobi_base (p q u w : ℝ) :
    indexMetricJacobi 1 0 1 p q u w = p^2+q^2-w*u^2 := by
  norm_num [indexMetricJacobi, indexMetricDirichlet, indexMetricDet]


/-- The base metric expression is the genuine Costa Jacobi density in the
concrete orthonormal frame. -/
theorem costaIndexMetricJacobi_base (u : costaRegularTorusOpen → ℝ)
    (x : costaRegularTorusOpen) :
    indexMetricJacobi 1 0 1 (costaIndexConformalGradient u x 0)
      (costaIndexConformalGradient u x 1) (u x) (costaSquaredSecondFundamentalForm x) =
      costaSecondVariationDensity u x := by
  let := costaIntrinsicRiemannianBundle
  have hg := (costaIndexConformalBasis x).sum_sq_inner_left
    (SteklovLean.ContGrad.grad 𝓘(ℝ, ℂ) u x)
  simp only [Fin.sum_univ_two, costaIndexConformalBasis_apply] at hg
  rw [indexMetricJacobi_base]
  unfold costaSecondVariationDensity
  rw [costaDirichletDensity_eq_gradient_norm_sq, ← hg]
  rfl


end SteklovLean.Costa
