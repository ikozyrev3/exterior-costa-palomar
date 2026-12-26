module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Costa.TorusGroupAction

@[expose] public section

/-! The article's linear saddle-weight bound forces a continuous zero value at
the deleted saddle. This is the topological part of the removable-singularity
step in `lem:limits(a)`; it does not assert differentiability there. -/
noncomputable section
namespace SteklovLean.Costa
open Filter
open scoped Topology

noncomputable def costaSaddleZeroExtension (u : CostaParameterTorus → ℝ) :
    CostaParameterTorus → ℝ := by
  classical
  exact fun q => if q = costaTorusProjection omega then 0 else u q


/-- The zero extension inherits the exact article character from symmetry on
the punctured torus, because the full torus action fixes the saddle. -/
lemma costaSaddleZeroExtension_article_equivariant_of_punctured
    (u : CostaParameterTorus → ℝ)
    (hEquiv : ∀ e : costaArticleSymmetryGroup, ∀ q,
      q ≠ costaTorusProjection omega →
        u (costaArticleFullTorusAction e q) = costaArticleCharacter e * u q) :
    ∀ e : costaArticleSymmetryGroup, ∀ q,
      costaSaddleZeroExtension u (costaArticleFullTorusAction e q) =
        costaArticleCharacter e * costaSaddleZeroExtension u q := by
  intro e q
  have hfix : costaArticleFullTorusAction e (costaTorusProjection omega) =
      costaTorusProjection omega := by
    simpa [costaTorusProjection] using costaArticleFullTorusAction_saddle e
  by_cases hq : q = costaTorusProjection omega
  · subst q
    simp [costaSaddleZeroExtension, hfix]
  · have himage : costaArticleFullTorusAction e q ≠ costaTorusProjection omega := by
      intro h
      apply hq
      apply (costaArticleFullTorusAction e).injective
      calc
        costaArticleFullTorusAction e q = costaTorusProjection omega := h
        _ = costaArticleFullTorusAction e (costaTorusProjection omega) := hfix.symm
    simpa [costaSaddleZeroExtension, hq, himage] using hEquiv e q hq

end SteklovLean.Costa
