module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.SmoothSeries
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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Costa.ArticleEndLabel

@[expose] public section

/-! Local ODE existence for the full article cutoff field and an all-time
integral curve on its inner meridian plateau. -/
noncomputable section
namespace SteklovLean.Costa

open Filter
open Manifold
open Set
open scoped ContDiff Topology


/-- Every nonzero point in the inner article plateau has an explicit integral
curve of the full cutoff field for all real times. The curve is exactly the
sphere-preserving meridian path, since its norm stays at the initial radius. -/
theorem costaArticleCutoffField_meridianPath_isGlobalSolution
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (F : CostaAmbient → CostaAmbient) (x : CostaAmbient)
    (hx : x ≠ 0) (hinner : ‖x‖ ≤ 2 * ρ) :
    costaSphericalMeridianPath x 0 = x ∧
      ∀ t : ℝ,
        HasDerivAt (costaSphericalMeridianPath x)
          (costaArticleCutoffField ρ R F costaArticleEndLabel
            (costaSphericalMeridianPath x t)) t := by
  constructor
  · exact costaSphericalMeridianPath_zero x hx
  · intro t
    have hnormsq := costaSphericalMeridianPath_norm_sq x t hx
    have hnorm : ‖costaSphericalMeridianPath x t‖ = ‖x‖ := by
      nlinarith [hnormsq, norm_nonneg (costaSphericalMeridianPath x t), norm_nonneg x]
    have hfield : costaArticleCutoffField ρ R F costaArticleEndLabel
        (costaSphericalMeridianPath x t) =
          costaSphericalMeridianField (costaSphericalMeridianPath x t) :=
      costaArticleCutoffField_eq_meridian ρ R hρ hgap F costaArticleEndLabel
        (costaSphericalMeridianPath x t) (by rw [hnorm]; exact hinner)
    rw [hfield]
    exact costaSphericalMeridianPath_hasDerivAt x hx t


end SteklovLean.Costa
