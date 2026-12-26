module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.ImmersionMinimalCoordinates
end SteklovLean.ImmersionMinimalCoordinates

@[expose] public section

/-! Exact pointwise calculus for the first variation of the minimal-graph
curvature numerator. The six scalar curves are the two first-derivative and
four ordered second-derivative entries of a graph two-jet. This is a local
jet identity; it does not assert that a global Costa deformation exists. -/
noncomputable section
namespace SteklovLean.Costa
open Filter
open SteklovLean.ImmersionMinimalCoordinates


/-- The first-order Taylor remainder of a differentiable map at `a`, evaluated
at `x`. -/
def costaFirstOrderRemainder {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (a x : E) : F :=
  f x - f a - fderiv ℝ f a (x - a)

/-- On a convex set, a Lipschitz bound for the derivative gives the article's
quadratic difference estimate for the first-order remainder. The radius bound
is stated on the whole set, so later geometric applications must prove it for
their actual chart and deformation jets. -/
theorem costaFirstOrderRemainder_difference_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Set E) (hs : Convex ℝ s) (f : E → F)
    (a x y : E) (_ha : a ∈ s) (hx : x ∈ s) (hy : y ∈ s)
    (K R : ℝ) (hK : 0 ≤ K)
    (hRadius : ∀ z ∈ s, ‖z - a‖ ≤ R)
    (hf : ∀ z ∈ s, DifferentiableAt ℝ f z)
    (hDerivative : ∀ z ∈ s,
      ‖fderiv ℝ f z - fderiv ℝ f a‖ ≤ K * ‖z - a‖) :
    ‖costaFirstOrderRemainder f a y - costaFirstOrderRemainder f a x‖ ≤
      K * R * ‖y - x‖ := by
  let g : E → F := fun z ↦ f z - f a - fderiv ℝ f a (z - a)
  have hG : ∀ z ∈ s, HasFDerivWithinAt g
      (fderiv ℝ f z - fderiv ℝ f a) s z := by
    intro z hz
    have hid : HasFDerivAt (fun w : E ↦ w - a)
        (ContinuousLinearMap.id ℝ E) z := (hasFDerivAt_id z).sub_const a
    have hlinear : HasFDerivAt
        (fun w : E ↦ fderiv ℝ f a (w - a)) (fderiv ℝ f a) z := by
      exact (fderiv ℝ f a).hasFDerivAt.comp z hid
    have hsubtract : HasFDerivAt (fun w : E ↦ f w - f a)
        (fderiv ℝ f z) z := (hf z hz).hasFDerivAt.sub_const (f a)
    change HasFDerivWithinAt
      (fun w : E ↦ f w - f a - fderiv ℝ f a (w - a))
      (fderiv ℝ f z - fderiv ℝ f a) s z
    exact (hsubtract.sub hlinear).hasFDerivWithinAt
  have hBound : ∀ z ∈ s,
      ‖(fderiv ℝ f z - fderiv ℝ f a) - (0 : E →L[ℝ] F)‖ ≤ K * R := by
    intro z hz
    rw [sub_zero]
    exact (hDerivative z hz).trans
      (mul_le_mul_of_nonneg_left (hRadius z hz) hK)
  have hMeanValue := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    hG hBound hx hy
  simpa [g, costaFirstOrderRemainder] using hMeanValue


end SteklovLean.Costa


