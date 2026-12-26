module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric
open scoped ContDiff

/-- Reciprocal length of the unnormalized normal to a planar graph. -/
def costaGraphNormalLengthInverse (p : ℝ) : ℝ := (Real.sqrt (1+p^2))⁻¹

/-- The graph normal-length factor is globally smooth. -/
theorem costaGraphNormalLengthInverse_smooth :
    ContDiff ℝ ∞ costaGraphNormalLengthInverse := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  have hp : 0 < 1+p^2 := by positivity
  have hbase : ContDiffAt ℝ ∞ (fun q : ℝ => 1+q^2) p := by fun_prop
  have hsqrt : ContDiffAt ℝ ∞ (fun q : ℝ => Real.sqrt (1+q^2)) p :=
    (Real.contDiffAt_sqrt hp.ne').comp p hbase
  exact hsqrt.inv (Real.sqrt_pos.mpr hp).ne'

/-- On the full slope range used by the tangent chart, the normal-length
factor and its derivative are uniformly bounded, and its derivative is
uniformly Lipschitz. -/
theorem costaGraphNormalLengthInverse_uniform_C1 :
    ∃ C > 0,
      (∀ p ∈ Icc (-(1:ℝ)) 1,
        ‖costaGraphNormalLengthInverse p‖ ≤ C ∧
        ‖deriv costaGraphNormalLengthInverse p‖ ≤ C) ∧
      ∀ p ∈ Icc (-(1:ℝ)) 1, ∀ q ∈ Icc (-(1:ℝ)) 1,
        ‖deriv costaGraphNormalLengthInverse p - deriv costaGraphNormalLengthInverse q‖ ≤ C*‖p-q‖ := by
  let f := costaGraphNormalLengthInverse
  have hf : ContDiff ℝ ∞ f := costaGraphNormalLengthInverse_smooth
  have hd : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hdd : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.mp hd).2
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := f) hf.continuous.continuousOn
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := deriv f) hd.continuous.continuousOn
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := deriv (deriv f)) hdd.continuous.continuousOn
  let C : ℝ := max (max A B) D + 1
  have hC : 0 < C := by
    have := hA (0:ℝ) (by norm_num : (0:ℝ) ∈ Icc (-1) 1)
    dsimp [C]
    have := le_max_left A B
    have := le_max_left (max A B) D
    nlinarith [norm_nonneg (f 0)]
  have hA' : A ≤ C := by dsimp [C]; exact (le_max_left A B).trans ((le_max_left _ _).trans (by linarith))
  have hB' : B ≤ C := by dsimp [C]; exact (le_max_right A B).trans ((le_max_left _ _).trans (by linarith))
  have hD' : D ≤ C := by dsimp [C]; exact (le_max_right _ _).trans (by linarith)
  refine ⟨C,hC,?_,?_⟩
  · intro p hp
    exact ⟨(hA p hp).trans hA',(hB p hp).trans hB'⟩
  · intro p hp q hq
    have hh := (convex_Icc (-(1:ℝ)) 1).norm_image_sub_le_of_norm_deriv_le
      (f := deriv f) (fun x hx => (hd.differentiable (by norm_num)).differentiableAt)
      (fun x hx => (hD x hx).trans hD') hp hq
    simpa only [norm_sub_rev] using hh

end SteklovLean.Costa
