module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Complex
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.TietzeExtension

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric
open scoped Topology
set_option maxHeartbeats 2000000

/-- In dimension at least two, every strict norm-exterior is path connected. -/
theorem costaNormExterior_isPathConnected {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hrank : 1 < Module.rank ℝ E) (R : ℝ) (hR : 0 ≤ R) :
    IsPathConnected {x : E | R < ‖x‖} := by
  let φ : E → E := fun x => (1 + R / ‖x‖) • x
  have hcont : ContinuousOn φ ({0}ᶜ : Set E) := by
    intro x hx
    have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (by simpa using hx)
    exact ((continuousAt_const.add (continuousAt_const.div₀ continuousAt_id.norm hx0)).smul
      continuousAt_id).continuousWithinAt
  have himage : φ '' ({0}ᶜ : Set E) = {x : E | R < ‖x‖} := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr (by simpa using hy)
      have ha : 0 < 1 + R / ‖y‖ := by positivity
      change R < ‖(1 + R / ‖y‖) • y‖
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
      have he : (1 + R / ‖y‖) * ‖y‖ = ‖y‖ + R := by field_simp <;> ring
      linarith
    · intro hx
      change R < ‖x‖ at hx
      have hxpos : 0 < ‖x‖ := lt_of_le_of_lt hR hx
      have hsub : 0 < ‖x‖ - R := sub_pos.mpr hx
      let a : ℝ := (‖x‖ - R) / ‖x‖
      let y : E := a • x
      have ha : 0 < a := div_pos hsub hxpos
      have hyNorm : ‖y‖ = ‖x‖ - R := by
        dsimp [y]
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
        dsimp [a]
        field_simp
      have hy0 : y ≠ 0 := norm_pos_iff.mp (hyNorm ▸ hsub)
      refine ⟨y,by simpa using hy0,?_⟩
      change (1 + R / ‖y‖) • y = x
      rw [hyNorm]
      dsimp [y]
      rw [smul_smul]
      have hid : (1 + R / (‖x‖ - R)) * a = 1 := by
        dsimp [a]
        field_simp
        <;> ring
      rw [hid,one_smul]
  rw [← himage]
  exact (isPathConnected_compl_singleton_of_one_lt_rank hrank (0:E)).image' hcont

end SteklovLean.Costa
