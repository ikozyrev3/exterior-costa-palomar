module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import SteklovLean.Costa.LocalGraphC2Immersion
public import SteklovLean.ImmersionPullbackMetric

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.ImmersionPointwiseSecondFundamentalForm
end SteklovLean.ImmersionPointwiseSecondFundamentalForm

@[expose] public section

noncomputable section
open Bundle MeasureTheory Manifold Set
open scoped Bundle Manifold ContDiff Topology
open SteklovLean.ImmersionPointwiseSecondFundamentalForm
namespace SteklovLean.Costa
local notation "J" => 𝓘(ℝ, ℂ)
local notation "b" => Complex.basisOneI


local instance saddleGraphRiemannianBundle :
    RiemannianBundle (fun q : saddleGraphDomain => TangentSpace J q) := by
  let g := SteklovLean.ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric saddleGraphC2Immersion
  exact ⟨g.toRiemannianMetric⟩

local instance saddleGraphContinuousRiemannianBundle :
    IsContinuousRiemannianBundle ℂ (fun q : saddleGraphDomain => TangentSpace J q) := by
  let g := SteklovLean.ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric saddleGraphC2Immersion
  exact ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩


theorem saddleGraphBasisHaar_eq_volume :
    Module.Basis.addHaar b = (volume : Measure ℂ) := by
  apply (Module.Basis.addHaar_eq_iff b (volume : Measure ℂ)).2
  change volume (parallelepiped (b : Fin 2 → ℂ)) = 1
  have hbfun : (b : Fin 2 → ℂ) = Complex.orthonormalBasisOneI := by
    funext i
    simp [Complex.coe_basisOneI, Complex.coe_orthonormalBasisOneI]
  rw [hbfun]
  exact Complex.orthonormalBasisOneI.volume_parallelepiped


end SteklovLean.Costa


