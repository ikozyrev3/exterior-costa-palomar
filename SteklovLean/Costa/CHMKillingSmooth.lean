module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import SteklovLean.Costa.CHMNormal

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Costa.CHMManifold
end SteklovLean.Costa.CHMManifold

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Topology Complex Manifold CHMManifold
open scoped ContDiff Manifold
variable {k : ℕ}

theorem chmNormal_smooth : ContDiff ℝ ∞ chmNormal := by
  have hn : ContDiff ℝ ∞ Complex.normSq := by
    simp only [show Complex.normSq = (fun z : ℂ => z.re * z.re + z.im * z.im) from
      funext Complex.normSq_apply]
    exact (reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)
  have hf : ContDiff ℝ ∞ (fun q : ℂ => 2 / (1 + q.normSq)) :=
    contDiff_const.div (contDiff_const.add hn) (fun q => (chmNormal_den_pos q).ne')
  exact ((ofRealCLM.contDiff.comp hf).mul conjCLE.contDiff).prodMk
    ((contDiff_const.sub hn).div (contDiff_const.add hn) (fun q => (chmNormal_den_pos q).ne'))


end SteklovLean.Costa
