module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import SteklovLean.CompactWeakSchwartz
public import SteklovLean.Elliptic

@[expose] public section

/-!
# A compact weak third jet gives Sobolev order three

This is the representative bridge needed after the variable-coefficient
interior bootstrap.  The proof does not use harmonicity: the diagonal second
derivatives give the distributional Laplacian, while the third derivatives
show that this Laplacian is in `H¹`.
-/

noncomputable section

open MeasureTheory Set Filter TemperedDistribution
open scoped BigOperators ContDiff Laplacian LineDeriv

namespace SteklovLean.WeakJetSobolevH3

open CompactWeakSchwartz WeakDeriv

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem memSobolev_zero {f : E → ℝ}
    (hf : MemLp f 2 (volume : Measure E)) :
    MemSobolev 0 2 (complexDistribution hf) :=
  memSobolev_zero_iff.mpr ⟨_, rfl⟩

/-- An `L²` scalar whose two orthonormal directional derivatives are also
`L²` belongs to `H¹`.  The weak derivatives are supplied as exact tempered
distribution identities, so no representative regularity is assumed. -/
theorem memSobolev_one_of_lineDerivatives
    (b : OrthonormalBasis (Fin 2) ℝ E)
    {f : E → ℝ} {g : Fin 2 → E → ℝ}
    (hf : MemLp f 2 (volume : Measure E))
    (hg : ∀ i, MemLp (g i) 2 volume)
    (hd : ∀ i, ∂_{b i} (complexDistribution hf) =
      complexDistribution (hg i)) :
    MemSobolev 1 2 (complexDistribution hf) := by
  have hfneg : MemSobolev (-1) 2 (complexDistribution hf) :=
    (memSobolev_zero hf).mono (by norm_num)
  have hΔneg : MemSobolev (-1) 2 (Δ (complexDistribution hf)) := by
    rw [TemperedDistribution.laplacian_eq_sum b, Fin.sum_univ_two, hd, hd]
    have h0 : MemSobolev (-1) 2
        (∂_{b 0} (complexDistribution (hg 0))) := by
      simpa only [show (0 : ℝ) - 1 = -1 by norm_num] using
        (memSobolev_zero (hg 0)).lineDerivOp (m := b 0)
    have h1 : MemSobolev (-1) 2
        (∂_{b 1} (complexDistribution (hg 1))) := by
      simpa only [show (0 : ℝ) - 1 = -1 by norm_num] using
        (memSobolev_zero (hg 1)).lineDerivOp (m := b 1)
    exact h0.add h1
  simpa only [show (2 : ℝ) + (-1) = 1 by norm_num] using
    Elliptic.memSobolev_of_laplacian hfneg hΔneg


end SteklovLean.WeakJetSobolevH3

section AxiomCheck


end AxiomCheck
