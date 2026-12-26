module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.PSeries
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import SteklovLean.Costa.TorusTopology

@[expose] public section

/-! Local saddle modes with no regularity assumption at the saddle itself. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Filter Manifold
open scoped Topology Manifold ContDiff ComplexConjugate

lemma costaTorusProjection_eventually_ne_center (a : ℂ) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), costaTorusProjection (a + w) ≠ costaTorusProjection a := by
  obtain ⟨U, hU, haU, hinj⟩ := isLocalHomeomorph_costaTorusProjection.isLocallyInjective a
  have hc : ContinuousAt (fun w : ℂ ↦ a + w) 0 := continuousAt_const.add continuousAt_id
  have hU' : ∀ᶠ w in 𝓝 (0 : ℂ), a + w ∈ U :=
    hc.eventually (by
      change U ∈ 𝓝 (a + 0)
      simpa only [add_zero] using hU.mem_nhds haU)
  filter_upwards [hU'.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hn he
  have hz := hinj hw haU he
  have hw0 : w = 0 := by simpa only [add_eq_left] using hz
  exact hn hw0


end SteklovLean.Costa
