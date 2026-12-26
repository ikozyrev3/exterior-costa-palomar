module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.MeasureTheory.Function.L2Space

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

open MeasureTheory Bundle
open scoped Manifold
noncomputable section

/-!
# A deliberately incomplete second-order pre-carrier

This file records the finite Hessian slot needed for the paper's weighted second-order space.
It is deliberately **not** called `W22` and is not made a `Submodule`: for a merely supplied
covariant derivative this file has no theorem that the Hessian operator norm is measurable.
The explicit measurability hypotheses in the closure lemmas are therefore hypotheses.
-/

namespace SteklovLean.SecondOrderPre

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
  (rho : M → ℝ) (δ : ℝ)


/-- At the exact surface dimension, every tangent fibre has a pointwise orthonormal basis indexed
by `Fin 2`.  This is choice fibre-by-fibre, not a continuous local frame and not a tangent-bundle
trivialization; it is sufficient for the pointwise trace estimate and removes an arbitrary basis
parameter from the supplied-connection Laplace bridge. -/
noncomputable def pointwiseOrthonormalBasisFin2 (hE : Module.finrank ℝ E = 2) :
    ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) := fun x ↦ by
  letI : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  letI : CompleteSpace (TangentSpace I x) :=
    FiniteDimensional.complete ℝ (TangentSpace I x)
  let hfin : Module.finrank ℝ (TangentSpace I x) = 2 :=
    (VectorBundle.finrank_eq ℝ E (TangentSpace I) x).trans hE
  exact (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (Fin.castOrderIso hfin)


/- A continuous scalar density is locally in every finite Lp slot.  The restriction is explicit:
this lemma does not promote local finiteness to global integrability. -/
omit [SecondCountableTopology M] in
set_option linter.style.haveILetI false in
theorem memLp_restrict_compact_of_continuousOn
    {ν : Measure M} [T2Space M] [IsFiniteMeasureOnCompacts ν] {K : Set M} {g : M → ℝ}
    (hK : IsCompact K) (hg : ContinuousOn g K) :
    MemLp g 2 (ν.restrict K) := by
  haveI : IsFiniteMeasure (ν.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg
  exact MemLp.of_bound (hg.aemeasurable hK.measurableSet).aestronglyMeasurable C
    (ae_restrict_of_forall_mem hK.measurableSet fun x hx ↦ hC x hx)


/- The local frame density therefore has a finite restricted weighted L2 slot on every compact
set once the supplied connection and gradient provide its restriction-level continuity. -/


/- A fixed tangent-bundle trivialization supplies the concrete local frame used by the compact
restricted bridge.  The model basis is intentionally arbitrary: without a separate
orthonormalization theorem this is a coordinate-frame density, not yet the paper's
Hilbert--Schmidt density. -/


/- The dimension-two trace estimate can be read directly against the invariant density.  This
   removes only the presentation-level frame witness; it does not construct a Levi--Civita
   connection or a paper `W^(2,2)` domain. -/


/- The same seminorm inequality in the paper's target slot.  The only step is the proved weight
identity `mu₂(δ) = mu₀(δ+2)`; this still carries a supplied pointwise frame, not a global W²,² map. -/

/- The invariant Hilbert--Schmidt presentation has the same exact target-slot estimate.  This is
   only the weight-shifted norm inequality for a supplied connection; it is not a bounded map on
   the paper's completed `W^(2,2)` space and does not identify that connection with Levi--Civita. -/

/- The operator-norm version relates the finite Hessian slot of `Data` to the `W^{0,2}_{δ+2}` target.  The
pointwise basis and the regularity of the connection are premises. -/


end SteklovLean.SecondOrderPre

section AxiomCheck


end AxiomCheck
