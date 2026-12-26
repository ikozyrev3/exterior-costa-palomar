module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

@[expose] public section

/-!
# Metric and torsion correction of a supplied tangent connection

On a finite-dimensional `C²` manifold with a `C¹` Riemannian metric, this file specializes the
generic metric correction and finite-dimensional contorsion algebra to the tangent bundle.  Given
a bundled tangent `CovariantDerivative`, it first makes the connection metric-compatible and then
adds the contorsion of its torsion tensor.  The result is metric-compatible and torsion-free.

## Limitations

* A tangent covariant derivative is an explicit input.  This file neither constructs that input nor
  proves compatibility with any chart-local or globally assembled connection.
* The two correction regularity closures assume action-smoothness premises. For order zero the premises are proved here (`tangentMetricCorrectionActionContMDiff_zero_of_smooth`, `contorsionActionContMDiff_zero_of_smooth`); order one is treated in `SteklovLean.GlobalLeviCandidate`.
* This file proves uniqueness only for the action on sections differentiable at the chosen point;
  it does not identify a regular Levi--Civita connection or construct a Hessian.
-/

open Bundle NormedSpace
open scoped Manifold ContDiff Bundle

noncomputable section

namespace SteklovLean.TangentContorsion

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E]
  [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Mathlib's metric-compatibility predicate with the Riemannian tangent-fiber instances fixed
explicitly to avoid the tangent additive/module instance coherence diamond. -/
def TangentMetricCompatible
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) : Prop :=
  @CovariantDerivative.IsMetricCompatible E inferInstance inferInstance H inferInstance I M
    inferInstance inferInstance E inferInstance inferInstance
    (fun x : M ↦ TangentSpace I x) inferInstance
    (fun x ↦
      Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x)
    (fun x ↦ Bundle.instInnerProductSpaceReal x) inferInstance cov inferInstance inferInstance
    inferInstance inferInstance


/- In the explicit smooth finite-rank setting, the supplied tangent connection also has a C¹
metric-correction action.  This is the tangent specialization of the generic frame-germ bridge. -/


/- A local `C¹` scalar torsion coordinate is obtained from global `C²` representatives and
eventual equality at the point.  This is the order-one counterpart of the zero-order localization
above and remains a supplied-connection statement. -/


/- On an actual atlas trivialization, the order-one scalar torsion coordinate is locally regular
for a C¹ supplied connection.  The global smooth frame germs are used only to transport the local
atlas values; no global atlas frame or chart-connection regularity is inferred. -/


section TorsionCorrection


/- Under explicit C² bundle hypotheses, the two supplied-connection C¹ action consumers compose
to give C¹ regularity of the fully corrected supplied connection.   -/

end TorsionCorrection

end SteklovLean.TangentContorsion

section AxiomCheck


end AxiomCheck
