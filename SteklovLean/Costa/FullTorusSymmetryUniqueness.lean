module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.MeasureTheory.Function.L2Space
public import SteklovLean.Costa.TorusTopology

@[expose] public section

/-! Full-torus uniqueness under the premise that the Costa surface is embedded.
All equalities of the geometric map are on its actual regular domain. -/
noncomputable section
namespace SteklovLean.Costa
open Set Filter Topology
open scoped Topology

lemma countable_costaIrregularParameters : (costaRegularParametersᶜ).Countable := by
  have hc : Set.Countable (squareLattice : Set ℂ) := countable_of_Lindelof_of_discrete (X := squareLattice)
  have h₁ := hc.preimage (f := fun z : ℂ => z - 1 / 2) (by
    intro z w h
    linear_combination h)
  have h₂ := hc.preimage (f := fun z : ℂ => z - Complex.I / 2) (by
    intro z w h
    linear_combination h)
  convert! (hc.union h₁).union h₂ using 1
  ext z
  simp [costaRegularParameters, or_assoc]
  tauto

lemma dense_costaRegularParameters : Dense costaRegularParameters := by
  simpa only [compl_compl] using countable_costaIrregularParameters.dense_compl ℝ

lemma dense_costaRegularTorusDomain : Dense costaRegularTorusDomain := by
  have hc : Continuous costaTorusProjection := QuotientAddGroup.continuous_mk
  have him : costaTorusProjection '' costaRegularParameters = costaRegularTorusDomain := by
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (mem_costaRegularTorusDomain z).mpr hz
    · intro hq
      refine ⟨Quotient.out q, ?_, Quotient.out_eq q⟩
      exact (mem_costaRegularTorusDomain _).mp (by simpa only [Quotient.out_eq] using hq)
  intro q
  have h := mem_closure_image hc.continuousAt (dense_costaRegularParameters (Quotient.out q))
  have he : costaTorusProjection (Quotient.out q) = q := Quotient.out_eq q
  simpa only [him, he] using h


end SteklovLean.Costa
