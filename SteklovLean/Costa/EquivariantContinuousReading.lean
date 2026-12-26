module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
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
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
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
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

/-! Closed character-equivariant subspaces defined through a continuous reading. -/
noncomputable section
namespace SteklovLean.Costa
open Set

variable {X E G : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def readingCharacterSubmodule (read : E →L[ℝ] C(X, ℝ))
    (act : G → X → X) (χ : G → ℝ) : Submodule ℝ E where
  carrier := {u | ∀ g x, read u (act g x) = χ g * read u x}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv g x
    simp only [map_add, ContinuousMap.add_apply, hu g x, hv g x, mul_add]
  smul_mem' := by
    intro a u hu g x
    simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, hu g x]
    ring

lemma readingCharacterSubmodule_isClosed (read : E →L[ℝ] C(X, ℝ))
    (act : G → X → X) (χ : G → ℝ) :
    IsClosed (readingCharacterSubmodule read act χ : Set E) := by
  have he : (readingCharacterSubmodule read act χ : Set E) =
      ⋂ g, ⋂ x, {u | read u (act g x) = χ g * read u x} := by
    ext u
    simp only [mem_iInter, mem_ofPred_eq]
    rfl
  rw [he]
  apply isClosed_iInter
  intro g
  apply isClosed_iInter
  intro x
  exact isClosed_eq
    (((ContinuousMap.evalCLM (R := ℝ) (act g x)).comp read).continuous)
    (continuous_const.mul (((ContinuousMap.evalCLM (R := ℝ) x).comp read).continuous))


lemma readingCharacterSubmodule_range (read : E →L[ℝ] C(X, ℝ))
    (act : G → X → X) (χ : G → ℝ) :
    Set.range (read.comp (readingCharacterSubmodule read act χ).subtypeL) =
      {f | f ∈ Set.range read ∧ ∀ g x, f (act g x) = χ g * f x} := by
  ext f
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨⟨u.val, rfl⟩, u.property⟩
  · rintro ⟨⟨u, hu⟩, hf⟩
    refine ⟨⟨u, ?_⟩, hu⟩
    change ∀ g x, read u (act g x) = χ g * read u x
    simpa only [hu] using hf

end SteklovLean.Costa
