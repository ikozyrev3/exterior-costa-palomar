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

/-! Bounded lifts from one Banach source into a different Banach carrier with
an injective continuous reading. Range membership is proved separately. -/
noncomputable section
namespace SteklovLean.Costa
open Set
variable {X Z F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def linearLiftIntoReading (read : Z →L[ℝ] F) (hinj : Function.Injective read)
    (T : X →L[ℝ] F) (hT : ∀ u, T u ∈ Set.range read) : X →ₗ[ℝ] Z :=
  (LinearEquiv.ofInjective read.toLinearMap hinj).symm.toLinearMap.comp
    (T.toLinearMap.codRestrict read.toLinearMap.range hT)

lemma linearLiftIntoReading_read (read : Z →L[ℝ] F) (hinj : Function.Injective read)
    (T : X →L[ℝ] F) (hT : ∀ u, T u ∈ Set.range read) (u : X) :
    read (linearLiftIntoReading read hinj T hT u) = T u :=
  congrArg Subtype.val ((LinearEquiv.ofInjective read.toLinearMap hinj).apply_symm_apply ⟨T u, hT u⟩)

lemma linearLiftIntoReading_isClosed_graph
    (read : Z →L[ℝ] F) (hinj : Function.Injective read)
    (T : X →L[ℝ] F) (hT : ∀ u, T u ∈ Set.range read) :
    IsClosed ((linearLiftIntoReading read hinj T hT).graph : Set (X × Z)) := by
  have he : ((linearLiftIntoReading read hinj T hT).graph : Set (X × Z)) =
      {p | read p.2 = T p.1} := by
    ext p
    change p.2 = linearLiftIntoReading read hinj T hT p.1 ↔ read p.2 = T p.1
    constructor
    · intro hp
      rw [hp]
      exact linearLiftIntoReading_read read hinj T hT p.1
    · intro hp
      exact (hinj ((linearLiftIntoReading_read read hinj T hT p.1).trans hp.symm)).symm
  rw [he]
  exact isClosed_eq (read.continuous.comp continuous_snd) (T.continuous.comp continuous_fst)

def boundedLiftIntoReading [CompleteSpace X] [CompleteSpace Z]
    (read : Z →L[ℝ] F) (hinj : Function.Injective read)
    (T : X →L[ℝ] F) (hT : ∀ u, T u ∈ Set.range read) : X →L[ℝ] Z :=
  ContinuousLinearMap.ofIsClosedGraph (linearLiftIntoReading_isClosed_graph read hinj T hT)

lemma boundedLiftIntoReading_read [CompleteSpace X] [CompleteSpace Z]
    (read : Z →L[ℝ] F) (hinj : Function.Injective read)
    (T : X →L[ℝ] F) (hT : ∀ u, T u ∈ Set.range read) (u : X) :
    read (boundedLiftIntoReading read hinj T hT u) = T u :=
  linearLiftIntoReading_read read hinj T hT u

end SteklovLean.Costa
