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

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Topology

/-- Finite disjoint continuous graphs with a common continuous horizontal
readout are relatively clopen in their union. -/
theorem costaFiniteGraphs_clopen {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] [T2Space F] (U : Set E) (hU : IsOpen U)
    (g : Fin 3 → E → F) (r : F → E) (hr : Continuous r)
    (hg : ∀ i, ContinuousOn (g i) U)
    (hleft : ∀ i x, x ∈ U → r (g i x) = x)
    (hsep : ∀ i j, i ≠ j → Disjoint (g i '' U) (g j '' U)) :
    ∀ i, IsClopen {p : (⋃ j, g j '' U) | p.val ∈ g i '' U} := by
  let A : Set F := ⋃ j, g j '' U
  have hA : ∀ p ∈ A, r p ∈ U := by
    intro p hp
    obtain ⟨j,x,hx,rfl⟩ := mem_iUnion.mp hp
    simpa [hleft j x hx] using hx
  let J : A → (r ⁻¹' U) := fun p => ⟨p.val,hA p.val p.property⟩
  have hJ : Continuous J := continuous_subtype_val.subtype_mk _
  have hclosed (i : Fin 3) : IsClosed {p : A | p.val ∈ g i '' U} := by
    have hG : Continuous (fun w : (r ⁻¹' U) => g i (r w.val)) := by
      apply continuous_iff_continuousAt.mpr
      intro w
      have hk : ContinuousAt (fun v : (r ⁻¹' U) => r v.val) w :=
        (hr.comp continuous_subtype_val).continuousAt
      change ContinuousAt ((g i) ∘ (fun v : (r ⁻¹' U) => r v.val)) w
      exact ((hg i).continuousAt (hU.mem_nhds w.property)).comp (f := fun v : (r ⁻¹' U) => r v.val) hk
    have hc : IsClosed {w : (r ⁻¹' U) | g i (r w.val) = w.val} :=
      isClosed_eq hG continuous_subtype_val
    have heq : {p : A | p.val ∈ g i '' U} =
        J ⁻¹' {w : (r ⁻¹' U) | g i (r w.val) = w.val} := by
      ext p
      constructor
      · rintro ⟨x,hx,he⟩
        change g i (r p.val) = p.val
        rw [← he, hleft i x hx]
      · intro he
        exact ⟨r p.val,hA p.val p.property,he⟩
    rw [heq]
    exact hc.preimage hJ
  intro i
  refine ⟨hclosed i, ?_⟩
  have hc : IsClosed (⋃ j ∈ Finset.univ.erase i, {p : A | p.val ∈ g j '' U}) :=
    isClosed_biUnion_finset (fun j _ => hclosed j)
  have heq : {p : A | p.val ∈ g i '' U}ᶜ =
      ⋃ j ∈ Finset.univ.erase i, {p : A | p.val ∈ g j '' U} := by
    ext p
    constructor
    · intro hn
      obtain ⟨j,hj⟩ := mem_iUnion.mp p.property
      have hji : j ≠ i := by
        intro eq
        subst j
        exact hn hj
      exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨by simp [hji],hj⟩⟩
    · intro hp hi
      obtain ⟨j,hj,hpj⟩ := mem_iUnion₂.mp hp
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      exact (Set.disjoint_left.mp (hsep j i hji)) hpj hi
  have ho := hc.isOpen_compl
  rw [← heq, compl_compl] at ho
  exact ho


open CostaChallenge Complex Filter Metric
open scoped ContDiff NNReal RealInnerProductSpace
set_option maxHeartbeats 2500000


end SteklovLean.Costa
