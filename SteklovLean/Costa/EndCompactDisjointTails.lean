module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.RegularEndGraphs

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Set Topology Metric
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 2500000

/-- A compact-core union of finitely many separated graph tails can be made
into an exact disjoint complement of a larger compact core. The common
horizontal readout is norm non-increasing and recovers every graph parameter. -/
theorem costaFiniteGraphTails_compact_complement
    (V K : Set CostaAmbient) (hK : IsCompact K) (g : Fin 3 → CostaEndPlane → CostaAmbient)
    (readout : CostaAmbient → CostaEndPlane) (S : ℝ) (hS : 0 < S)
    (hread : ∀ i x, readout (g i x) = x) (hreadBound : ∀ y, ‖readout y‖ ≤ ‖y‖)
    (hcont : ∀ i, ContinuousOn (g i) {x | S ≤ ‖x‖})
    (hsep : ∀ i j, i ≠ j → Disjoint (g i '' {x | S ≤ ‖x‖}) (g j '' {x | S ≤ ‖x‖}))
    (hV : V = K ∪ ⋃ i, g i '' {x | S ≤ ‖x‖}) :
    ∃ R : ℝ, S ≤ R ∧ ∃ K' : Set CostaAmbient, IsCompact K' ∧ K' ⊆ V ∧
      V \ K' = ⋃ i, g i '' {x | R < ‖x‖} := by
  obtain ⟨B,hB⟩ := hK.isBounded.subset_closedBall (0 : CostaAmbient)
  let R := max S (B+1)
  have hSR : S ≤ R := le_max_left _ _
  have hBR : B < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let A : Set CostaEndPlane := {x | S ≤ ‖x‖ ∧ ‖x‖ ≤ R}
  have hAclosed : IsClosed A := (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
  have hAsub : A ⊆ closedBall (0 : CostaEndPlane) R := by
    intro x hx
    simpa only [mem_closedBall,dist_zero_right] using hx.2
  have hA : IsCompact A := (isCompact_closedBall (0 : CostaEndPlane) R).of_isClosed_subset hAclosed hAsub
  have hAsmall : A ⊆ {x : CostaEndPlane | S ≤ ‖x‖} := fun x hx => hx.1
  have hI : IsCompact (⋃ i, g i '' A) := isCompact_iUnion (fun i => hA.image_of_continuousOn ((hcont i).mono hAsmall))
  let K' := K ∪ ⋃ i, g i '' A
  have hK' : IsCompact K' := hK.union hI
  have hKsub : K ⊆ V := by rw [hV]; exact subset_union_left
  have hIsub : (⋃ i, g i '' A) ⊆ V := by
    intro y hy
    obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hy
    rw [hV]
    exact Or.inr (mem_iUnion.mpr ⟨i,x,hx.1,rfl⟩)
  have hKsub' : K' ⊆ V := union_subset hKsub hIsub
  have hKbound (y : CostaAmbient) (hy : y ∈ K) : ‖y‖ ≤ B := by
    have hh := hB hy
    simpa only [mem_closedBall,dist_zero_right] using hh
  have hbig (i : Fin 3) (x : CostaEndPlane) (hx : R < ‖x‖) : g i x ∉ K' := by
    intro hmem
    rcases hmem with hmem | hmem
    · have hh : ‖x‖ ≤ ‖g i x‖ := by simpa only [hread] using hreadBound (g i x)
      have hk := hKbound _ hmem
      linarith
    · obtain ⟨j,y,hy,heq⟩ := mem_iUnion.mp hmem
      by_cases hij : i = j
      · subst j
        have hxy : y = x := by simpa only [hread] using congrArg readout heq
        rw [hxy] at hy
        exact (not_lt_of_ge hy.2) hx
      · have hxi : g i x ∈ g i '' {z : CostaEndPlane | S ≤ ‖z‖} :=
          ⟨x,hSR.trans hx.le,rfl⟩
        have hxj : g i x ∈ g j '' {z : CostaEndPlane | S ≤ ‖z‖} := ⟨y,hy.1,heq⟩
        exact (Set.disjoint_left.mp (hsep i j hij)) hxi hxj
  refine ⟨R,hSR,K',hK',hKsub',?_⟩
  ext y
  constructor
  · rintro ⟨hy,hn⟩
    rw [hV] at hy
    rcases hy with hy | hy
    · exact (hn (Or.inl hy)).elim
    · obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hy
      by_cases hlarge : R < ‖x‖
      · exact mem_iUnion.mpr ⟨i,x,hlarge,rfl⟩
      · have ha : x ∈ A := ⟨hx,le_of_not_gt hlarge⟩
        exact (hn (Or.inr (mem_iUnion.mpr ⟨i,x,ha,rfl⟩))).elim
  · intro hy
    obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hy
    refine ⟨?_,hbig i x hx⟩
    rw [hV]
    exact Or.inr (mem_iUnion.mpr ⟨i,x,hSR.trans hx.le,rfl⟩)


end SteklovLean.Costa
