module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.ExternalObliqueSchauder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1200000

theorem costaHolderFamily_equicontinuous {X Y ι : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (α C : ℝ≥0) (hα : 0 < α) (F : ι → X → Y)
    (hF : ∀ i, HolderWith C α (F i)) : Equicontinuous F := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  have hc : ContinuousAt (fun t : ℝ => (C:ℝ) * t ^ (α:ℝ)) 0 :=
    continuousAt_const.mul ((Real.continuous_rpow_const α.coe_nonneg).continuousAt)
  have hzero : (C:ℝ) * (0:ℝ) ^ (α:ℝ) < ε := by
    rw [Real.zero_rpow (by exact_mod_cast ne_of_gt hα),mul_zero]
    exact hε
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp (hc.eventually (gt_mem_nhds hzero))
  refine ⟨δ,hδ,?_⟩
  intro y hy i
  have hy' : dist x y ∈ ball (0:ℝ) δ := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_comm]
    exact hy
  exact ((hF i).dist_le x y).trans_lt (hδ' hy')

theorem costaHolderFamily_compact_closure {X Y : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MetricSpace Y] [ProperSpace Y] (α C R : ℝ≥0) (hα : 0 < α) (y₀ : Y)
    (A : Set (BoundedContinuousFunction X Y)) (hbound : ∀ f ∈ A, ∀ x, dist (f x) y₀ ≤ R)
    (hholder : ∀ f ∈ A, HolderWith C α f) :
    IsCompact (closure A) := by
  apply BoundedContinuousFunction.arzela_ascoli (closedBall y₀ R) (isCompact_closedBall _ _)
  · intro f x hf
    exact hbound f hf x
  · apply costaHolderFamily_equicontinuous α C hα
    intro f
    exact hholder f.val f.property

theorem costaHolderFamily_subsequence {X Y : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MetricSpace Y] [ProperSpace Y] (α C R : ℝ≥0) (hα : 0 < α) (y₀ : Y)
    (F : ℕ → BoundedContinuousFunction X Y)
    (hbound : ∀ n x, dist (F n x) y₀ ≤ R)
    (hholder : ∀ n, HolderWith C α (F n)) :
    ∃ g : BoundedContinuousFunction X Y, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => F (φ n)) atTop (𝓝 g) := by
  let A := Set.range F
  have hc : IsCompact (closure A) := costaHolderFamily_compact_closure α C R hα y₀ A
    (by rintro f ⟨n,rfl⟩ x; exact hbound n x)
    (by rintro f ⟨n,rfl⟩; exact hholder n)
  obtain ⟨g,hg,φ,hφ,hlim⟩ := hc.tendsto_subseq (x := F)
    (fun n => subset_closure ⟨n,rfl⟩)
  exact ⟨g,φ,hφ,hlim⟩

theorem costaHolderOnCompact_subsequence {X Y : Type*} [PseudoMetricSpace X]
    [MetricSpace Y] [ProperSpace Y] (s : Set X) (hs : IsCompact s)
    (α C R : ℝ≥0) (hα : 0 < α) (y₀ : Y) (F : ℕ → X → Y)
    (hbound : ∀ n x, x ∈ s → dist (F n x) y₀ ≤ R)
    (hholder : ∀ n, HolderOnWith C α (F n) s) :
    let : CompactSpace s := isCompact_iff_compactSpace.mp hs
    ∃ g : BoundedContinuousFunction s Y, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => BoundedContinuousFunction.mkOfCompact
        ⟨fun x : s => F (φ n) x, ((hholder (φ n)).continuousOn hα).domRestrict⟩)
        atTop (𝓝 g) := by
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let B (n : ℕ) : BoundedContinuousFunction s Y :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : s => F n x, ((hholder n).continuousOn hα).domRestrict⟩
  have hb (n : ℕ) (x : s) : dist (B n x) y₀ ≤ R := hbound n x x.property
  have hh (n : ℕ) : HolderWith C α (B n) := by
    intro x y
    exact hholder n x x.property y y.property
  obtain ⟨g,φ,hφ,ht⟩ := costaHolderFamily_subsequence α C R hα y₀ B hb hh
  exact ⟨g,φ,hφ,ht⟩

instance costaPlaneHessian_finiteDimensional :
    FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ) := by
  let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ
  let e1 := continuousMultilinearCurryFin1 ℝ CostaGTPlane ℝ
  let e2 := (ContinuousLinearEquiv.refl ℝ CostaGTPlane).arrowCongr e1.toContinuousLinearEquiv
  exact ((e.toLinearEquiv.trans e2.toLinearEquiv).symm).finiteDimensional


end SteklovLean.Costa
