module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import SteklovLean.Costa.LocalGraphRegularity
public import SteklovLean.Costa.OpenGraphImmersion

@[expose] public section

/-!
# A genuine C2Immersion for the actual local saddle graph

The domain is an open neighbourhood of zero where the actual height is
analytic and the inverse horizontal chart lands in the primitive disk.
The immersion is proved equal to the Euclidean-coordinate reading of the
already constructed parametrization, after the actual inverse chart.
Minimality is not a statement of this file.
-/
noncomputable section
namespace SteklovLean.Costa
open Manifold Metric Set
open scoped Manifold ContDiff Topology

/-- A real open planar domain for the actual local saddle graph. -/
def saddleGraphDomain : TopologicalSpace.Opens ℂ :=
  ⟨{q | AnalyticAt ℝ saddleGraphHeight q} ∩
    (saddleHorizontalChart.target ∩
      (saddleHorizontalChart.symm : ℂ → ℂ) ⁻¹' ball omega saddlePrimitiveRadius),
    (isOpen_analyticAt ℝ saddleGraphHeight).inter
      (saddleHorizontalChart.symm.isOpen_inter_preimage isOpen_ball)⟩

lemma zero_mem_saddleGraphDomain : (0 : ℂ) ∈ saddleGraphDomain := by
  refine ⟨analyticAt_saddleGraphHeight, zero_mem_saddleHorizontalChart_target, ?_⟩
  change saddleHorizontalChart.symm 0 ∈ ball omega saddlePrimitiveRadius
  rw [saddleHorizontalChart_symm_zero]
  exact mem_ball_self saddlePrimitiveRadius_pos

lemma contDiffOn_saddleGraphDomain : ContDiffOn ℝ 2 saddleGraphHeight saddleGraphDomain := by
  intro q hq
  exact hq.1.contDiffAt.contDiffWithinAt


/-- A real, nonempty two-dimensional graph immersion into Euclidean three-space. -/
def saddleGraphC2Immersion :
    SteklovLean.ImmersionCoordinates.C2Immersion (M := saddleGraphDomain) 𝓘(ℝ, ℂ) :=
  openGraphC2Immersion saddleGraphDomain saddleGraphHeight contDiffOn_saddleGraphDomain


lemma saddleGraphC2Immersion_eq_parametrization (q : saddleGraphDomain) :
    saddleGraphC2Immersion.toFun q =
      WithLp.toLp 2 (saddleParametrization (saddleHorizontalChart.symm q.val)) := by
  have htarget : q.val ∈ saddleHorizontalChart.target := q.property.2.1
  have hsource := saddleHorizontalChart.map_target htarget
  have hH := saddleHorizontalChart.right_inv htarget
  rw [saddleHorizontalChart_coe] at hH
  have hgraph := saddleParametrization_eq_graph hsource
  rw [hH] at hgraph
  change WithLp.toLp 2 ![q.val.re, q.val.im, saddleGraphHeight q.val] =
    WithLp.toLp 2 (saddleParametrization (saddleHorizontalChart.symm q.val))
  exact congrArg (WithLp.toLp 2) hgraph.symm


end SteklovLean.Costa


