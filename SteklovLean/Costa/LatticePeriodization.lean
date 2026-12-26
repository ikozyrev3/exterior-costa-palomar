module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Costa.TorusTopology

@[expose] public section

/-! Locally finite sums over the actual square lattice. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter Set
open scoped Topology ContDiff

lemma costaSquareLattice_norm_tendsto :
    Tendsto (fun l : squareLattice ↦ ‖(l : ℂ)‖) cofinite atTop := by
  have hd : IsDiscrete (squareLattice : Set ℂ) :=
    isDiscrete_iff_discreteTopology.mpr (by change DiscreteTopology squareLattice; infer_instance)
  have h := squareLattice.toAddSubgroup.tendsto_coe_cofinite_of_discrete hd
  exact tendsto_norm_cocompact_atTop.comp h

lemma costaSquareLattice_finite_norm_sublevel (R : ℝ) :
    {l : squareLattice | ‖(l : ℂ)‖ ≤ R}.Finite := by
  have h := costaSquareLattice_norm_tendsto.eventually (eventually_gt_atTop R)
  simpa only [not_lt] using eventually_cofinite.mp h

def costaLatticePeriodization (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  ∑' l : squareLattice, f (z + l)

lemma costaLatticePeriodization_local_support (f : ℂ → ℝ) (hf : HasCompactSupport f) (z : ℂ) :
    ∃ S : Finset squareLattice, ∀ w ∈ Metric.ball z 1, ∀ l : squareLattice,
      l ∉ S → f (w + l) = 0 := by
  obtain ⟨M, hMpos, hM⟩ := hf.isBounded.exists_pos_norm_lt
  let S := (costaSquareLattice_finite_norm_sublevel (M + ‖z‖ + 1)).toFinset
  refine ⟨S, fun w hw l hl ↦ ?_⟩
  by_contra hfl
  have hs : w + (l : ℂ) ∈ tsupport f := subset_closure hfl
  have hbound := hM (w + l) hs
  have hw' : ‖w - z‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
  have hnormw := norm_le_norm_sub_add w z
  have hnorml : ‖(l : ℂ)‖ ≤ ‖w + l‖ + ‖w‖ := by
    simpa only [add_sub_cancel_left] using norm_sub_le (w + (l : ℂ)) w
  have hnot : ¬‖(l : ℂ)‖ ≤ M + ‖z‖ + 1 := by simpa only [S, Set.Finite.mem_toFinset, Set.mem_setOf_eq] using hl
  exact hnot (by linarith)

lemma costaLatticePeriodization_local_sum (f : ℂ → ℝ) (hf : HasCompactSupport f) (z : ℂ) :
    ∃ S : Finset squareLattice, ∀ w ∈ Metric.ball z 1,
      costaLatticePeriodization f w = ∑ l ∈ S, f (w + l) := by
  obtain ⟨S, hS⟩ := costaLatticePeriodization_local_support f hf z
  exact ⟨S, fun w hw ↦ tsum_eq_sum (hS w hw)⟩

lemma costaLatticePeriodization_summable (f : ℂ → ℝ) (hf : HasCompactSupport f) (z : ℂ) :
    Summable (fun l : squareLattice ↦ f (z + l)) := by
  obtain ⟨S, hS⟩ := costaLatticePeriodization_local_support f hf z
  exact summable_of_ne_finset_zero (hS z (Metric.mem_ball_self zero_lt_one))

lemma costaLatticePeriodization_add_period (f : ℂ → ℝ) (l : squareLattice) (z : ℂ) :
    costaLatticePeriodization f (z + l) = costaLatticePeriodization f z := by
  unfold costaLatticePeriodization
  have h := (Equiv.addLeft l).tsum_eq (fun m : squareLattice ↦ f (z + m))
  simpa only [Equiv.coe_addLeft, Submodule.coe_add, add_assoc] using h

lemma costaLatticePeriodization_contDiffAt (f : ℂ → ℝ) (hf : HasCompactSupport f)
    (z : ℂ) (hfd : ∀ l : squareLattice, ContDiffAt ℝ ∞ f (z + l)) :
    ContDiffAt ℝ ∞ (costaLatticePeriodization f) z := by
  obtain ⟨S, hS⟩ := costaLatticePeriodization_local_sum f hf z
  have hc : ContDiffAt ℝ ∞ (fun w : ℂ ↦ ∑ l ∈ S, f (w + l)) z :=
    ContDiffAt.sum (fun l _ ↦ (hfd l).comp z (contDiffAt_id.add contDiffAt_const))
  apply hc.congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds z zero_lt_one] with w hw
  exact hS w hw

lemma costaLatticePeriodization_contDiff (f : ℂ → ℝ) (hf : HasCompactSupport f)
    (hfd : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (costaLatticePeriodization f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  obtain ⟨S, hS⟩ := costaLatticePeriodization_local_sum f hf z
  have hc : ContDiff ℝ ∞ (fun w : ℂ ↦ ∑ l ∈ S, f (w + l)) :=
    ContDiff.sum (fun l _ ↦ hfd.comp (contDiff_id.add contDiff_const))
  apply hc.contDiffAt.congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds z zero_lt_one] with w hw
  exact hS w hw

lemma costaSquareLattice_norm_ge_one (l : squareLattice) (hl : l ≠ 0) :
    1 ≤ ‖(l : ℂ)‖ := by
  by_contra h
  have hnorm : ‖(l : ℂ)‖ < 1 := lt_of_not_ge h
  obtain ⟨m, n, he⟩ := PeriodPair.mem_lattice.mp l.property
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp [squarePeriods] at hr hi
  have hmr : |(m : ℝ)| < 1 := by
    rw [hr]
    exact (Complex.abs_re_le_norm (l : ℂ)).trans_lt hnorm
  have hnr : |(n : ℝ)| < 1 := by
    rw [hi]
    exact (Complex.abs_im_le_norm (l : ℂ)).trans_lt hnorm
  have hmlo : (-1 : ℤ) < m := by exact_mod_cast (abs_lt.mp hmr).1
  have hmhi : m < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hmr).2
  have hnlo : (-1 : ℤ) < n := by exact_mod_cast (abs_lt.mp hnr).1
  have hnhi : n < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hnr).2
  have hm : m = 0 := by omega
  have hn : n = 0 := by omega
  apply hl
  apply Subtype.ext
  simpa only [hm, hn, Int.cast_zero, zero_mul, zero_add] using! he.symm

lemma costaLatticePeriodization_eq_near_origin (f : ℂ → ℝ)
    (hf : ∀ w, 1 / 4 < ‖w‖ → f w = 0) (z : ℂ) (hz : ‖z‖ < 1 / 2) :
    costaLatticePeriodization f z = f z := by
  have h : (∑' l : squareLattice, f (z + l)) = f (z + (0 : squareLattice)) := by
    apply tsum_eq_single
    intro l hl
    apply hf
    have hn := costaSquareLattice_norm_ge_one l hl
    have htriangle : ‖(l : ℂ)‖ ≤ ‖z + l‖ + ‖z‖ := by
      simpa only [add_sub_cancel_left] using norm_sub_le (z + (l : ℂ)) z
    linarith
  simpa only [costaLatticePeriodization, Submodule.coe_zero, add_zero] using h

def costaTorusPeriodization (f : ℂ → ℝ) : CostaParameterTorus → ℝ :=
  Quotient.lift (costaLatticePeriodization f) (by
    intro z w h
    have hm : z - w ∈ squareLattice := QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.sound h)
    have hp := costaLatticePeriodization_add_period f ⟨z - w, hm⟩ w
    simpa only [add_sub_cancel] using hp)

lemma costaTorusPeriodization_coe (f : ℂ → ℝ) (z : ℂ) :
    costaTorusPeriodization f (costaTorusProjection z) = costaLatticePeriodization f z := rfl

lemma costaTorusPeriodization_continuous (f : ℂ → ℝ) (hf : HasCompactSupport f)
    (hfd : ContDiff ℝ ∞ f) : Continuous (costaTorusPeriodization f) := by
  apply (QuotientAddGroup.isQuotientMap_mk squareLattice.toAddSubgroup).continuous_iff.mpr
  exact (costaLatticePeriodization_contDiff f hf hfd).continuous

end SteklovLean.Costa
