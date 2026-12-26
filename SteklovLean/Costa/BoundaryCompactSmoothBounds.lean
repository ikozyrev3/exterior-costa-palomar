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
open Set Metric Filter
open scoped NNReal Topology ContDiff
set_option maxHeartbeats 8000000

/-- A C¹ function near the closed GT interval has a finite supremum and
is α-Hölder there, for every exponent at most one. -/
theorem costaGTBoundary_compact_C1_bounds (α : ℝ≥0) (hα : α ≤ 1)
    (f : ℝ → ℝ) (hf : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ 1 f x) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      (∀ x ∈ costaGTBoundaryInterval, ‖f x‖ ≤ M) ∧
      ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
        dist (f x) (f y) ≤ L * dist x y ^ (α:ℝ) := by
  have hcompact : IsCompact costaGTBoundaryInterval := isCompact_Icc
  have hconvex : Convex ℝ costaGTBoundaryInterval := convex_Icc _ _
  have hc : ContDiffOn ℝ 1 f costaGTBoundaryInterval := fun x hx => (hf x hx).contDiffWithinAt
  obtain ⟨M,hM⟩ := hcompact.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨L,hL⟩ := hc.exists_lipschitzOnWith one_ne_zero hconvex hcompact
  refine ⟨max M 0,L,le_max_right _ _,L.coe_nonneg,?_,?_⟩
  · intro x hx
    exact (hM x hx).trans (le_max_left _ _)
  · intro x hx y hy
    have hd : dist x y ≤ 1 := by
      rcases hx with ⟨hx1,hx2⟩
      rcases hy with ⟨hy1,hy2⟩
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith
    by_cases hxy : x = y
    · subst y
      simp only [dist_self]
      positivity
    have hpos : 0 < dist x y := dist_pos.mpr hxy
    have hp : dist x y ≤ dist x y ^ (α:ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hd
        (show (α:ℝ) ≤ 1 by exact_mod_cast hα)
    exact (hL.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_left hp L.coe_nonneg)

/-- Smooth vector and boundary-derivative germs on the closed interval imply
all fixed-chart high-order bounds used by the tangential Schauder step. -/
theorem costaGTBoundary_smooth_germs_high_order_bounds
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (hβ : ∀ b ∈ [P.beta1,P.beta2], ∀ x ∈ costaGTBoundaryInterval,
      ContDiffAt ℝ 3 b x)
    (hg : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ 2 P.boundaryDerivative x) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      (∀ b ∈ [P.beta1,P.beta2],
        (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ b z) ∧
        (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ (deriv b) z) ∧
        (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv b z‖ ≤ M) ∧
        (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv (deriv b) z‖ ≤ M) ∧
        (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
          dist (deriv b x) (deriv b y) ≤ L * dist x y ^ (K.alpha : ℝ)) ∧
        (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
          dist (deriv (deriv b) x) (deriv (deriv b) y) ≤ L * dist x y ^ (K.alpha : ℝ))) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ P.boundaryDerivative z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv P.boundaryDerivative z‖ ≤ M) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv P.boundaryDerivative x) (deriv P.boundaryDerivative y) ≤ L * dist x y ^ (K.alpha : ℝ)) := by
  have hα : K.alpha ≤ 1 := le_of_lt K.alpha_lt_one
  have hderiv {f : ℝ → ℝ} {n : ℕ} {x : ℝ} (hf : ContDiffAt ℝ (n+1) f x) :
      ContDiffAt ℝ n (deriv f) x := by
    have h := hf.fderiv_right (m := n) (by simp)
    simpa only [fderiv_apply_one_eq_deriv] using h.clm_apply (contDiffAt_const (c := (1:ℝ)))
  have hβ1 := hβ P.beta1 (by simp)
  have hβ2 := hβ P.beta2 (by simp)
  have hd1 (x) (hx : x ∈ costaGTBoundaryInterval) : ContDiffAt ℝ 2 (deriv P.beta1) x := by
    exact hderiv (n := 2) ((hβ1 x hx).of_le (by exact_mod_cast (show 2+1 ≤ 3 by omega)))
  have hd2 (x) (hx : x ∈ costaGTBoundaryInterval) : ContDiffAt ℝ 2 (deriv P.beta2) x := by
    exact hderiv (n := 2) ((hβ2 x hx).of_le (by exact_mod_cast (show 2+1 ≤ 3 by omega)))
  have hdd1 (x) (hx : x ∈ costaGTBoundaryInterval) : ContDiffAt ℝ 1 (deriv (deriv P.beta1)) x :=
    hderiv (n := 1) ((hd1 x hx).of_le (by exact_mod_cast (show 1+1 ≤ 2 by omega)))
  have hdd2 (x) (hx : x ∈ costaGTBoundaryInterval) : ContDiffAt ℝ 1 (deriv (deriv P.beta2)) x :=
    hderiv (n := 1) ((hd2 x hx).of_le (by exact_mod_cast (show 1+1 ≤ 2 by omega)))
  have hdg (x) (hx : x ∈ costaGTBoundaryInterval) : ContDiffAt ℝ 1 (deriv P.boundaryDerivative) x :=
    hderiv (n := 1) ((hg x hx).of_le (by exact_mod_cast (show 1+1 ≤ 2 by omega)))
  obtain ⟨M1,L1,hM1,hL1,hb1,hh1⟩ := costaGTBoundary_compact_C1_bounds K.alpha hα _
    (fun x hx => (hd1 x hx).of_le (by norm_num))
  obtain ⟨M2,L2,hM2,hL2,hb2,hh2⟩ := costaGTBoundary_compact_C1_bounds K.alpha hα _ hdd1
  obtain ⟨M3,L3,hM3,hL3,hb3,hh3⟩ := costaGTBoundary_compact_C1_bounds K.alpha hα _
    (fun x hx => (hd2 x hx).of_le (by norm_num))
  obtain ⟨M4,L4,hM4,hL4,hb4,hh4⟩ := costaGTBoundary_compact_C1_bounds K.alpha hα _ hdd2
  obtain ⟨M5,L5,hM5,hL5,hb5,hh5⟩ := costaGTBoundary_compact_C1_bounds K.alpha hα _ hdg
  let M := M1+M2+M3+M4+M5
  let L := L1+L2+L3+L4+L5
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hsub : Ioo (-(1/32:ℝ)) (1/32) ⊆ costaGTBoundaryInterval := Ioo_subset_Icc_self
  refine ⟨M,L,hM,hL,?_,?_,?_,?_⟩
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · refine ⟨fun x hx => (hβ1 x (hsub hx)).differentiableAt (by norm_num),
        fun x hx => (hd1 x (hsub hx)).differentiableAt (by norm_num),?_,?_,?_,?_⟩
      · intro x hx; exact (hb1 x (hsub hx)).trans (by dsimp [M]; linarith)
      · intro x hx; exact (hb2 x (hsub hx)).trans (by dsimp [M]; linarith)
      · intro x hx y hy; exact (hh1 x (hsub hx) y (hsub hy)).trans
          (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (Real.rpow_nonneg dist_nonneg _))
      · intro x hx y hy; exact (hh2 x (hsub hx) y (hsub hy)).trans
          (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (Real.rpow_nonneg dist_nonneg _))
    · refine ⟨fun x hx => (hβ2 x (hsub hx)).differentiableAt (by norm_num),
        fun x hx => (hd2 x (hsub hx)).differentiableAt (by norm_num),?_,?_,?_,?_⟩
      · intro x hx; exact (hb3 x (hsub hx)).trans (by dsimp [M]; linarith)
      · intro x hx; exact (hb4 x (hsub hx)).trans (by dsimp [M]; linarith)
      · intro x hx y hy; exact (hh3 x (hsub hx) y (hsub hy)).trans
          (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (Real.rpow_nonneg dist_nonneg _))
      · intro x hx y hy; exact (hh4 x (hsub hx) y (hsub hy)).trans
          (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (Real.rpow_nonneg dist_nonneg _))
  · intro z hz
    exact (hg z (hsub hz)).differentiableAt (by norm_num)
  · intro z hz
    exact (hb5 z (hsub hz)).trans (by dsimp [M]; linarith)
  · intro x hx y hy
    exact (hh5 x (hsub hx) y (hsub hy)).trans
      (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (Real.rpow_nonneg dist_nonneg _))

end SteklovLean.Costa
