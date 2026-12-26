module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.Tactic
public import SteklovLean.Costa.LogarithmicCapacity

@[expose] public section

/-!
# Smooth logarithmic cutoff for the Costa saddle graph

The article's displayed logarithmic profile has corners at its two radii.
Composing the logarithmic coordinate with Mathlib's smooth transition gives a
smooth profile with the same plateaus. Its actual pullback energy on the Costa
graph is integrable and tends to zero with the hole radius.
-/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology ContDiff

namespace SteklovLean.Costa

/-- A smooth version of the article's radial logarithmic cutoff profile.
It is zero on nonpositive radii and uses a flat transition in logarithmic
radius on the positive half-line. -/
def costaIndexSmoothLogCutoffProfile (δ r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else
    Real.smoothTransition (Real.log (r / δ ^ 2) / Real.log (1 / δ))

lemma costaIndexSmoothLogCutoff_denominator_pos
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ < 1) :
    0 < Real.log (1 / δ) := by
  have hrecip : 1 < δ⁻¹ := (one_lt_inv₀ hδ).2 hδone
  simpa only [one_div] using Real.log_pos hrecip

/-- The smooth profile has the exact inner zero plateau from the article. -/
theorem costaIndexSmoothLogCutoffProfile_zero_of_le_inner
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ < 1) {r : ℝ}
    (hr : r ≤ δ ^ 2) : costaIndexSmoothLogCutoffProfile δ r = 0 := by
  by_cases hr0 : r ≤ 0
  · simp [costaIndexSmoothLogCutoffProfile, hr0]
  · have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
    have hratio : r / δ ^ 2 ≤ 1 := (div_le_iff₀ hδ2).2 (by simpa using hr)
    have hrpos : 0 < r := lt_of_not_ge hr0
    have hlog : Real.log (r / δ ^ 2) ≤ 0 := by
      calc
        Real.log (r / δ ^ 2) ≤ Real.log 1 :=
          Real.log_le_log (div_pos hrpos hδ2) hratio
        _ = 0 := by simp
    have harg : Real.log (r / δ ^ 2) / Real.log (1 / δ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hlog (le_of_lt
        (costaIndexSmoothLogCutoff_denominator_pos δ hδ hδone))
    rw [costaIndexSmoothLogCutoffProfile, ite_eq_right hr0]
    exact Real.smoothTransition.zero_of_nonpos harg

/-- The smooth profile has the exact outer unit plateau from the article. -/
theorem costaIndexSmoothLogCutoffProfile_one_of_outer_le
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ < 1) {r : ℝ}
    (hr : δ ≤ r) : costaIndexSmoothLogCutoffProfile δ r = 1 := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hratio : 1 / δ ≤ r / δ ^ 2 := by
    calc
      1 / δ = δ / δ ^ 2 := by field_simp [ne_of_gt hδ]
      _ ≤ r / δ ^ 2 := (div_le_div_iff_of_pos_right hδ2).2 hr
  have hlog : Real.log (1 / δ) ≤ Real.log (r / δ ^ 2) :=
    Real.log_le_log (by positivity) hratio
  have hL : 0 < Real.log (1 / δ) :=
    costaIndexSmoothLogCutoff_denominator_pos δ hδ hδone
  have harg : 1 ≤ Real.log (r / δ ^ 2) / Real.log (1 / δ) :=
    (le_div_iff₀ hL).2 (by simpa using hlog)
  have hrpos : 0 < r := lt_of_lt_of_le hδ hr
  rw [costaIndexSmoothLogCutoffProfile, ite_eq_right (not_le.mpr hrpos)]
  exact Real.smoothTransition.one_of_one_le harg

/-- The cutoff profile is infinitely differentiable, including at radius zero:
it is locally constant there because of its exact inner plateau. -/
theorem costaIndexSmoothLogCutoffProfile_contDiff
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ < 1) :
    ContDiff ℝ ∞ (costaIndexSmoothLogCutoffProfile δ) := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hL : Real.log (1 / δ) ≠ 0 :=
    ne_of_gt (costaIndexSmoothLogCutoff_denominator_pos δ hδ hδone)
  let radialScale : ℝ → ℝ := fun r ↦ r / δ ^ 2
  have hscale : ContDiffOn ℝ ∞ radialScale (Ioi 0) := by
    fun_prop
  have hscaleMem : ∀ r ∈ Ioi (0 : ℝ), radialScale r ∈ ({0} : Set ℝ)ᶜ := by
    intro r hr
    change 0 < r at hr
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact div_ne_zero (ne_of_gt hr) (ne_of_gt hδ2)
  have hlog : ContDiffOn ℝ ∞ (fun r : ℝ ↦ Real.log (radialScale r)) (Ioi 0) :=
    Real.contDiffOn_log.comp hscale hscaleMem
  have hdivide : ContDiff ℝ ∞ (fun x : ℝ ↦ x / Real.log (1 / δ)) := by
    fun_prop (disch := assumption)
  have hargument : ContDiffOn ℝ ∞
      (fun r : ℝ ↦ Real.log (radialScale r) / Real.log (1 / δ)) (Ioi 0) :=
    hdivide.comp_contDiffOn hlog
  have hpos : ContDiffOn ℝ ∞
      (fun r : ℝ ↦ Real.smoothTransition
        (Real.log (r / δ ^ 2) / Real.log (1 / δ))) (Ioi 0) := by
    have hcomp := Real.smoothTransition.contDiff.comp_contDiffOn hargument
    exact hcomp.congr fun r hr ↦ by rfl
  have hpos' : ContDiffOn ℝ ∞ (costaIndexSmoothLogCutoffProfile δ) (Ioi 0) :=
    hpos.congr fun r hr ↦ by
      change 0 < r at hr
      simp [costaIndexSmoothLogCutoffProfile, not_le.mpr hr]
  have hlow : ContDiffOn ℝ ∞ (costaIndexSmoothLogCutoffProfile δ)
      (Iio (δ ^ 2)) := by
    have hconst : ContDiffOn ℝ ∞ (fun _ : ℝ ↦ (0 : ℝ)) (Iio (δ ^ 2)) :=
      contDiff_const.contDiffOn
    exact hconst.congr fun r hr ↦
      costaIndexSmoothLogCutoffProfile_zero_of_le_inner δ hδ hδone hr.le
  have hcover : Iio (δ ^ 2) ∪ Ioi (0 : ℝ) = Set.univ := by
    ext r
    simp only [mem_union, mem_Iio, mem_Ioi, mem_univ, iff_true]
    by_cases hr : r < δ ^ 2
    · exact Or.inl hr
    · exact Or.inr (lt_of_lt_of_le hδ2 (le_of_not_gt hr))
  exact contDiff_of_contDiffOn_union_of_isOpen hlow hpos' hcover isOpen_Iio isOpen_Ioi

/-- The derivative of Mathlib's transition profile is uniformly bounded on
the interval containing its transition. This compactness bound is the scalar
constant needed to control the smoothed cutoff's geometric energy. -/
theorem exists_smoothTransition_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc (0 : ℝ) 1,
      ‖deriv Real.smoothTransition x‖ ≤ C := by
  let f : ℝ → ℝ := fun x ↦ ‖deriv Real.smoothTransition x‖
  have hf : Continuous f := by
    exact (Real.smoothTransition.contDiff.continuous_deriv (n := ∞) (by simp)).norm
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx
  have hmem : f x ∈ f '' Icc (0 : ℝ) 1 := ⟨x, hx, rfl⟩
  exact (hC hmem).trans (le_max_left _ _)

/-- On the genuine transition annulus, the smooth radial profile's derivative
is the transition derivative times the article's logarithmic radial
derivative. -/
theorem costaIndexSmoothLogCutoffProfile_hasDerivAt_on_transition
    (δ r : ℝ) (hδ : 0 < δ) (hδone : δ < 1)
    (hinner : δ ^ 2 < r) (houter : r < δ) :
    HasDerivAt (costaIndexSmoothLogCutoffProfile δ)
      (deriv Real.smoothTransition
          (Real.log (r / δ ^ 2) / Real.log (1 / δ)) *
        (1 / (r * Real.log (1 / δ)))) r := by
  have hcut := costaIndexLogCutoff_hasDerivAt δ r hδ hδone hinner houter
  have hcutval : costaIndexLogCutoff δ r =
      Real.log (r / δ ^ 2) / Real.log (1 / δ) := by
    simp [costaIndexLogCutoff, not_le.mpr hinner, houter.le]
  have htransition : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (costaIndexLogCutoff δ r))
      (costaIndexLogCutoff δ r) := by
    have hdiff : Differentiable ℝ Real.smoothTransition :=
      (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by norm_num)
    exact hdiff.differentiableAt.hasDerivAt
  have hcomp := htransition.comp r hcut
  have hlocal : (fun x : ℝ ↦ costaIndexSmoothLogCutoffProfile δ x) =ᶠ[𝓝 r]
      (fun x ↦ Real.smoothTransition (costaIndexLogCutoff δ x)) := by
    filter_upwards [Ioo_mem_nhds hinner houter] with x hx
    have hxpos : 0 < x := lt_trans (sq_pos_of_pos hδ) hx.1
    simp [costaIndexSmoothLogCutoffProfile, costaIndexLogCutoff,
      not_le.mpr hxpos, not_le.mpr hx.1, hx.2.le]
  rw [hcutval] at hcomp
  exact hcomp.congr_of_eventuallyEq hlocal

/-- A uniform scalar bound for the derivative of the smoothed radial profile
on its actual transition annulus. -/
theorem costaIndexSmoothLogCutoffProfile_deriv_norm_bound
    (δ r C : ℝ) (hδ : 0 < δ) (hδone : δ < 1)
    (_hC_nonneg : 0 ≤ C)
    (hC : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖deriv Real.smoothTransition x‖ ≤ C)
    (hinner : δ ^ 2 < r) (houter : r < δ) :
    ‖deriv (costaIndexSmoothLogCutoffProfile δ) r‖ ≤
      C * (1 / (r * Real.log (1 / δ))) := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hL : 0 < Real.log (1 / δ) :=
    costaIndexSmoothLogCutoff_denominator_pos δ hδ hδone
  have hr : 0 < r := lt_trans hδ2 hinner
  have hcoeff : 0 < 1 / (r * Real.log (1 / δ)) :=
    one_div_pos.mpr (mul_pos hr hL)
  have hratioLower : 1 < r / δ ^ 2 := (lt_div_iff₀ hδ2).2 (by simpa using hinner)
  have hratioUpper : r / δ ^ 2 < 1 / δ := by
    calc
      r / δ ^ 2 < δ / δ ^ 2 := (div_lt_div_iff_of_pos_right hδ2).2 houter
      _ = 1 / δ := by field_simp [ne_of_gt hδ]
  have hargLower : 0 < Real.log (r / δ ^ 2) := by
    calc
      0 = Real.log 1 := by simp
      _ < Real.log (r / δ ^ 2) := Real.log_lt_log (by norm_num) hratioLower
  have hargUpper : Real.log (r / δ ^ 2) < Real.log (1 / δ) :=
    Real.log_lt_log (div_pos hr hδ2) hratioUpper
  have harg : Real.log (r / δ ^ 2) / Real.log (1 / δ) ∈ Icc 0 1 := by
    constructor
    · exact le_of_lt (div_pos hargLower hL)
    · exact (div_lt_one hL).2 hargUpper |>.le
  have hderiv := costaIndexSmoothLogCutoffProfile_hasDerivAt_on_transition
    δ r hδ hδone hinner houter
  rw [hderiv.deriv]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hcoeff]
  have hT := hC _ harg
  have hT' : |deriv Real.smoothTransition
      (Real.log (r / δ ^ 2) / Real.log (1 / δ))| ≤ C := by
    simpa only [Real.norm_eq_abs] using hT
  exact mul_le_mul_of_nonneg_right hT' hcoeff.le


end SteklovLean.Costa
