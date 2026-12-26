module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.ActualGTUniformProblemFamily
public import SteklovLean.Costa.UniformConormalScale

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold
open scoped NNReal Topology ContDiff Manifold
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- The normalized pullback of the physical conormal has a uniform nonzero
magnitude. This does not by itself bound its normal component. -/
theorem costaActualGTChart_normalizedConormal_norm_lower
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (K : CostaGTFlatObliqueControls) :
    ∃ e > 0, ∀ s (hs : 0 < s), s < e → ∀ hn : s < costaBoundaryNormalRadius H,
      let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
      letI := costaPhysicalBoundaryChartedSpace H s hs hat
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H s hs α u t₀ K)
        (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare) (q : CostaPhysicalHoleBoundary s),
      let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
        W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound a ha
      (1/24 : ℝ) ≤ ‖(s*W.rho) • E.symm (show ℂ from costaBoundaryMUnitConormal H s hat q)‖ := by
  obtain ⟨A,hA,d,hd,hscale⟩ := costaBoundaryConormalScale_quadratic H
  let e := min d (min 1 (1/(2*Real.pi*(A+1))))
  have he : 0 < e := by dsimp [e]; positivity
  refine ⟨e,he,?_⟩
  intro s hs hse hn hat
  letI := costaPhysicalBoundaryChartedSpace H s hs hat
  have hsall : s < d ∧ s < 1 ∧ s < 1/(2*Real.pi*(A+1)) := by
    simpa [e,lt_min_iff] using hse
  obtain ⟨Z,hZspec,hZmem,hZsize⟩ := hscale s hs hsall.1 hat 0 (by norm_num)
  have hZsup : ‖Z‖ ≤ A*s^2 := by
    unfold costaScaledHolderSize at hZsize
    have hh : 0 ≤ s ^ ((0 : ℝ≥0) : ℝ) * (nnHolderNorm 0 Z : ℝ) := by positivity
    linarith
  have hs2 : s^2 ≤ s := by nlinarith only [hs.le,hsall.2.1.le]
  have hsA : A*s^2 ≤ A*s := mul_le_mul_of_nonneg_left hs2 hA.le
  have hsprod : s * (2*Real.pi*(A+1)) < 1 :=
    (lt_div_iff₀ (by positivity : 0 < 2*Real.pi*(A+1))).mp hsall.2.2
  have hsmall : A*s^2 < 1/(2*Real.pi) := by
    apply (lt_div_iff₀ (by positivity : 0 < 2*Real.pi)).2
    have hh := mul_le_mul_of_nonneg_left hsA (show 0 ≤ 2*Real.pi by positivity)
    nlinarith only [hh,hsprod,hs.le,Real.pi_pos]
  intro u t₀ W a ha q E
  have hZq := (Z.norm_coe_le_norm q).trans hZsup
  rw [hZspec] at hZq
  have hscaleLower : 1/(2*Real.pi) ≤ costaBoundaryConormalScale H s hat q := by
    rw [Real.norm_eq_abs] at hZq
    have hh := (abs_le.mp hZq).1
    have heq : 1/Real.pi = 2*(1/(2*Real.pi)) := by field_simp [Real.pi_ne_zero]
    nlinarith only [hh,hsmall,heq]
  have hnflat := costaBoundaryFlatOutwardNormal_norm H s hs hn q
  have hscalePos := costaBoundaryConormalScale_pos H s hat q
  have hNnorm : ‖(show ℂ from costaBoundaryMUnitConormal H s hat q)‖ =
      costaBoundaryConormalScale H s hat q := by
    change ‖costaBoundaryConormalScale H s hat q • costaBoundaryFlatOutwardNormal s q‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hscalePos,hnflat,mul_one]
  let n : ℂ := costaBoundaryMUnitConormal H s hat q
  have hEbound : ‖(E : CostaGTPlane →L[ℝ] ℂ)‖ ≤ 12*s*W.rho/Real.pi :=
    costaGTPhysicalArticleMap_fderiv_norm_le s hs W.rho W.rho_pos W.rho_le W.gamma W.gamma_smooth
      t₀ W.chart W.speed_lower W.speed_upper W.acceleration_bound a ha
  have hval : ‖n‖ ≤ (12*s*W.rho/Real.pi) * ‖E.symm n‖ := by
    have hh := (E : CostaGTPlane →L[ℝ] ℂ).le_opNorm (E.symm n)
    change ‖E (E.symm n)‖ ≤ ‖(E : CostaGTPlane →L[ℝ] ℂ)‖ * ‖E.symm n‖ at hh
    rw [E.apply_symm_apply] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hEbound (norm_nonneg _))
  have hsnorm : ‖(s*W.rho) • E.symm n‖ = (s*W.rho)*‖E.symm n‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos hs W.rho_pos)]
  change (1/24 : ℝ) ≤ ‖(s*W.rho) • E.symm n‖
  rw [hsnorm]
  have hn : 1/(2*Real.pi) ≤ ‖n‖ := by simpa [n,hNnorm] using hscaleLower
  have hprod : 1/(2*Real.pi) ≤ (12*s*W.rho/Real.pi)*‖E.symm n‖ := hn.trans hval
  have heq1 : 1/(2*Real.pi) = (1/2)/Real.pi := by ring
  have heq2 : (12*s*W.rho/Real.pi)*‖E.symm n‖ =
      (12*s*W.rho*‖E.symm n‖)/Real.pi := by ring
  rw [heq1,heq2,div_le_div_iff_of_pos_right Real.pi_pos] at hprod
  nlinarith only [hprod]

end SteklovLean.Costa
