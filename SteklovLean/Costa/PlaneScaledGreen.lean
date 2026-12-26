module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.PlaneLogResidual
public import SteklovLean.Costa.RescaledMovingHoleJacobi

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory InnerProductSpace Laplacian Filter Set Metric
open scoped Topology ContDiff
set_option maxHeartbeats 1200000

local notation "G" => costaPlaneLocalizedLogPotential
local notation "R" => costaPlaneLogResidual
local notation "M" => ContinuousLinearMap.mul ℝ ℝ

lemma conv_deriv {k ψ : ℂ → ℝ} (hk : Integrable k) (hc : HasCompactSupport ψ)
    (hf : ContDiff ℝ 1 ψ) (v : ℂ) :
    (fun x => fderiv ℝ (convolution k ψ M volume) x v) =
      convolution k (fun x => fderiv ℝ ψ x v) M volume := by
  funext x
  rw [(hc.hasFDerivAt_convolution_right M hk.locallyIntegrable hf x).fderiv]
  exact convolution_precompR_apply M hk.locallyIntegrable (hc.fderiv ℝ)
    (hf.continuous_fderiv one_ne_zero) x v

lemma conv_trace {k ψ : ℂ → ℝ} (hk : Integrable k) (hc : HasCompactSupport ψ)
    (hf : ContDiff ℝ ∞ ψ) (x : ℂ) :
    Δ (convolution k ψ M volume) x = ∫ y : ℂ, k y * Δ ψ (x-y) := by
  have h2 : ContDiff ℝ 2 ψ := hf.of_le (by simp)
  have h1 : ContDiff ℝ 1 ψ := hf.of_le (by simp)
  have hd (v : ℂ) : ContDiff ℝ 1 (fun x => fderiv ℝ ψ x v) :=
    (h2.fderiv_right (by norm_num)).clm_apply contDiff_const
  let B := fun v : ℂ => fun x => fderiv ℝ (fun y => fderiv ℝ ψ y v) x v
  have hi (v : ℂ) : Integrable (fun y => k y * B v (x-y)) := by
    have hb : Continuous (B v) := ((hd v).continuous_fderiv one_ne_zero).clm_apply continuous_const
    obtain ⟨C,hC⟩ := ((hc.fderiv_apply ℝ v).fderiv_apply ℝ v).exists_bound_of_continuous hb
    exact hk.mul_bdd (hb.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun y => hC (x-y))
  rw [costaPlane_C2_laplacian_direction_trace _ ((hc.contDiff_convolution_right M
    hk.locallyIntegrable hf).of_le (by simp)),costaPlane_C2_laplacian_direction_trace ψ h2]
  dsimp only
  simp_rw [conv_deriv hk hc h1,mul_add]
  have hdir (v : ℂ) : fderiv ℝ (convolution k (fun y => fderiv ℝ ψ y v) M volume) x v =
      ∫ y : ℂ, k y * B v (x-y) := congrFun (conv_deriv hk (hc.fderiv_apply ℝ v) (hd v) v) x
  rw [hdir,hdir]
  exact (integral_add (hi 1) (hi Complex.I)).symm

theorem costaPlane_scaled_green {ψ : ℂ → ℝ} (hc : HasCompactSupport ψ)
    (hf : ContDiff ℝ ∞ ψ) (b : ℝ) (hb : 0 < b) (x : ℂ) :
    Δ (convolution (fun y => G (b⁻¹ • y)) ψ M volume) x =
      ψ x + ∫ y : ℂ, R y * ψ (x - b • y) := by
  rw [conv_trace (costaPlaneLocalizedLogPotential_integrable.comp_smul (inv_ne_zero hb.ne')) hc hf]
  let f := fun y : ℂ => ψ (x - b • y)
  have hfc : HasCompactSupport f := by
    let e := (Homeomorph.smulOfNeZero b hb.ne' : ℂ ≃ₜ ℂ).trans (Homeomorph.subLeft x)
    exact hc.comp_homeomorph e
  have h2 : ContDiff ℝ 2 ψ := hf.of_le (by simp)
  have h := costaPlaneLocalizedLogPotential_distributional_laplacian f
    (h2.comp (by fun_prop : ContDiff ℝ 2 (fun y : ℂ => x - b • y))) hfc
  have hd (y : ℂ) : Δ f y = b^2 * Δ ψ (x - b • y) := by
    simpa [f,neg_smul,sub_eq_add_neg] using costaLaplacian_comp_affine_real_smul_on ψ
      isOpen_univ h2.contDiffOn x (-b) y (mem_univ _)
  have hs := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ)
    (fun y => G (b⁻¹ • y) * Δ ψ (x-y)) b (hR := hb.le)
  simp only [Complex.finrank_real_complex,smul_eq_mul,inv_smul_smul₀ hb.ne'] at hs
  simp only [hd,mul_left_comm (G _) (b^2),integral_const_mul,f,smul_zero,sub_zero] at h
  rw [hs,mul_inv_cancel_left₀ (pow_ne_zero 2 hb.ne')] at h
  exact h

end SteklovLean.Costa
