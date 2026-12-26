module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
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
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.ActualGTUniformProblemFamily

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set
open scoped NNReal ContDiff
set_option maxHeartbeats 4000000

/-- The genuine boundary curve of every sufficiently small assembled chart
has one uniform third-derivative bound, independent of its stored witness. -/
theorem costaActualGTChartAssembly_gamma_third_uniform_bound
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (K : CostaGTFlatObliqueControls) :
    ∃ C > 0, ∃ e > 0, ∀ s (hs : 0 < s), s < e →
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H s hs α u t₀ K),
      ∀ t : ℝ, ‖iteratedDeriv 3 W.gamma t‖ ≤ C := by
  obtain ⟨C,hC,_,_,e₁,he₁,hthird⟩ := saddleRescaledSphereLevel_global_article_boundary_third_derivative_estimate
  obtain ⟨e₂,he₂,hroot⟩ := saddleRescaledSphereLevel_existsUnique_radial_root
  refine ⟨C+1,by positivity,min e₁ (min e₂ 1),by positivity,?_⟩
  intro s hs hsmall u t₀ W t
  have hs₁ : s < e₁ := hsmall.trans_le (min_le_left _ _)
  have hs₂ : s < e₂ := hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsone : s < 1 := hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨R,_,_,_,_,hR⟩ := hthird s hs hs₁ W.direction W.direction_norm
  have hReq : W.boundaryRadius = R := by
    funext v
    obtain ⟨r,hr,hunique⟩ := hroot s hs hs₂ (saddleUnitCircleDirection W.direction v)
      (saddleUnitCircleDirection_norm W.direction_norm v)
    exact (hunique _ (W.boundaryRadius_spec v)).trans
      (hunique _ ⟨(hR v).1,(hR v).2.1,(hR v).2.2.1⟩).symm
  have hγ : W.gamma = saddleRescaledBoundaryArticleCoordinate s R W.direction := by
    rw [W.gamma_eq,hReq]
  let circle := saddleUnitCircleDirection W.direction
  have hsecond : deriv (deriv circle) = -circle := by
    funext v
    simpa [circle] using saddleUnitCircleDirection_second_derivative W.direction v
  have hthirdcircle : iteratedDeriv 3 circle t = -deriv circle t := by
    rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_one]
    change deriv (deriv (deriv circle)) t = -deriv circle t
    rw [hsecond]
    simp
  have hcircle : ‖iteratedDeriv 3 circle t‖ = 1 := by
    rw [hthirdcircle,norm_neg]
    simpa [circle] using saddleUnitCircleDirection_fderiv_one_norm W.direction_norm t
  have herror := (hR t).2.2.2.1
  rw [← hγ] at herror
  change ‖iteratedDeriv 3 W.gamma t - iteratedDeriv 3 circle t‖ ≤ C*s^2 at herror
  have hnorm := norm_sub_norm_le (iteratedDeriv 3 (saddleRescaledBoundaryArticleCoordinate s R W.direction) t)
    (iteratedDeriv 3 circle t)
  rw [← hγ,hcircle] at hnorm
  have hs2 : s^2 ≤ 1 := by nlinarith
  nlinarith only [hnorm,herror,mul_nonneg hC.le (sub_nonneg.mpr hs2)]

/-- One Hölder constant, linear in the hole scale, controls the full
second derivative of every genuine assembled physical GT chart. -/
theorem costaActualGTChartAssembly_acceleration_uniform_holder
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : α ≤ 1)
    (K : CostaGTFlatObliqueControls) :
    ∃ C : ℝ≥0, ∃ e > 0, ∀ s (hs : 0 < s), s < e →
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H s hs α u t₀ K),
      HolderOnWith (C * Real.toNNReal s * (Real.toNNReal W.rho)^2) α
        (fun a => iteratedFDeriv ℝ 2 (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart) a)
        costaGTOuterHalfSquare := by
  obtain ⟨M,hM,e,he,hthird⟩ := costaActualGTChartAssembly_gamma_third_uniform_bound H α K
  let MN : ℝ≥0 := Real.toNNReal M
  let C : ℝ≥0 := Real.toNNReal ((4/Real.pi)*(32*M+4608))
  have hMN : (MN : ℝ) = M := Real.coe_toNNReal _ hM.le
  have hC : (C : ℝ) = (4/Real.pi)*(32*M+4608) := Real.coe_toNNReal _ (by positivity)
  refine ⟨C,e,he,?_⟩
  intro s hs hse u t₀ W
  have hρ := W.rho_pos
  have hρone : W.rho ≤ 1 := W.rho_le.trans (by norm_num)
  have hbound : ∀ t, ‖iteratedDeriv 3 W.gamma t‖ ≤ (MN : ℝ) := by
    intro t
    rw [hMN]
    exact hthird s hs hse u t₀ W t
  have hh := costaGTPhysicalArticleMap_iteratedFDeriv_two_holderOnWith
    s hs W.rho hρ W.rho_le W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.speed_upper
    W.acceleration_bound MN hbound α hα
  apply hh.mono_const
  apply NNReal.coe_le_coe.mp
  have hpow : W.rho ^ (α : ℝ) ≤ 1 := Real.rpow_le_one hρ.le hρone (NNReal.coe_nonneg α)
  simp only [NNReal.coe_mul,NNReal.coe_add,NNReal.coe_ofNat,NNReal.coe_pow,NNReal.coe_rpow,
    Real.coe_toNNReal _ hs.le,Real.coe_toNNReal _ hρ.le,hMN,hC]
  rw [Real.coe_toNNReal _ (show 0 ≤ (4/Real.pi)*s by positivity)]
  have hnonneg : 0 ≤ (4/Real.pi)*s*(32*M+4608)*W.rho^2 := by positivity
  have hh' := mul_le_mul_of_nonneg_left hpow hnonneg
  nlinarith only [hh']

end SteklovLean.Costa
