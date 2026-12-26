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
open CostaChallenge Metric Set
open scoped NNReal
set_option maxHeartbeats 4000000

/-- Every point of an assembled GT half-square lies in the article's
weight-scaled carrier ball centered at the physical chart center. -/
theorem costaActualGTChartAssembly_carrier_in_center_ball
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (K : CostaGTFlatObliqueControls)
    (s : ℝ) (hs : 0 < s) (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K)
    (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare) :
    let P := costaGTPhysicalArticleCarrierMap s W.rho W.delta W.rho_pos W.delta_pos
      W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed
    P a ∈ ball (P 0) (costaPhysicalHoleWeight H s (P 0) / (8 * Real.pi)) := by
  intro P
  have hcenter := costaGTPhysicalArticleCarrierMap_center_weight_eq H s W.rho W.delta
    hs W.scale_lt W.rho_pos W.delta_pos W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed
  change costaPhysicalHoleWeight H s (P 0) = s at hcenter
  have hzero : (0 : CostaGTPlane) ∈ costaGTOuterHalfSquare := by
    change (0:ℝ) ∈ Icc (-(1/32:ℝ)) (1/32) ∧ (0:ℝ) ∈ Icc (-(1/32:ℝ)) 0
    norm_num
  have hnorm : ‖a‖ ≤ 1/32 := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    apply max_le <;> apply abs_le.mpr <;> constructor <;> linarith [ha.1.1,ha.1.2,ha.2.1,ha.2.2]
  have hgraph := W.chart.graph_deriv_norm_le_one W.gamma W.gamma_smooth W.acceleration_bound t₀ W.speed_lower
  have hmap := (costaGTPhysicalArticleMap_lipschitzOn_scaled s W.rho hs W.rho_pos W.rho_le
    W.gamma t₀ W.chart W.speed_upper hgraph).dist_le_mul a ha 0 hzero
  have hρ := W.rho_pos
  have hcoeff : (Real.toNNReal (12 * s * W.rho / Real.pi) : ℝ) = 12*s*W.rho/Real.pi :=
    Real.coe_toNNReal _ (by positivity)
  have hraw : dist (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart a)
      (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart 0) < s / (8*Real.pi) := by
    have hd : dist a 0 ≤ 1/32 := by simpa [dist_zero_right] using hnorm
    rw [hcoeff] at hmap
    have hh := mul_le_mul_of_nonneg_left hd (show 0 ≤ 12*s*W.rho/Real.pi by positivity)
    have hprod : W.rho * dist a 0 ≤ (1/8:ℝ)*(1/32:ℝ) :=
      mul_le_mul W.rho_le hd dist_nonneg (by norm_num)
    apply hmap.trans_lt
    apply (lt_div_iff₀ (by positivity : 0 < 8*Real.pi)).2
    have hπ : 0 < Real.pi := Real.pi_pos
    have hπne : Real.pi ≠ 0 := ne_of_gt hπ
    field_simp at hh ⊢
    nlinarith only [hprod]
  have hP (x : CostaGTPlane) (hx : x ∈ costaGTOuterHalfSquare) :
      (P x).val = costaTorusProjection (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart x) := by
    simp [P,costaGTPhysicalArticleCarrierMap,hx]
  rw [mem_ball,hcenter,Subtype.dist_eq,hP a ha,hP 0 hzero]
  exact (costaTorusProjection_lipschitz.dist_le_mul _ _).trans_lt (by simpa using hraw)

end SteklovLean.Costa
