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
open CostaChallenge Set Metric
open scoped NNReal ENNReal
set_option maxHeartbeats 4000000

/-- The inverse differential of every assembled chart, multiplied by its
physical scale, has uniform norm and Lipschitz bounds on the closed square. -/
theorem costaActualGTChart_normalizedInverse_lipschitz
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (K : CostaGTFlatObliqueControls)
    (s : ℝ) (hs : 0 < s) (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K) :
    ∃ R : CostaGTPlane → ℂ →L[ℝ] CostaGTPlane,
      (∀ p (hp : p ∈ costaGTOuterHalfSquare),
        R p = (s*W.rho) • (costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
          W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound p hp).symm.toContinuousLinearMap) ∧
      (∀ p ∈ costaGTOuterHalfSquare, ‖R p‖ ≤ 4*Real.pi) ∧
      LipschitzOnWith (Real.toNNReal (256*Real.pi)) R costaGTOuterHalfSquare := by
  obtain ⟨B,hBspec,hBlip⟩ := costaGTPhysicalArticleMap_fderivInverse_lipschitzOnWith
    s hs W.rho W.rho_pos W.rho_le W.gamma W.gamma_smooth t₀ W.chart
    W.speed_lower W.speed_upper W.acceleration_bound
  let R := fun p => (s*W.rho) • B p
  have hρ := W.rho_pos
  have hscale : 0 < s*W.rho := mul_pos hs hρ
  have hBbound (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare) :
      ‖B p‖ ≤ 4*Real.pi/(s*W.rho) := by
    rw [hBspec p hp]
    let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
      W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound p hp
    change ‖E.symm.toContinuousLinearMap‖ ≤ _
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    obtain ⟨v,hv,hvbound⟩ := costaGTPhysicalArticleMap_fderiv_preimage_bound
      s hs W.rho W.rho_pos W.rho_le W.gamma W.gamma_smooth t₀ W.chart
      W.speed_lower W.acceleration_bound p hp z
    have he : E.symm z = v := by
      apply E.injective
      rw [E.apply_symm_apply]
      exact hv.symm
    change ‖E.symm z‖ ≤ _
    rw [he]
    exact hvbound
  refine ⟨R,?_,?_,?_⟩
  · intro p hp
    change (s*W.rho) • B p = _
    rw [hBspec p hp]
  · intro p hp
    change ‖(s*W.rho) • B p‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hscale]
    calc
      _ ≤ (s*W.rho) * (4*Real.pi/(s*W.rho)) :=
        mul_le_mul_of_nonneg_left (hBbound p hp) hscale.le
      _ = _ := by field_simp [ne_of_gt hscale]
  · apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    have hh := hBlip.dist_le_mul p hp q hq
    rw [Real.coe_toNNReal _ (by positivity : 0 ≤ 2048*Real.pi/s)] at hh
    change dist ((s*W.rho) • B p) ((s*W.rho) • B q) ≤ _
    have hdist : dist ((s*W.rho) • B p) ((s*W.rho) • B q) = (s*W.rho) * dist (B p) (B q) :=
      (dist_smul₀ (s*W.rho) (B p) (B q)).trans (by rw [Real.norm_eq_abs,abs_of_pos hscale])
    rw [hdist,Real.coe_toNNReal _ (by positivity : 0 ≤ 256*Real.pi)]
    calc
      _ ≤ (s*W.rho) * ((2048*Real.pi/s) * dist p q) := mul_le_mul_of_nonneg_left hh hscale.le
      _ ≤ (256*Real.pi) * dist p q := by
        have hhρ := mul_le_mul_of_nonneg_right W.rho_le (dist_nonneg : 0 ≤ dist p q)
        field_simp [ne_of_gt hs]
        nlinarith only [hhρ]

end SteklovLean.Costa
