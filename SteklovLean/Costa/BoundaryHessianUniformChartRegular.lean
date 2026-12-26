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
public import SteklovLean.Costa.ActualGTBoundaryPullback
public import SteklovLean.Costa.SaddleArticleSquaredLevelHessian

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter Metric Complex CostaChallenge
open scoped NNReal Topology ContDiff
set_option maxHeartbeats 8000000

/-- Uniform chart bounds imply one regular-parameter threshold even when the
curve and flattening chart vary with the hole scale. -/
theorem costaGTPhysicalArticleMap_uniform_regular
    (B V Q : ℝ) (hB : 0 ≤ B) (hV : 0 ≤ V) (hQ : 0 ≤ Q) :
    ∃ e > 0, ∀ ε : ℝ, |ε| < e → ∀ (γ : ℝ → ℂ) (t₀ ρ : ℝ)
      (c : CostaBoundaryProjectionFlatteningChart γ t₀),
      ‖γ t₀‖ ≤ B → ‖deriv γ t₀‖ ≤ V →
      (∀ p ∈ costaGTOuterHalfSquare,
        ‖(ρ*p.1,ρ*p.2+c.graphFunction (ρ*p.1))‖ ≤ Q) →
      ∀ p ∈ costaGTOuterHalfSquare,
        costaGTPhysicalArticleMap γ t₀ ε ρ c p ∈ costaRegularParameters := by
  obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp isOpen_costaRegularParameters omega omega_mem_costaRegularParameters
  let L : ℝ := B+2*V*Q+1
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨R/L,div_pos hR hL,?_⟩
  intro ε hε γ t₀ ρ c hγ hv hcoord p hp
  let v := ‖deriv γ t₀‖
  let u : ℂ := v⁻¹ • deriv γ t₀
  let n : ℂ := Complex.I*u
  let F := costaArticleGraphFrameLinearMap v u n
  let x : CostaGTPlane := (ρ*p.1,ρ*p.2+c.graphFunction (ρ*p.1))
  have hu : ‖u‖ ≤ 1 := c.tangent_direction_unit.le
  have hn : ‖n‖ ≤ 1 := c.normal_direction_unit.le
  have hf : ‖F‖ ≤ 2*V := by
    calc
      ‖F‖ ≤ 2*|v| := costaArticleGraphFrameLinearMap_norm_le v u n hu hn
      _ ≤ 2*V := by dsimp [v]; rw [abs_of_nonneg (norm_nonneg _)]; linarith
  have hx : ‖x‖ ≤ Q := hcoord p hp
  have hFx : ‖F x‖ ≤ 2*V*Q := by
    calc
      ‖F x‖ ≤ ‖F‖*‖x‖ := F.le_opNorm x
      _ ≤ (2*V)*Q := mul_le_mul hf hx (norm_nonneg _) (by positivity)
  have heq : costaGTPhysicalArticleMap γ t₀ ε ρ c p = omega + (ε/Real.pi) • γ t₀ + (ε/Real.pi) • F x := by
    rfl
  have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hscale : |ε/Real.pi| ≤ |ε| := by
    rw [abs_div,abs_of_pos Real.pi_pos]
    exact (div_le_self (abs_nonneg ε) hπ)
  have hεL : |ε| *L < R := (lt_div_iff₀ hL).mp hε
  apply hball
  rw [mem_ball,dist_eq_norm,heq]
  have he : omega + (ε/Real.pi) • γ t₀ + (ε/Real.pi) • F x - omega =
      (ε/Real.pi) • γ t₀ + (ε/Real.pi) • F x := by abel
  rw [he]
  calc
    ‖(ε/Real.pi) • γ t₀ + (ε/Real.pi) • F x‖ ≤
        ‖(ε/Real.pi) • γ t₀‖ + ‖(ε/Real.pi) • F x‖ := norm_add_le _ _
    _ = |ε/Real.pi| *‖γ t₀‖ + |ε/Real.pi| *‖F x‖ := by simp only [norm_smul,Real.norm_eq_abs]
    _ ≤ |ε| *B + |ε| *(2*V*Q) := by
      exact add_le_add (mul_le_mul hscale hγ (norm_nonneg _) (abs_nonneg ε))
        (mul_le_mul hscale hFx (norm_nonneg _) (abs_nonneg ε))
    _ ≤ |ε| *L := by dsimp [L]; nlinarith [abs_nonneg ε]
    _ < R := hεL


end SteklovLean.Costa
