module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.LinearAlgebra.CrossProduct
public import SteklovLean.Costa.SaddleDifferentialExtension

@[expose] public section

/-! # Exact analytic expansions used in the source saddle proof -/
noncomputable section
namespace SteklovLean.Costa
open Filter
open scoped Topology


lemma analytic_linear_taylor {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) :
    (fun w ↦ f (x + w) - (f x + deriv f x * w))
      =O[𝓝 0] (fun w : ℂ ↦ ‖w‖ ^ 2) := by
  have h := hf.hasFPowerSeriesAt.isBigO_sub_partialSum_pow 2
  have hsum (w : ℂ) :
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n ↦ iteratedDeriv n f x / n.factorial)).partialSum 2 w =
        f x + deriv f x * w := by
    simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
      iteratedDeriv_succ', iteratedDeriv_zero, smul_eq_mul, mul_comm]
  simpa only [hsum] using h

lemma saddleDifferential_linear_taylor (j : Fin 3) :
    (fun w : ℂ ↦ saddleDifferential (omega + w) j -
      (saddleDifferential omega j + ![0, 0, costaA / 2] j * w))
      =O[𝓝 0] (fun w : ℂ ↦ ‖w‖ ^ 2) := by
  have h := analytic_linear_taylor (analyticAt_saddleDifferential j)
  rw [(hasDerivAt_saddleDifferential j).deriv] at h
  exact h


end SteklovLean.Costa
