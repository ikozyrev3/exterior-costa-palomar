module

public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import SteklovLean.Costa.IndexArticleSmoothLimit

@[expose] public section

/-!
# Second variation of area under ambient fields

The second derivative of the area of a compact embedded patch under
`x ↦ x + t • V x` is the integral of a density depending only on the first
derivatives of the patch and of the field along it.  Hence it passes to limits
under convergence of first derivatives.
-/

noncomputable section
namespace SteklovLean.Costa
open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal ContDiff
local notation "E" => CostaChallenge.Space
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000


theorem costaIndexCross_contDiff :
    ContDiff ℝ ∞ (fun p : E × E => costaIndexCross p.1 p.2) := by
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i <;>
  · simp only [costaIndexCross, cross_apply, Fin.isValue]
    simp
    fun_prop


end SteklovLean.Costa
