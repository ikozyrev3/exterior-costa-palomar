module

public import SteklovLean.Costa.ActualGTBoundaryScaleBound

@[expose] public section

/-! Convert the low-weight boundary Schauder estimate into the article's
weighted local-pair scale, with one bound in the actual X/Y/Z data. -/

noncomputable section
open Set Metric
open scoped NNReal
namespace SteklovLean.Costa

/-- The epsilon-independent constant for the normalized low-weight boundary
estimate. It depends on the shared boundary radius, curve bound, GT constant,
exponent, and collar ratio. -/
def costaActualGTBoundaryWeightedArticleDataConstant
    (C : ℝ≥0) (ρ₀ : ℝ) (α Ccurve : ℝ≥0) (η : ℝ) : ℝ :=
  (C : ℝ) *
    costaActualGTReconstructedPhysicalHessianScaleFactor ρ₀ α Ccurve *
    (1 + η) ^ (1 + (α : ℝ)) *
    (4 * Real.pi / ρ₀) ^ (α : ℝ)


end SteklovLean.Costa
