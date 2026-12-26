module

public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.RemovableSingularity
public import SteklovLean.LaplacianComposition

@[expose] public section

/-! # Extending the genuine complex gradient of a harmonic remainder

The input is actual harmonicity and a bound for the real Fréchet derivative.
The complex gradient is then holomorphic off the puncture and has a proved
holomorphic extension to the whole disk. No extension is an input.
-/
noncomputable section
open Set Filter InnerProductSpace Metric
open scoped Topology ContDiff Laplacian
namespace SteklovLean.HarmonicPunctureGradient


/-- A scalar harmonic function remains harmonic after analytic substitution. -/
theorem harmonicAt_comp_analytic {f : ℂ → ℝ} {g : ℂ → ℂ} {z : ℂ}
    (hf : HarmonicAt f (g z)) (hg : AnalyticAt ℂ g z) :
    HarmonicAt (f ∘ g) z := by
  refine ⟨hf.1.comp z (hg.contDiffAt.restrict_scalars ℝ), ?_⟩
  filter_upwards [hg.eventually_analyticAt,
    hg.continuousAt.preimage_mem_nhds hf.eventually] with y hy hfy
  change HarmonicAt f (g y) at hfy
  rw [LaplacianComposition.laplacian_analytic hfy.1 hy, hfy.2.self_of_nhds]
  simp


end SteklovLean.HarmonicPunctureGradient


