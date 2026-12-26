module

public import SteklovLean.Costa.MeridianCorrectedInteriorSmooth

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter Metric Complex CostaChallenge
open scoped NNReal Topology ContDiff
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 500000

theorem costaMeridian_height_pullback_C3_corrected
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D) (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) (α : ℝ≥0) (hα : 0 < α) (hα1 : (α:ℝ) < 1) :
    ∃ s > 0, ∀ ε (hε : 0 < ε) (u : CostaPhysicalHoleWeightedSource H ε hε α),
      ‖u‖ < s →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      ∀ (g : CostaGTPlane → ℂ) (v : CostaGTPlane → ℝ) (y : CostaGTPlane),
        ContDiffAt ℝ ∞ g y → g y ∈ costaPhysicalHoleInteriorLift ε → g y ∈ costaRegularParameters →
        v =ᶠ[𝓝 y] (costaTimeReading H ε hε α u ∘ g) → ContDiffAt ℝ 3 v y := by
  obtain ⟨s,hs,hsmooth⟩ := costaMeridian_height_smooth_interior_corrected D ha H O α hα hα1
  refine ⟨s,hs,?_⟩
  intro ε hε u hu he g v y hg hp hr hv
  have htime := hsmooth ε hε u hu he ⟨g y,hp⟩ hr
  have hcomp : ContDiffAt ℝ ∞ (costaTimeReading H ε hε α u ∘ g) y := htime.comp y hg
  exact (hcomp.congr_of_eventuallyEq hv).of_le (by simp)


end SteklovLean.Costa
