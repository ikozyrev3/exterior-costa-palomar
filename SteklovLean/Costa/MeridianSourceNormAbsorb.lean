module

public import SteklovLean.Costa.MeridianFullSourceNormQuadratic

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false

/-- Absorb the quadratic term in the complete weighted source norm for
sufficiently small actual solutions, under the boundary and interior Schauder propositions. -/
theorem costaMeridian_source_norm_absorb_quadratic
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (I : GilbargTrudinger1983InteriorSchauder) :
    ∃ η > 0, ∃ δ > 0, ∃ B > 0,
    ∀ ε (hε : 0 < ε), ε < δ → ∀ hr : ε < costaExteriorAtlasRadius H,
      ∀ hcut : ε < costaUniformSequenceCutoff H,
      ∀ hnormal : ε < costaBoundaryNormalRadius H,
      ∀ hscale : ε < costaArticleScaleRadius H,
      ∀ htarget : ε < costaWeightedSourceValueHolderRadius H,
      letI := costaExteriorChartedSpace H ε hε hr
      letI := costaExteriorChartedSpace_isManifold H ε hε hr
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε α), ‖u‖ < η →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      (∀ p : costaRegularExteriorSet ε, SurfaceModel.IsBoundaryPoint p →
        costaChallengeTransportedEquation D
          (fun q : costaRegularExteriorSet ε => D.position q.val)
          (fun q : costaRegularExteriorSet ε => D.normal q.val)
          (fun q : costaRegularExteriorSet ε => costaChallengeWeightedValue H ε hε α u q.val)
          (fun q : costaRegularExteriorSet ε => D.theta q.val) p) →
      ‖u‖ ≤ B*(‖u.val.1‖+ε) := by
  obtain ⟨η,hη,δ,hδ,M,hM,B,hB,hestimate⟩ :=
    costaMeridian_source_norm_quadratic_data H D ha α hα hα1 O I
  let η' : ℝ := min η (1/(2*(B*M+1)))
  have hdenom : 0 < 2*(B*M+1) := by positivity
  have hη' : 0 < η' := by dsimp [η']; exact lt_min hη (one_div_pos.mpr hdenom)
  refine ⟨η',hη',δ,hδ,2*B,by positivity,?_⟩
  intro ε hε heps hatlas hcut hnormal hscale htarget
  letI := costaExteriorChartedSpace H ε hε hatlas
  letI := costaExteriorChartedSpace_isManifold H ε hε hatlas
  intro u hu hres hbc
  have huη : ‖u‖ < η := lt_of_lt_of_le hu (min_le_left _ _)
  have husmall : ‖u‖ ≤ 1/(2*(B*M+1)) :=
    (lt_of_lt_of_le hu (min_le_right _ _)).le
  have hbound := hestimate ε hε heps hatlas hcut hnormal hscale htarget u huη hres hbc
  have hsmall' : ‖u‖*(2*(B*M+1)) ≤ 1 := (le_div_iff₀ hdenom).mp husmall
  have hBM : 0 ≤ B*M := mul_nonneg hB.le hM
  have hx : 0 ≤ ‖u‖ := norm_nonneg u
  have hcoef : B*M*‖u‖ ≤ 1/2 := by nlinarith only [hsmall',hx]
  have hquad : B*M*‖u‖^2 ≤ ‖u‖/2 := by
    have h := mul_le_mul_of_nonneg_right hcoef hx
    nlinarith only [h]
  nlinarith only [hbound,hquad]

end SteklovLean.Costa
