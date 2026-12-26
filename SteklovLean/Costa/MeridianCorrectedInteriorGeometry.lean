module

public import SteklovLean.Costa.FlowInteriorSmoothCharts
public import SteklovLean.Costa.FlowInteriorTrace
public import SteklovLean.Costa.MeridianCorrectedInteriorSmooth

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Set Manifold
open scoped Topology ContDiff NNReal Manifold
set_option maxHeartbeats 16000000
set_option linter.style.haveILetI false

theorem costaMeridian_smooth_projected_zero_corrected (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : (α:ℝ) < 1) :
    ∃ s > 0, ∀ ε (hε : 0 < ε) (u : CostaPhysicalHoleWeightedSource H ε hε α),
      ‖u‖ < s →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      ∀ z : costaPhysicalHoleInteriorLift ε, z.val ∈ costaRegularParameters →
        let f := costaMeridianLift D H ε hε α u
        let A := fderiv ℝ f z.val
        ContDiffAt ℝ ∞ f z.val ∧ Function.Injective A ∧
          ((LinearMap.range A.toLinearMap)ᗮ).orthogonalProjectionOnto
            (parametricCurvatureJet 1 Complex.I (A,fderiv ℝ (fderiv ℝ f) z.val)) = 0 := by
  obtain ⟨s1,hs1,hheight⟩ := costaMeridian_height_smooth_interior_corrected D ha H O α hα hα1
  obtain ⟨s2,hs2,htrace⟩ := costaMeridian_projected_zero D ha H α
  refine ⟨min s1 s2,lt_min hs1 hs2,?_⟩
  intro ε hε u hu he z hz f A
  have hf := hheight ε hε u (hu.trans_le (min_le_left _ _)) he z hz
  have hn := costaMeridian_lift_nonzero D ha H ε hε z hz
  have hk := costaArticleSectionKernel_smooth D ha hz hn (costaTimeReading H ε hε α u z.val)
  have hsmooth : ContDiffAt ℝ ∞ f z.val := hk.comp z.val (contDiffAt_id.prodMk hf)
  have hproj := htrace ε hε u (hu.trans_le (min_le_right _ _)) he z hz
  exact ⟨hsmooth,hproj.2⟩


/-- Existing sufficiently small nonlinear solutions give smooth minimal
interior charts of the actual rescaled surface. -/
theorem costaMeridian_actual_solution_interior_smooth_minimal
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : (α : ℝ) < 1) :
    ∃ s δ : ℝ, 0 < s ∧ 0 < δ ∧
      ∀ ε (hε : 0 < ε), ε < δ → ∀ (hr : ε < costaExteriorAtlasRadius H)
        (u : CostaPhysicalHoleWeightedSource H ε hε α),
        ‖u‖ < s →
        (∀ x : costaCarrierRegularSet ε,
          costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
            costaRegularCarrierResidual D H ε hε α u x = 0) →
        letI := costaExteriorChartedSpace H ε hε hr
        letI := costaExteriorChartedSpace_isManifold H ε hε hr
        let X := costaChallengeWeightedSurface H ε hε α u D ∘
          costaRegularExteriorHomeomorph H ε (hr.trans_le (costaExteriorAtlasRadius_le H))
        ∀ c ∈ IsManifold.maximalAtlas SurfaceModel ∞ (costaRegularExteriorSet ε),
          ∀ p ∈ c.source, SurfaceModel.IsInteriorPoint p →
            ContDiffAt ℝ ∞ (X ∘ (c.extend SurfaceModel).symm) (c.extend SurfaceModel p) ∧
            parametricMeanCurvatureTraceNumerator (X ∘ (c.extend SurfaceModel).symm)
              (c.extend SurfaceModel).target (c.extend SurfaceModel p) = 0 := by
  obtain ⟨s,hs,h⟩ := costaMeridian_smooth_projected_zero_corrected D ha H O α hα hα1
  obtain ⟨δ1,hδ1,hsmooth⟩ := costaWeighted_interior_smooth_charts D H
  obtain ⟨δ2,hδ2,htrace⟩ := costaWeighted_interior_trace D ha H
  refine ⟨s,min δ1 δ2,hs,lt_min hδ1 hδ2,?_⟩
  intro ε hε hδ hr u hu he
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro X c hc p hp hi
  have hz := h ε hε u hu he
  constructor
  · apply hsmooth ε hε (hδ.trans_le (min_le_left _ _)) hr α u
    · intro z hz'
      exact (hz z hz').1
    · exact hc
    · exact hp
    · exact hi
  · apply htrace ε hε (hδ.trans_le (min_le_right _ _)) hr α u
    · intro z hz'
      obtain ⟨hf,hin,hcurv⟩ := hz z hz'
      exact ⟨hf.of_le (by norm_num),hin,hcurv⟩
    · exact hc
    · exact hp
    · exact hi

end SteklovLean.Costa
