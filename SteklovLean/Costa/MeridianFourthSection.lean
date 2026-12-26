module

public import Mathlib.Analysis.InnerProductSpace.NormPow
public import SteklovLean.Costa.BoundaryHessianActualChart
public import SteklovLean.Costa.FlowResidualContinuity
public import SteklovLean.Costa.MeridianSectionChartRealization

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 30000
set_option maxSynthPendingDepth 8

/-- C⁴ of the true scalar height gives C⁴ of the exact rescaled article
section on the same closed thrice-scaled physical chart. -/
theorem costaActualGTChart_tripleScaled_section_C4
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (s : ℝ) (hs : 0 < s)
    (α : ℝ≥0) (K : CostaGTFlatObliqueControls)
    (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K)
    (hregular : ∀ z ∈ costaGTOuterHalfSquare,
      costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z ∈ costaRegularParameters ∧
      costaEuclideanCover (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z) ≠ 0)
    (hf : let d := costaGTSpatialDilation (1/4)
      ContDiffOn ℝ 4 (fun z => W.problem.solution (d (d (d z)))) costaGTQuarterHalfSquare) :
    let d := costaGTSpatialDilation (1/4)
    ContDiffOn ℝ 4 (fun q =>
      let z := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart (d (d (d q)))
      s⁻¹ • costaArticleSectionKernel D (z,
        openLiftReading (costaPhysicalHoleClosedLift s) (costaPhysicalHoleClosedReading s)
          (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H s) u.val.1) z))
      costaGTQuarterHalfSquare := by
  intro d
  let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
  let p := fun q => d (d (d q))
  let L : CostaGTPlane →L[ℝ] CostaGTPlane := (1/64:ℝ) • ContinuousLinearMap.id ℝ CostaGTPlane
  have hL : p = L := by
    funext q
    simp [p,d,L,costaGTSpatialDilation,smul_smul]
    norm_num
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare := costaGTQuarterHalfSquare_subset_inner.trans
    (fun z hz => (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1)
  have hmap (z : CostaGTPlane) (hz : z ∈ costaGTQuarterHalfSquare) : p z ∈ costaGTOuterHalfSquare := by
    have h1 : d z ∈ costaGTQuarterHalfSquare := costaGTQuarterDilation_outer_to_quarter (hsub hz)
    have h2 : d (d z) ∈ costaGTQuarterHalfSquare := costaGTQuarterDilation_outer_to_quarter (hsub h1)
    exact hsub (costaGTQuarterDilation_outer_to_quarter (hsub h2))
  have hψ : ContDiffOn ℝ 4 (fun z => ψ (p z)) costaGTQuarterHalfSquare := by
    intro z hz
    have hψat : ContDiffAt ℝ ∞ ψ (p z) :=
      costaGTPhysicalArticleMap_contDiffAt_smooth s W.rho W.rho_pos W.rho_le W.gamma t₀ W.chart (p z) (hmap z hz)
    have hpat : ContDiffAt ℝ ∞ p z := by rw [hL]; exact L.contDiff.contDiffAt
    exact ((hψat.comp z hpat).of_le (by simp)).contDiffWithinAt
  have hvalue : ContDiffOn ℝ 4 (fun z => s * W.problem.solution (p z)) costaGTQuarterHalfSquare := by
    simpa only [p,smul_eq_mul] using hf.const_smul s
  have hpair : ContDiffOn ℝ 4 (fun z => (ψ (p z),s * W.problem.solution (p z))) costaGTQuarterHalfSquare :=
    hψ.prodMk hvalue
  have hsection : ContDiffOn ℝ 4 (fun z => s⁻¹ • costaArticleSectionKernel D (ψ (p z),s * W.problem.solution (p z)))
      costaGTQuarterHalfSquare := by
    have hh : ContDiffOn ℝ 4 (fun z => costaArticleSectionKernel D (ψ (p z),s * W.problem.solution (p z)))
        costaGTQuarterHalfSquare := by
      intro z hz
      have hk := costaArticleSectionKernel_smooth D ha (hregular (p z) (hmap z hz)).1
        (hregular (p z) (hmap z hz)).2 (s * W.problem.solution (p z))
      exact (hk.of_le (by simp)).comp_contDiffWithinAt z (hpair z hz)
    exact hh.const_smul s⁻¹
  apply hsection.congr
  intro z hz
  rw [W.problem_solution_eq]
  simp [costaActualGTWeightedSourceLocalSolution,ne_of_gt hs,ψ,p]

/-- Every point of the C⁴ section is exactly a point of the same global
rescaled weighted Costa surface. -/
theorem costaActualGTChart_tripleScaled_section_C4_realization
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (s : ℝ) (hs : 0 < s)
    (hr : s < costaExteriorAtlasRadius H)
    (α : ℝ≥0) (K : CostaGTFlatObliqueControls)
    (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K)
    (hregular : ∀ z ∈ costaGTOuterHalfSquare,
      costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z ∈ costaRegularParameters ∧
      costaEuclideanCover (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z) ≠ 0)
    (hf : let d := costaGTSpatialDilation (1/4)
      ContDiffOn ℝ 4 (fun z => W.problem.solution (d (d (d z)))) costaGTQuarterHalfSquare) :
    let d := costaGTSpatialDilation (1/4)
    (ContDiffOn ℝ 4 (fun q =>
      let z := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart (d (d (d q)))
      s⁻¹ • costaArticleSectionKernel D (z,
        openLiftReading (costaPhysicalHoleClosedLift s) (costaPhysicalHoleClosedReading s)
          (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H s) u.val.1) z))
      costaGTQuarterHalfSquare) ∧
    ∀ q ∈ costaGTQuarterHalfSquare,
      let z := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart (d (d (d q)))
      ∃ p : costaRegularExteriorSet s,
        (costaRegularExteriorHomeomorph H s (hr.trans_le (costaExteriorAtlasRadius_le H)) p).val.val =
          costaSquareProjection z ∧
        s⁻¹ • costaArticleSectionKernel D (z,
          openLiftReading (costaPhysicalHoleClosedLift s) (costaPhysicalHoleClosedReading s)
            (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H s) u.val.1) z) =
          (costaChallengeWeightedSurface H s hs α u D ∘
            costaRegularExteriorHomeomorph H s (hr.trans_le (costaExteriorAtlasRadius_le H))) p := by
  intro d
  refine ⟨costaActualGTChart_tripleScaled_section_C4 H D ha s hs α K u t₀ W hregular hf,?_⟩
  intro q hq z
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare := costaGTQuarterHalfSquare_subset_inner.trans
    (fun x hx => (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hx).1)
  have h1 : d q ∈ costaGTQuarterHalfSquare := costaGTQuarterDilation_outer_to_quarter (hsub hq)
  have h2 : d (d q) ∈ costaGTQuarterHalfSquare := costaGTQuarterDilation_outer_to_quarter (hsub h1)
  have hp : d (d (d q)) ∈ costaGTOuterHalfSquare :=
    hsub (costaGTQuarterDilation_outer_to_quarter (hsub h2))
  obtain ⟨r,hrproj,hflow⟩ := costaActualGTChart_closedSection_eq_weightedSurface H D s hs
    W.scale_lt α u t₀ K W _ hp (hregular _ hp).1
  let E := costaRegularExteriorHomeomorph H s (hr.trans_le (costaExteriorAtlasRadius_le H))
  obtain ⟨p,hpE⟩ := E.surjective r
  refine ⟨p,?_,?_⟩
  · change (E p).val.val = costaSquareProjection z
    rw [hpE]
    exact hrproj
  · change _ = costaChallengeWeightedSurface H s hs α u D (E p)
    rw [hpE]
    exact hflow

end SteklovLean.Costa
