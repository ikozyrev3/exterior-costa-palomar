module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import SteklovLean.Costa.ActualGTUniformProblemFamily
public import SteklovLean.Costa.BoundaryHessianActualChart
public import SteklovLean.Costa.FlowResidualContinuity

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 30000
set_option maxSynthPendingDepth 8

/-- Any finite-order height on a positively scaled quarter chart gives the
same-order exact physical article section on that chart. -/
theorem costaActualGTChart_scaled_section_Cn
    (n : ℕ) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (s : ℝ) (hs : 0 < s)
    (α : ℝ≥0) (K : CostaGTFlatObliqueControls)
    (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K)
    (hregular : ∀ z ∈ costaGTOuterHalfSquare,
      costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z ∈ costaRegularParameters ∧
      costaEuclideanCover (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z) ≠ 0)
    (hf : ContDiffOn ℝ n (fun z => W.problem.solution (costaGTSpatialDilation r z)) costaGTQuarterHalfSquare) :
    ContDiffOn ℝ n (fun q =>
      let z := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart (costaGTSpatialDilation r q)
      s⁻¹ • costaArticleSectionKernel D (z,
        openLiftReading (costaPhysicalHoleClosedLift s) (costaPhysicalHoleClosedReading s)
          (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H s) u.val.1) z))
      costaGTQuarterHalfSquare := by
  let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
  let p := costaGTSpatialDilation r
  let L : CostaGTPlane →L[ℝ] CostaGTPlane := r • ContinuousLinearMap.id ℝ CostaGTPlane
  have hL : p = L := by funext q; simp [p,L,costaGTSpatialDilation]
  have hmap (z : CostaGTPlane) (hz : z ∈ costaGTQuarterHalfSquare) : p z ∈ costaGTOuterHalfSquare := by
    change z.1 ∈ Icc (-(1/128:ℝ)) (1/128) ∧ z.2 ∈ Icc (-(1/128:ℝ)) 0 at hz
    have hx : |z.1| ≤ (1/128:ℝ) := abs_le.mpr hz.1
    have hy : |z.2| ≤ (1/128:ℝ) := abs_le.mpr ⟨hz.2.1,by linarith [hz.2.2]⟩
    have hx' : |r*z.1| ≤ (1/128:ℝ) := by
      rw [abs_mul,abs_of_pos hr]
      exact (mul_le_mul_of_nonneg_right hr1 (abs_nonneg _)).trans (by simpa using hx)
    have hy' : |r*z.2| ≤ (1/128:ℝ) := by
      rw [abs_mul,abs_of_pos hr]
      exact (mul_le_mul_of_nonneg_right hr1 (abs_nonneg _)).trans (by simpa using hy)
    have hx'' := abs_le.mp hx'
    have hy'' := abs_le.mp hy'
    change r*z.1 ∈ Icc (-(1/32:ℝ)) (1/32) ∧ r*z.2 ∈ Icc (-(1/32:ℝ)) 0
    exact ⟨⟨by linarith [hx''.1],by linarith [hx''.2]⟩,
      ⟨by linarith [hy''.1],mul_nonpos_of_nonneg_of_nonpos hr.le hz.2.2⟩⟩
  have hψ : ContDiffOn ℝ n (fun z => ψ (p z)) costaGTQuarterHalfSquare := by
    intro z hz
    have hψat : ContDiffAt ℝ ∞ ψ (p z) :=
      costaGTPhysicalArticleMap_contDiffAt_smooth s W.rho W.rho_pos W.rho_le W.gamma t₀ W.chart (p z) (hmap z hz)
    have hpat : ContDiffAt ℝ ∞ p z := by rw [hL]; exact L.contDiff.contDiffAt
    exact ((hψat.comp z hpat).of_le (by simp)).contDiffWithinAt
  have hvalue : ContDiffOn ℝ n (fun z => s * W.problem.solution (p z)) costaGTQuarterHalfSquare := by
    simpa only [p,smul_eq_mul] using hf.const_smul s
  have hpair : ContDiffOn ℝ n (fun z => (ψ (p z),s * W.problem.solution (p z))) costaGTQuarterHalfSquare :=
    hψ.prodMk hvalue
  have hsection : ContDiffOn ℝ n (fun z => s⁻¹ • costaArticleSectionKernel D (ψ (p z),s * W.problem.solution (p z)))
      costaGTQuarterHalfSquare := by
    have hh : ContDiffOn ℝ n (fun z => costaArticleSectionKernel D (ψ (p z),s * W.problem.solution (p z)))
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

end SteklovLean.Costa
