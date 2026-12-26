module

public import SteklovLean.Costa.MeridianSecondJetInput
public import SteklovLean.Costa.MeridianSecondJetPairing

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 20000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
  weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

/-- The physical chart coordinate, actual solution and its full gradient
jointly form a C²,α input jet on the closed quarter square. -/
theorem costaActualGTChart_quarter_physicalSolutionInput_C2Holder
    (H : HoffmanMeeks1985CostaEmbeddedness) (s : ℝ) (hs : 0 < s)
    (α : ℝ≥0) (K : CostaGTFlatObliqueControls)
    (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (Kq : CostaGTFlatObliqueControls) (Q : CostaGTFlatObliqueProblem Kq)
    (B Hβ : ℝ≥0) (hP : CostaGTBoundaryVectorFirstOrderControls Kq Q B Hβ)
    (C : ℝ≥0)
    (hf : ContDiffOn ℝ 3 (fun q => Q.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hthird : HolderOnWith C Kq.alpha
      (iteratedFDerivWithin ℝ 3 (fun q => Q.solution (costaGTSpatialDilation (1/4) q))
        costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) :
    let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
    let J := fun q => (ψ (costaGTSpatialDilation (1/4) q),
      (Q.solution (costaGTSpatialDilation (1/4) q), Q.solutionGradient (costaGTSpatialDilation (1/4) q)))
    ContDiffOn ℝ 2 J costaGTQuarterHalfSquare ∧
    ∃ A : ℝ≥0, HolderOnWith A Kq.alpha (iteratedFDerivWithin ℝ 2 J costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  intro ψ J
  let d := costaGTSpatialDilation (1/4)
  let f := fun q => ψ (d q)
  let g := fun q => (Q.solution (d q),Q.solutionGradient (d q))
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
    costaGTQuarterHalfSquare_subset_inner.trans (fun z hz =>
      (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1)
  have hmap : MapsTo d costaGTQuarterHalfSquare costaGTOuterHalfSquare := by
    intro q hq
    exact hsub (costaGTQuarterDilation_outer_to_quarter (hsub hq))
  have hψ (q : CostaGTPlane) (hq : q ∈ costaGTQuarterHalfSquare) : ContDiffAt ℝ ∞ f q := by
    have hh := costaGTPhysicalArticleMap_contDiffAt_smooth s W.rho W.rho_pos W.rho_le W.gamma t₀ W.chart (d q) (hmap hq)
    exact hh.comp q ((contDiffAt_id : ContDiffAt ℝ ∞ (fun z : CostaGTPlane => z) q).const_smul (1/4:ℝ))
  have hsmooth0 := costaGTQuarter_smooth_C2Holder Kq.alpha Kq.alpha_lt_one.le f hψ
  obtain ⟨hf2,AF,hF⟩ := hsmooth0
  have hjoint0 := costaGTQuarter_solutionGradient_joint_C2Holder O Kq Q B Hβ hP C hf hthird
  obtain ⟨hg2,AG,hG⟩ := hjoint0
  exact costaGTQuarter_pair_C2Holder Kq.alpha AF AG f g hf2 hg2 hF hG

end SteklovLean.Costa
