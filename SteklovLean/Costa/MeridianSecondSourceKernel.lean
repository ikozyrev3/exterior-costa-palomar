module

public import Mathlib.Analysis.InnerProductSpace.NormPow
public import SteklovLean.Costa.MeridianChartAccelerationOneSidedJet

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 50000
set_option maxSynthPendingDepth 8
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
  weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

abbrev CostaGTSecondSourceInputs :=
  (ℂ →L[ℝ] CostaGTPlane) × (CostaGTPlane [×2]→L[ℝ] ℂ) ×
    (ℂ × (ℝ × (CostaGTPlane →L[ℝ] ℝ)))

/-- The exact normalized zero-Hessian source as a function of the inverse
chart differential, chart acceleration and physical solution jet. -/
def costaGTSecondSourceReading (D : CostaBackground) (s ρ : ℝ)
    (p : CostaGTSecondSourceInputs) : ℝ :=
  let T := fderiv ℝ (costaArticleSectionKernel D) (p.2.2.1,s*p.2.2.2.1);
  let G := ρ⁻¹ • p.2.2.2.2.comp p.1;
  -costaGTNormalizedHeightFromJets ρ T
    (s • fderiv ℝ (fderiv ℝ (costaArticleSectionKernel D)) (p.2.2.1,s*p.2.2.2.1))
    T.inverse G (costaGTNormalizedAccelerationHessian p.1 p.2.1 G)

/-- The source reading is locally smooth at a regular physical point where
the actual article-section kernel differential is invertible. -/
theorem costaGTSecondSourceReading_contDiffAt
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D) (s ρ : ℝ)
    (p : CostaGTSecondSourceInputs) (hp : p.2.2.1 ∈ costaRegularParameters)
    (hn : costaEuclideanCover p.2.2.1 ≠ 0)
    (hi : (fderiv ℝ (costaArticleSectionKernel D) (p.2.2.1,s*p.2.2.2.1)).IsInvertible) :
    ContDiffAt ℝ ∞ (costaGTSecondSourceReading D s ρ) p := by
  have hk := costaArticleSectionKernel_smooth D ha hp hn (s*p.2.2.2.1)
  have hk1 := hk.fderiv_right (m := ∞) (by simp)
  have hk2 := hk1.fderiv_right (m := ∞) (by simp)
  have hx : ContDiffAt ℝ ∞ (fun q : CostaGTSecondSourceInputs => (q.2.2.1,s*q.2.2.2.1)) p :=
    contDiffAt_snd.snd.fst.prodMk (contDiffAt_const.mul contDiffAt_snd.snd.snd.fst)
  have hT : ContDiffAt ℝ ∞ (fun q : CostaGTSecondSourceInputs =>
      fderiv ℝ (costaArticleSectionKernel D) (q.2.2.1,s*q.2.2.2.1)) p := hk1.comp p hx
  have hH : ContDiffAt ℝ ∞ (fun q : CostaGTSecondSourceInputs =>
      s • fderiv ℝ (fderiv ℝ (costaArticleSectionKernel D)) (q.2.2.1,s*q.2.2.2.1)) p :=
    (hk2.comp p hx).const_smul s
  have hV := hi.contDiffAt_map_inverse.comp p hT
  have hG : ContDiffAt ℝ ∞ (fun q : CostaGTSecondSourceInputs => ρ⁻¹ • q.2.2.2.2.comp q.1) p :=
    (contDiffAt_snd.snd.snd.snd.clm_comp contDiffAt_fst).const_smul _
  have hUinputs : ContDiffAt ℝ ∞ (fun q : CostaGTSecondSourceInputs =>
      (q.1,q.2.1,ρ⁻¹ • q.2.2.2.2.comp q.1)) p :=
    contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk hG)
  have hU : ContDiffAt ℝ ∞ (fun q : CostaGTSecondSourceInputs =>
      costaGTNormalizedAccelerationHessian q.1 q.2.1 (ρ⁻¹ • q.2.2.2.2.comp q.1)) p := by
    have hh := costaGTNormalizedAccelerationHessian_contDiff.contDiffAt (x :=
      (p.1,p.2.1,ρ⁻¹ • p.2.2.2.2.comp p.1))
    change ContDiffAt ℝ ∞ ((fun v : (ℂ →L[ℝ] CostaGTPlane) ×
      (CostaGTPlane [×2]→L[ℝ] ℂ) × (ℂ →L[ℝ] ℝ) =>
        costaGTNormalizedAccelerationHessian v.1 v.2.1 v.2.2) ∘
      (fun q : CostaGTSecondSourceInputs => (q.1,q.2.1,ρ⁻¹ • q.2.2.2.2.comp q.1))) p
    exact hh.comp p hUinputs
  have hinputs : ContDiffAt ℝ ∞ (fun q : CostaGTSecondSourceInputs =>
      (ρ, fderiv ℝ (costaArticleSectionKernel D) (q.2.2.1,s*q.2.2.2.1),
       s • fderiv ℝ (fderiv ℝ (costaArticleSectionKernel D)) (q.2.2.1,s*q.2.2.2.1),
       (fderiv ℝ (costaArticleSectionKernel D) (q.2.2.1,s*q.2.2.2.1)).inverse,
       ρ⁻¹ • q.2.2.2.2.comp q.1,
       costaGTNormalizedAccelerationHessian q.1 q.2.1 (ρ⁻¹ • q.2.2.2.2.comp q.1))) p :=
    contDiffAt_const.prodMk (hT.prodMk (hH.prodMk (hV.prodMk (hG.prodMk hU))))
  exact (costaGTNormalizedHeightFromJets_contDiff.contDiffAt.comp p hinputs).neg

end SteklovLean.Costa
