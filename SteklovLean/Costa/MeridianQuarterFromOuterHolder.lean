module

public import SteklovLean.Costa.MeridianTangentialFiniteJetAssembly

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 30000
set_option maxSynthPendingDepth 8

/-- Quarter dilation carries a genuine finite-order Hölder within-jet from
 the closed outer chart to the closed quarter half-square. -/
theorem costaGTQuarter_dilation_fromOuter_CnHolder
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (n : ℕ) (α C : ℝ≥0) (f : CostaGTPlane → Y)
    (hf : ContDiffOn ℝ n f costaGTOuterHalfSquare)
    (hH : HolderOnWith C α (iteratedFDerivWithin ℝ n f costaGTOuterHalfSquare)
      costaGTOuterHalfSquare) :
    let d := costaGTSpatialDilation (1/4)
    ContDiffOn ℝ n (f ∘ d) costaGTQuarterHalfSquare ∧
    ∃ A : ℝ≥0, HolderOnWith A α
      (iteratedFDerivWithin ℝ n (f ∘ d) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare := by
  intro d
  let S := costaGTQuarterHalfSquare
  let T := costaGTOuterHalfSquare
  let E : CostaGTPlane ≃L[ℝ] CostaGTPlane := ContinuousLinearEquiv.smulLeft (Units.mk0 (1/4:ℝ) (by norm_num))
  let L : CostaGTPlane →L[ℝ] CostaGTPlane := E.toContinuousLinearMap
  have hd : d = L := by funext z; simp [d,L,E,costaGTSpatialDilation]
  have hsub : S ⊆ T := costaGTQuarterHalfSquare_subset_inner.trans (fun z hz =>
    (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1)
  have hmap : MapsTo d S T := fun z hz => hsub (costaGTQuarterDilation_outer_to_quarter (hsub hz))
  have hpre : UniqueDiffOn ℝ (L ⁻¹' T) := E.uniqueDiffOn_preimage_iff.2 costaGTOuterHalfSquare_uniqueDiffOn
  have hSpre : S ⊆ L ⁻¹' T := by
    intro z hz
    change L z ∈ T
    rw [← hd]
    exact hmap hz
  have hcomp : ContDiffOn ℝ n (f ∘ L) (L ⁻¹' T) :=
    hf.comp L.contDiff.contDiffOn (fun _ hz => hz)
  have hcompS : ContDiffOn ℝ n (f ∘ d) S := by
    rw [hd]
    exact hcomp.mono hSpre
  let M := ContinuousMultilinearMap.compContinuousLinearMapL (F := Y) (fun _ : Fin n => L)
  have hdist (x y : CostaGTPlane) : dist (d x) (d y) ≤ dist x y := by
    change dist ((1/4:ℝ) • x) ((1/4:ℝ) • y) ≤ _
    rw [dist_smul₀]
    norm_num
    nlinarith [dist_nonneg (x := x) (y := y)]
  have hpreH : HolderOnWith C α (fun z => iteratedFDerivWithin ℝ n f T (d z)) S := by
    have hh := costaHolderOnWith_of_dist_bound S α (C:ℝ)
      (fun z => iteratedFDerivWithin ℝ n f T (d z)) (by
        intro x hx y hy
        have hp := Real.rpow_le_rpow dist_nonneg (hdist x y) α.coe_nonneg
        exact (hH.dist_le (hmap hx) (hmap hy)).trans (mul_le_mul_of_nonneg_left hp C.coe_nonneg))
    simpa using hh
  have hM : LipschitzOnWith ‖M‖₊ M Set.univ := M.lipschitzWith.lipschitzOnWith
  have hh := hM.holderOnWith.comp hpreH (by intro z hz; trivial)
  have heq (z : CostaGTPlane) (hz : z ∈ S) :
      iteratedFDerivWithin ℝ n (f ∘ d) S z = M (iteratedFDerivWithin ℝ n f T (d z)) := by
    have he := L.iteratedFDerivWithin_comp_right hf costaGTOuterHalfSquare_uniqueDiffOn hpre
      (by simpa only [← hd] using hmap hz) (i := n) (by simp)
    have hs := iteratedFDerivWithin_subset hSpre costaGTQuarter_uniqueDiffOn hpre hcomp hz
    rw [← hd] at he hs
    exact hs.trans he
  refine ⟨hcompS,‖M‖₊*C,?_⟩
  intro x hx y hy
  rw [heq x hx,heq y hy]
  simpa [M,Function.comp_def] using hh x hx y hy

/-- The assembled problem also carries its finite jets on the next quarter chart. -/
theorem costaGTTwiceQuarter_assemble_tangential_with_nextJets
    (k : ℕ)
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (hb1 : P.b1 = 0) (hb2 : P.b2 = 0) (hc : P.c = 0)
    (B H : ℝ≥0) (hP : CostaGTBoundaryVectorFirstOrderControls K P B H)
    (hβ : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ P.beta1 x ∧ ContDiffAt ℝ ∞ P.beta2 x)
    (CH CA CS CD : ℝ≥0)
    (hf : ContDiffOn ℝ (k+3) (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hH : HolderOnWith CH K.alpha (iteratedFDerivWithin ℝ (k+3)
      (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hA : ContDiffOn ℝ (k+2) (fun q => (P.a11 (costaGTSpatialDilation (1/4) q),
      P.a12 (costaGTSpatialDilation (1/4) q),P.a22 (costaGTSpatialDilation (1/4) q))) costaGTQuarterHalfSquare)
    (hAH : HolderOnWith CA K.alpha (iteratedFDerivWithin ℝ (k+2)
      (fun q => (P.a11 (costaGTSpatialDilation (1/4) q),P.a12 (costaGTSpatialDilation (1/4) q),
        P.a22 (costaGTSpatialDilation (1/4) q))) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hs : ContDiffOn ℝ (k+2) (fun q => P.source (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hsH : HolderOnWith CS K.alpha (iteratedFDerivWithin ℝ (k+2)
      (fun q => P.source (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hdata : ContDiffOn ℝ (k+2) P.boundaryDerivative costaGTBoundaryInterval)
    (hdataH : HolderOnWith CD K.alpha (iteratedFDerivWithin ℝ (k+2) P.boundaryDerivative costaGTBoundaryInterval)
      costaGTBoundaryInterval) :
    let d := costaGTSpatialDilation (1/4)
    let v := fun z => fderivWithin ℝ (fun q => P.solution (d q)) costaGTQuarterHalfSquare z (1,0)
    let f := fun q => (P.source (d q),P.a11 (d q),P.a12 (d q),P.a22 (d q))
    let F := fun z => costaGTTangentialBulkFromJets
      ((4:ℝ) • (fderivWithin ℝ f costaGTQuarterHalfSquare z) (1,0),P.solutionHessian (d z))
    ∃ Q : CostaGTFlatObliqueProblem (costaGTQuarterControls (costaGTQuarterControls K)),
      Q.a11 = costaGTScaledA11 (1/4) (costaGTScaledA11 (1/4) P.a11) ∧
      Q.a12 = costaGTScaledA12 (1/4) (costaGTScaledA12 (1/4) P.a12) ∧
      Q.a22 = costaGTScaledA22 (1/4) (costaGTScaledA22 (1/4) P.a22) ∧
      Q.b1 = 0 ∧ Q.b2 = 0 ∧ Q.c = 0 ∧
      Q.beta1 = costaGTScaledBeta1 (1/4) (costaGTScaledBeta1 (1/4) P.beta1) ∧
      Q.beta2 = costaGTScaledBeta2 (1/4) (costaGTScaledBeta2 (1/4) P.beta2) ∧
      Q.solution = (fun z => v (d z)) ∧
      Q.source = (fun z => (1/1024:ℝ) * F (d z)) ∧
      Q.boundaryData = (fun x => (1/4:ℝ) * costaGTTangentialRobinData K P ((1/16:ℝ)*x)) ∧
      Q.boundaryDerivative = (fun x => (1/64:ℝ) * deriv (costaGTTangentialRobinData K P) ((1/16:ℝ)*x)) ∧
      CostaGTBoundaryVectorFirstOrderControls (costaGTQuarterControls (costaGTQuarterControls K)) Q B H ∧
      (ContDiffOn ℝ (k+1) Q.source costaGTOuterHalfSquare ∧
        ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (k+1) Q.source costaGTOuterHalfSquare) costaGTOuterHalfSquare) ∧
      (ContDiffOn ℝ (k+1) Q.boundaryDerivative costaGTBoundaryInterval ∧
        ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (k+1) Q.boundaryDerivative costaGTBoundaryInterval) costaGTBoundaryInterval) ∧
      (let A := fun z => (Q.a11 z,Q.a12 z,Q.a22 z); ContDiffOn ℝ (k+1) A costaGTOuterHalfSquare ∧
        ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (k+1) A costaGTOuterHalfSquare) costaGTOuterHalfSquare) ∧
      (ContDiffOn ℝ (k+2) Q.solution costaGTOuterHalfSquare ∧
        ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (k+2) Q.solution costaGTOuterHalfSquare)
          costaGTOuterHalfSquare) ∧
      (∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ Q.beta1 x ∧ ContDiffAt ℝ ∞ Q.beta2 x) ∧
      (let g := fun z => Q.source (d z); ContDiffOn ℝ (k+1) g costaGTQuarterHalfSquare ∧
        ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (k+1) g costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) ∧
      (let A := fun z => (Q.a11 (d z),Q.a12 (d z),Q.a22 (d z)); ContDiffOn ℝ (k+1) A costaGTQuarterHalfSquare ∧
        ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (k+1) A costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) ∧
      (let g := fun z => Q.solution (d z); ContDiffOn ℝ (k+2) g costaGTQuarterHalfSquare ∧
        ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (k+2) g costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) := by
  intro d v f F
  obtain ⟨Q,ha11,ha12,ha22,hb1',hb2',hc',hβ1,hβ2,hsol,hsource,hboundary,hboundaryD,hcontrols,
    ⟨hsQ,CsQ,hsQH⟩,⟨hdQ,CdQ,hdQH⟩,⟨hAQ,CAQ,hAQH⟩,⟨hvQ,CvQ,hvQH⟩,hβQ⟩ :=
    costaGTTwiceQuarter_assemble_tangential_of_higherJets k K P hb1 hb2 hc B H hP hβ CH CA CS CD
      hf hH hA hAH hs hsH hdata hdataH
  have hsNext := costaGTQuarter_dilation_fromOuter_CnHolder (k+1) K.alpha CsQ Q.source hsQ hsQH
  have hANext := costaGTQuarter_dilation_fromOuter_CnHolder (k+1) K.alpha CAQ
    (fun z => (Q.a11 z,Q.a12 z,Q.a22 z)) hAQ hAQH
  have hvNext := costaGTQuarter_dilation_fromOuter_CnHolder (k+2) K.alpha CvQ Q.solution hvQ hvQH
  refine ⟨Q,ha11,ha12,ha22,hb1',hb2',hc',hβ1,hβ2,hsol,hsource,hboundary,hboundaryD,hcontrols,
    ⟨hsQ,CsQ,hsQH⟩,⟨hdQ,CdQ,hdQH⟩,⟨hAQ,CAQ,hAQH⟩,⟨hvQ,CvQ,hvQH⟩,hβQ,?_,?_,?_⟩
  · simpa [Function.comp_def, d] using hsNext
  · simpa [Function.comp_def, d] using hANext
  · simpa [Function.comp_def, d] using hvNext

end SteklovLean.Costa
