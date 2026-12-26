module

public import SteklovLean.Costa.MeridianC3HolderEnds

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

/-- The derivative in the tangential direction of a Hessian, read from a
third-order tensor, including the scaling between the quarter chart and the
original coordinates. -/
def costaGTThirdTangentialOriginalScale :
    (CostaGTPlane [×3]→L[ℝ] ℝ) →L[ℝ] (CostaGTPlane [×2]→L[ℝ] ℝ) :=
  (64:ℝ) • (ContinuousLinearMap.apply ℝ (CostaGTPlane [×2]→L[ℝ] ℝ) ((1,0):CostaGTPlane)).comp
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 3 => CostaGTPlane) ℝ).toContinuousLinearEquiv.toContinuousLinearMap

/-- Closed C³,α regularity already gives a Hölder tangential derivative of
the original Hessian along all horizontal segments away from the side edges. -/
theorem costaGTQuarter_C3Holder_tangentialHessianTrace
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K) (C : ℝ≥0)
    (hf : ContDiffOn ℝ 3 (fun q => P.solution (costaGTSpatialDilation (1/4) q))
      costaGTQuarterHalfSquare)
    (hthird : HolderOnWith C K.alpha
      (iteratedFDerivWithin ℝ 3 (fun q => P.solution (costaGTSpatialDilation (1/4) q))
        costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) :
    ∃ A : ℝ≥0, ∃ T : CostaGTPlane → (CostaGTPlane [×2]→L[ℝ] ℝ),
      HolderOnWith A K.alpha T costaGTQuarterHalfSquare ∧
      ∀ q ∈ costaGTQuarterHalfSquare, q.1 ∈ Ioo (-(1/128:ℝ)) (1/128) →
        HasDerivAt (fun t : ℝ => P.solutionHessian (costaGTSpatialDilation (1/4) q + (t,0))) (T q) 0 := by
  let S := costaGTQuarterHalfSquare
  let d := costaGTSpatialDilation (1/4)
  let f := fun q => P.solution (d q)
  let F := iteratedFDerivWithin ℝ 2 f S
  let J := iteratedFDerivWithin ℝ 3 f S
  let T := fun q => costaGTThirdTangentialOriginalScale (J q)
  have hLip : LipschitzOnWith ‖costaGTThirdTangentialOriginalScale‖₊
      costaGTThirdTangentialOriginalScale Set.univ :=
    costaGTThirdTangentialOriginalScale.lipschitzWith.lipschitzOnWith
  have hT : HolderOnWith (‖costaGTThirdTangentialOriginalScale‖₊ * C) K.alpha T S := by
    simpa [T,J,f,d,S,Function.comp_def] using hLip.holderOnWith.comp hthird (by intro z hz; trivial)
  refine ⟨‖costaGTThirdTangentialOriginalScale‖₊ * C,T,hT,?_⟩
  intro q hq hqside
  have huniq : UniqueDiffOn ℝ S := costaGTQuarter_uniqueDiffOn
  have hdiff : DifferentiableWithinAt ℝ F S q :=
    (hf.differentiableOn_iteratedFDerivWithin (m := 2) (by norm_num) huniq) q hq
  have hFder := hdiff.hasFDerivWithinAt.const_smul (16:ℝ)
  have heq : Set.EqOn (fun z => (16:ℝ) • F z) (fun z => P.solutionHessian (d z)) S := by
    intro z hz
    have hh := costaGTScaledSolution_iteratedFDerivWithin_two K P z hz
    change F z = (1/16:ℝ) • P.solutionHessian (d z) at hh
    change (16:ℝ) • F z = P.solutionHessian (d z)
    rw [hh,smul_smul]
    norm_num
  have hHder : HasFDerivWithinAt (fun z => P.solutionHessian (d z))
      ((16:ℝ) • fderivWithin ℝ F S q) S q := hFder.congr (fun z hz => (heq hz).symm) (heq hq).symm
  let line : ℝ → CostaGTPlane := fun t => q + ((4:ℝ)*t,0)
  have hline : HasDerivAt line ((4:ℝ) • ((1,0):CostaGTPlane)) 0 := by
    have hh := ((hasDerivAt_id (0:ℝ)).const_mul (4:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))
    simpa [line] using hh.const_add q
  have hline0 : line 0 = q := by simp [line]
  have hev : ∀ᶠ t : ℝ in 𝓝 0, line t ∈ S := by
    have hcont : ContinuousAt (fun t : ℝ => q.1+(4:ℝ)*t) 0 := by fun_prop
    have hh : ∀ᶠ t : ℝ in 𝓝 0, q.1+(4:ℝ)*t ∈ Ioo (-(1/128:ℝ)) (1/128) :=
      hcont (isOpen_Ioo.mem_nhds (by simpa using hqside))
    filter_upwards [hh] with t ht
    change line t ∈ costaGTQuarterHalfSquare
    simp only [costaGTQuarterHalfSquare,mem_prod,line,Prod.fst_add,Prod.snd_add,
      Prod.fst,Prod.snd,add_zero]
    exact ⟨⟨ht.1.le,ht.2.le⟩,hq.2⟩
  have hHder' : HasFDerivWithinAt (fun z => P.solutionHessian (d z))
      ((16:ℝ) • fderivWithin ℝ F S q) S (line 0) := by rwa [hline0]
  have hcomp := hHder'.comp_hasDerivAt 0 hline hev
  have heval : T q = (64:ℝ) • (fderivWithin ℝ F S q) (1,0) := by
    have h3 := congrFun (fderivWithin_iteratedFDerivWithin (𝕜 := ℝ) (f := f) (s := S) (n := 2)) q
    change fderivWithin ℝ F S q =
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 3 => CostaGTPlane) ℝ) (J q) at h3
    simp only [T,costaGTThirdTangentialOriginalScale,smul_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply]
    change (64:ℝ) • ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 3 => CostaGTPlane) ℝ) (J q)) (1,0) = _
    rw [← h3]
  rw [heval]
  convert hcomp using 1
  · funext t
    congr 1
    ext <;> simp [line,d,costaGTSpatialDilation,smul_eq_mul] <;> ring
  · simp only [smul_apply,map_smul,smul_smul]
    norm_num

end SteklovLean.Costa
