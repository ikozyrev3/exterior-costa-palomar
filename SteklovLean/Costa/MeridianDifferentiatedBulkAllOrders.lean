module

public import SteklovLean.Costa.MeridianBoundaryHolderAllOrders
public import SteklovLean.Costa.MeridianDifferentiatedBulkHolder
public import SteklovLean.Costa.MeridianSecondJetComposition

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 30000
set_option maxSynthPendingDepth 8

/-- The actual scaled Hessian has a Cⁿ,α jet from the height's Cⁿ⁺²,α jet. -/
theorem costaGTQuarter_actualHessian_CnHolder_of_height
    (n : ℕ) (K : CostaGTFlatObliqueControls) (Q : CostaGTFlatObliqueProblem K) (C : ℝ≥0)
    (hf : ContDiffOn ℝ (n+2) (fun q => Q.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hH : HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (n+2)
      (fun q => Q.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) :
    let H := fun q => Q.solutionHessian (costaGTSpatialDilation (1/4) q)
    ContDiffOn ℝ n H costaGTQuarterHalfSquare ∧
    ∃ A : ℝ≥0, HolderOnWith A K.alpha (iteratedFDerivWithin ℝ n H costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  intro H
  let S := costaGTQuarterHalfSquare
  let f := fun q => Q.solution (costaGTSpatialDilation (1/4) q)
  let G := fderivWithin ℝ f S
  let D := fderivWithin ℝ G S
  have hG : ContDiffOn ℝ (n+1) G S := by
    intro z hz
    exact (hf z hz).fderivWithin_right costaGTQuarter_uniqueDiffOn (by push_cast; norm_num [add_assoc]) hz
  obtain ⟨CG,hGH⟩ := costaGTQuarter_gradientWithinHolder_of_next (n+1) K.alpha C f (by
    convert hH using 1 <;> congr 1 <;> omega)
  have hD : ContDiffOn ℝ n D S := by
    intro z hz
    exact (hG z hz).fderivWithin_right costaGTQuarter_uniqueDiffOn (by push_cast; simp) hz
  obtain ⟨CD,hDH⟩ := costaGTQuarter_gradientWithinHolder_of_next n K.alpha CG G hGH
  let R := costaGTVectorHessianUncurryMap ℝ
  let L : (CostaGTPlane →L[ℝ] (CostaGTPlane →L[ℝ] ℝ)) →L[ℝ]
      (CostaGTPlane [×2]→L[ℝ] ℝ) := (16:ℝ) • R
  have hL : ∀ z ∈ S, ContDiffAt ℝ ∞ L (D z) := by
    intro z hz
    exact L.contDiff.contDiffAt
  obtain ⟨hcomp,CL,hLH⟩ := costaGTQuarter_localSmoothComposition_CnHolder n K.alpha CD
    K.alpha_pos K.alpha_lt_one.le D hD hDH L hL
  have heq : Set.EqOn H (L ∘ D) S := by
    intro z hz
    have h := costaGTQuarter_hessian_eq_uncurriedGradientDerivative f z hz
    have h2 := costaGTScaledSolution_iteratedFDerivWithin_two K Q z hz
    have hh : (1/16:ℝ) • H z = R (D z) := h2.symm.trans h
    change H z = (16:ℝ) • R (D z)
    rw [← hh]
    simp [smul_smul]
  refine ⟨hcomp.congr heq,CL,?_⟩
  intro x hx y hy
  rw [iteratedFDerivWithin_congr heq hx n,iteratedFDerivWithin_congr heq hy n]
  exact hLH x hx y hy

/-- The differentiated elliptic source expression has a Cⁿ,α jet from
one higher jet of the coefficients and the corresponding actual Hessian jet. -/
theorem costaGTQuarter_differentiatedBulk_CnHolder_of_jets
    (n : ℕ) (α C H : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1)
    (f : CostaGTPlane → ℝ × ℝ × ℝ × ℝ)
    (h : CostaGTPlane → CostaGTPlane [×2]→L[ℝ] ℝ)
    (hf : ContDiffOn ℝ (n+1) f costaGTQuarterHalfSquare)
    (hfH : HolderOnWith C α (iteratedFDerivWithin ℝ (n+1) f costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare)
    (hh : ContDiffOn ℝ n h costaGTQuarterHalfSquare)
    (hhH : HolderOnWith H α (iteratedFDerivWithin ℝ n h costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare) :
    let F := fun z => costaGTTangentialBulkFromJets
      ((4:ℝ) • (fderivWithin ℝ f costaGTQuarterHalfSquare z) (1,0),h z)
    ContDiffOn ℝ n F costaGTQuarterHalfSquare ∧
    ∃ M : ℝ≥0, HolderOnWith M α (iteratedFDerivWithin ℝ n F costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  intro F
  let S := costaGTQuarterHalfSquare
  let D := fderivWithin ℝ f S
  have hD : ContDiffOn ℝ n D S := by
    intro z hz
    exact (hf z hz).fderivWithin_right costaGTQuarter_uniqueDiffOn (by push_cast; simp) hz
  obtain ⟨CD,hDH⟩ := costaGTQuarter_gradientWithinHolder_of_next n α C f hfH
  let E : (CostaGTPlane →L[ℝ] (ℝ × ℝ × ℝ × ℝ)) →L[ℝ] (ℝ × ℝ × ℝ × ℝ) :=
    (4:ℝ) • ContinuousLinearMap.apply ℝ (ℝ × ℝ × ℝ × ℝ) (1,0)
  have hE : ∀ z ∈ S, ContDiffAt ℝ ∞ E (D z) := by
    intro z hz
    exact E.contDiff.contDiffAt
  obtain ⟨hED,CE,hEDH⟩ := costaGTQuarter_localSmoothComposition_CnHolder n α CD hα hα1 D hD hDH E hE
  obtain ⟨hJ,CJ,hJH⟩ := costaGTQuarter_pair_CnHolder n α CE H (E ∘ D) h hED hh hEDH hhH
  have hΦ : ∀ z ∈ S, ContDiffAt ℝ ∞ costaGTTangentialBulkFromJets ((E ∘ D) z,h z) := by
    intro z hz
    exact costaGTTangentialBulkFromJets_contDiff.contDiffAt
  have hres := costaGTQuarter_localSmoothComposition_CnHolder n α CJ hα hα1
    (fun z => ((E ∘ D) z,h z)) hJ hJH costaGTTangentialBulkFromJets hΦ
  simpa only [F,E,D,Function.comp_def,smul_apply,ContinuousLinearMap.apply_apply] using hres


/-- Any continuous representative of the differentiated bulk source agrees
on the closed quarter chart with the Cⁿ,α expression determined by the
actual coefficient and solution jets. -/
theorem costaGTQuarter_differentiatedBulk_CnHolder
    (n : ℕ)
    (K : CostaGTFlatObliqueControls) (Q : CostaGTFlatObliqueProblem K)
    (C3 CA CF C0 : ℝ≥0) (F : CostaGTPlane → ℝ)
    (hf : ContDiffOn ℝ (n+2) (fun q => Q.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hthird : HolderOnWith C3 K.alpha
      (iteratedFDerivWithin ℝ (n+2) (fun q => Q.solution (costaGTSpatialDilation (1/4) q))
        costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hA : ContDiffOn ℝ (n+1) (fun q => (Q.a11 (costaGTSpatialDilation (1/4) q),
      Q.a12 (costaGTSpatialDilation (1/4) q),Q.a22 (costaGTSpatialDilation (1/4) q))) costaGTQuarterHalfSquare)
    (hAH : HolderOnWith CA K.alpha
      (iteratedFDerivWithin ℝ (n+1) (fun q => (Q.a11 (costaGTSpatialDilation (1/4) q),
        Q.a12 (costaGTSpatialDilation (1/4) q),Q.a22 (costaGTSpatialDilation (1/4) q)))
        costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hs : ContDiffOn ℝ (n+1) (fun q => Q.source (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hsH : HolderOnWith CF K.alpha
      (iteratedFDerivWithin ℝ (n+1) (fun q => Q.source (costaGTSpatialDilation (1/4) q))
        costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hF : HolderOnWith C0 K.alpha F costaGTQuarterHalfSquare)
    (hinter : ∀ z ∈ interior costaGTQuarterHalfSquare,
      let y := costaGTSpatialDilation (1/4) z
      F z = fderiv ℝ Q.source y (1,0) -
        fderiv ℝ Q.a11 y (1,0) * Q.solutionHessian y ![(1,0),(1,0)] -
        fderiv ℝ Q.a12 y (1,0) * (Q.solutionHessian y ![(1,0),(0,1)] +
          Q.solutionHessian y ![(0,1),(1,0)]) -
        fderiv ℝ Q.a22 y (1,0) * Q.solutionHessian y ![(0,1),(0,1)])
    (hdiff : ∀ z ∈ interior costaGTQuarterHalfSquare,
      ∀ f ∈ [Q.source,Q.a11,Q.a12,Q.a22],
        DifferentiableAt ℝ f (costaGTSpatialDilation (1/4) z)) :
    ContDiffOn ℝ n F costaGTQuarterHalfSquare ∧
    ∃ M : ℝ≥0, HolderOnWith M K.alpha
      (iteratedFDerivWithin ℝ n F costaGTQuarterHalfSquare) costaGTQuarterHalfSquare := by
  let S := costaGTQuarterHalfSquare
  let d := costaGTSpatialDilation (1/4)
  let f := fun q => (Q.source (d q),Q.a11 (d q),Q.a12 (d q),Q.a22 (d q))
  let H := fun q => Q.solutionHessian (d q)
  obtain ⟨hf2,Cf,hfH⟩ := costaGTQuarter_pair_CnHolder (n+1) K.alpha CF CA
    (fun q => Q.source (d q)) (fun q => (Q.a11 (d q),Q.a12 (d q),Q.a22 (d q))) hs hA hsH hAH
  obtain ⟨hH,CH,hHH⟩ := costaGTQuarter_actualHessian_CnHolder_of_height n K Q C3 hf hthird
  let F' := fun z => costaGTTangentialBulkFromJets ((4:ℝ) • (fderivWithin ℝ f S z) (1,0),H z)
  have hF'0 := costaGTQuarter_differentiatedBulk_CnHolder_of_jets n K.alpha Cf CH K.alpha_pos
    K.alpha_lt_one.le f H hf2 hfH hH hHH
  obtain ⟨hF',C',hF'H⟩ := hF'0
  have heqI : Set.EqOn F F' (interior S) := by
    intro z hz
    let y := d z
    have hd0 := hdiff z hz
    have hs0 := hd0 Q.source (by simp)
    have h110 := hd0 Q.a11 (by simp)
    have h120 := hd0 Q.a12 (by simp)
    have h220 := hd0 Q.a22 (by simp)
    let T := (fderiv ℝ Q.source y).prod ((fderiv ℝ Q.a11 y).prod
      ((fderiv ℝ Q.a12 y).prod (fderiv ℝ Q.a22 y)))
    have hT : HasFDerivAt (fun x => (Q.source x,Q.a11 x,Q.a12 x,Q.a22 x)) T y :=
      hs0.hasFDerivAt.prodMk (h110.hasFDerivAt.prodMk (h120.hasFDerivAt.prodMk h220.hasFDerivAt))
    let L : CostaGTPlane →L[ℝ] CostaGTPlane := (1/4:ℝ) • ContinuousLinearMap.id ℝ CostaGTPlane
    have hd : HasFDerivAt d L z := by
      change HasFDerivAt (fun x : CostaGTPlane => (1/4:ℝ) • x) L z
      exact L.hasFDerivAt
    have hcomp : HasFDerivAt f (T.comp L) z := hT.comp z hd
    have hder : fderivWithin ℝ f S z = T.comp L :=
      hcomp.hasFDerivWithinAt.fderivWithin (costaGTQuarter_uniqueDiffOn z (interior_subset hz))
    rw [hinter z hz]
    change _ = costaGTTangentialBulkFromJets ((4:ℝ) • (fderivWithin ℝ f S z) (1,0),H z)
    rw [hder]
    simp [costaGTTangentialBulkFromJets,T,L,H,y,d,ContinuousLinearMap.prod_apply]
  have hclosure : closure (interior S) = S := by
    dsimp [S]
    unfold costaGTQuarterHalfSquare
    rw [interior_prod_eq,closure_prod_eq,
      closure_interior_Icc (by norm_num : (-(1/128:ℝ)) ≠ (1/128:ℝ)),
      closure_interior_Icc (by norm_num : (-(1/128:ℝ)) ≠ (0:ℝ))]
  have heq : Set.EqOn F F' S := heqI.of_subset_closure (hF.continuousOn K.alpha_pos)
    hF'.continuousOn interior_subset (by rw [hclosure])
  refine ⟨hF'.congr heq,C',?_⟩
  intro x hx y hy
  rw [iteratedFDerivWithin_congr heq hx n,iteratedFDerivWithin_congr heq hy n]
  exact hF'H x hx y hy


end SteklovLean.Costa
