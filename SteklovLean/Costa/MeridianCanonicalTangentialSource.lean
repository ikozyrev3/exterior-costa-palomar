module

public import SteklovLean.Costa.MeridianDifferentiatedBulkAllOrders

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 30000
set_option maxSynthPendingDepth 8

/-- Interior differentiability of an original field follows from C¹ regularity
of its quarter-scaled field on the closed chart. -/
theorem costaGTQuarter_differentiableAt_of_scaled
    (f : CostaGTPlane → ℝ)
    (hf : ContDiffOn ℝ 1 (fun q => f (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (z : CostaGTPlane) (hz : z ∈ interior costaGTQuarterHalfSquare) :
    DifferentiableAt ℝ f (costaGTSpatialDilation (1/4) z) := by
  let d := costaGTSpatialDilation (1/4)
  have hz' : ContDiffAt ℝ 1 (fun q => f (d q)) z :=
    (hf z (interior_subset hz)).contDiffAt (mem_of_superset (isOpen_interior.mem_nhds hz) interior_subset)
  have heq : (fun q : CostaGTPlane => f (d ((4:ℝ) • q))) = f := by
    funext q
    simp [d,costaGTSpatialDilation,smul_smul]
  have hpoint : (4:ℝ) • d z = z := by simp [d,costaGTSpatialDilation,smul_smul]
  have hcomp : ContDiffAt ℝ 1 (fun q => f (d ((4:ℝ) • q))) (d z) := by
    have hh : ContDiffAt ℝ 1 (fun q => f (d q)) ((4:ℝ) • d z) := by rw [hpoint]; exact hz'
    exact hh.comp (d z) ((contDiffAt_id : ContDiffAt ℝ 1 (fun q : CostaGTPlane => q) (d z)).const_smul (4:ℝ))
  rw [heq] at hcomp
  exact hcomp.differentiableAt (by norm_num)

/-- The canonical differentiated source is constructed from the actual
within-jets and Hessian, with its exact interior equation and all finite
Hölder jets derived rather than assumed. -/
theorem costaGTQuarter_canonicalTangentialSource_CnHolder
    (n : ℕ) (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (CH CA CS : ℝ≥0)
    (hf : ContDiffOn ℝ (n+2) (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hH : HolderOnWith CH K.alpha (iteratedFDerivWithin ℝ (n+2)
      (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hA : ContDiffOn ℝ (n+1) (fun q => (P.a11 (costaGTSpatialDilation (1/4) q),
      P.a12 (costaGTSpatialDilation (1/4) q),P.a22 (costaGTSpatialDilation (1/4) q))) costaGTQuarterHalfSquare)
    (hAH : HolderOnWith CA K.alpha (iteratedFDerivWithin ℝ (n+1)
      (fun q => (P.a11 (costaGTSpatialDilation (1/4) q),P.a12 (costaGTSpatialDilation (1/4) q),
        P.a22 (costaGTSpatialDilation (1/4) q))) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hs : ContDiffOn ℝ (n+1) (fun q => P.source (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hsH : HolderOnWith CS K.alpha (iteratedFDerivWithin ℝ (n+1)
      (fun q => P.source (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) :
    let d := costaGTSpatialDilation (1/4)
    let f := fun q => (P.source (d q),P.a11 (d q),P.a12 (d q),P.a22 (d q))
    let F := fun z => costaGTTangentialBulkFromJets
      ((4:ℝ) • (fderivWithin ℝ f costaGTQuarterHalfSquare z) (1,0),P.solutionHessian (d z))
    ContDiffOn ℝ n F costaGTQuarterHalfSquare ∧
    (∃ M : ℝ≥0, HolderOnWith M K.alpha (iteratedFDerivWithin ℝ n F costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) ∧
    (∀ z ∈ interior costaGTQuarterHalfSquare,
      let y := d z
      F z = fderiv ℝ P.source y (1,0) -
        fderiv ℝ P.a11 y (1,0) * P.solutionHessian y ![(1,0),(1,0)] -
        fderiv ℝ P.a12 y (1,0) * (P.solutionHessian y ![(1,0),(0,1)] +
          P.solutionHessian y ![(0,1),(1,0)]) -
        fderiv ℝ P.a22 y (1,0) * P.solutionHessian y ![(0,1),(0,1)]) ∧
    (∀ z ∈ interior costaGTQuarterHalfSquare, ∀ q ∈ [P.source,P.a11,P.a12,P.a22],
      DifferentiableAt ℝ q (d z)) := by
  intro d f F
  let S := costaGTQuarterHalfSquare
  let H := fun q => P.solutionHessian (d q)
  obtain ⟨hfN,Cf,hfH⟩ := costaGTQuarter_pair_CnHolder (n+1) K.alpha CS CA
    (fun q => P.source (d q)) (fun q => (P.a11 (d q),P.a12 (d q),P.a22 (d q))) hs hA hsH hAH
  obtain ⟨hHn,Ch,hHh⟩ := costaGTQuarter_actualHessian_CnHolder_of_height n K P CH hf hH
  have hF := costaGTQuarter_differentiatedBulk_CnHolder_of_jets n K.alpha Cf Ch K.alpha_pos
    K.alpha_lt_one.le f H hfN hfH hHn hHh
  obtain ⟨hreg,M,hholder⟩ := hF
  have hD (z : CostaGTPlane) (hz : z ∈ interior S) (q : CostaGTPlane → ℝ)
      (hq : q ∈ [P.source,P.a11,P.a12,P.a22]) : DifferentiableAt ℝ q (d z) := by
    apply costaGTQuarter_differentiableAt_of_scaled q ?_ z hz
    have h1 : (1 : ℕ∞ω) ≤ n+1 := by push_cast; simp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact hs.of_le h1
    · exact hA.fst.of_le h1
    · exact hA.snd.fst.of_le h1
    · exact hA.snd.snd.of_le h1
  refine ⟨hreg,⟨M,hholder⟩,?_,hD⟩
  intro z hz y
  have hs0 := hD z hz P.source (by simp)
  have h110 := hD z hz P.a11 (by simp)
  have h120 := hD z hz P.a12 (by simp)
  have h220 := hD z hz P.a22 (by simp)
  let T := (fderiv ℝ P.source y).prod ((fderiv ℝ P.a11 y).prod
    ((fderiv ℝ P.a12 y).prod (fderiv ℝ P.a22 y)))
  have hT : HasFDerivAt (fun x => (P.source x,P.a11 x,P.a12 x,P.a22 x)) T y :=
    hs0.hasFDerivAt.prodMk (h110.hasFDerivAt.prodMk (h120.hasFDerivAt.prodMk h220.hasFDerivAt))
  let L : CostaGTPlane →L[ℝ] CostaGTPlane := (1/4:ℝ) • ContinuousLinearMap.id ℝ CostaGTPlane
  have hd : HasFDerivAt d L z := by
    change HasFDerivAt (fun x : CostaGTPlane => (1/4:ℝ) • x) L z
    exact L.hasFDerivAt
  have hcomp : HasFDerivAt f (T.comp L) z := hT.comp z hd
  have hder : fderivWithin ℝ f S z = T.comp L :=
    hcomp.hasFDerivWithinAt.fderivWithin (costaGTQuarter_uniqueDiffOn z (interior_subset hz))
  change costaGTTangentialBulkFromJets ((4:ℝ) • (fderivWithin ℝ f S z) (1,0),H z) = _
  rw [hder]
  simp [costaGTTangentialBulkFromJets,T,L,H,y,d,ContinuousLinearMap.prod_apply]


/-- A continuous source with the exact interior expression is the canonical source on the closed chart. -/
theorem costaGTQuarter_differentiatedBulk_CnHolder_from_canonical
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
 :
    ContDiffOn ℝ n F costaGTQuarterHalfSquare ∧
    ∃ M : ℝ≥0, HolderOnWith M K.alpha
      (iteratedFDerivWithin ℝ n F costaGTQuarterHalfSquare) costaGTQuarterHalfSquare := by
  let S := costaGTQuarterHalfSquare
  let d := costaGTSpatialDilation (1/4)
  let f := fun q => (Q.source (d q),Q.a11 (d q),Q.a12 (d q),Q.a22 (d q))
  let G := fun z => costaGTTangentialBulkFromJets
    ((4:ℝ) • (fderivWithin ℝ f S z) (1,0),Q.solutionHessian (d z))
  obtain ⟨hGreg,⟨CG,hGH⟩,hGinter,_⟩ := costaGTQuarter_canonicalTangentialSource_CnHolder
    n K Q C3 CA CF hf hthird hA hAH hs hsH
  have heqI : Set.EqOn F G (interior S) := by
    intro z hz
    exact (hinter z hz).trans (hGinter z hz).symm
  have hclosure : closure (interior S) = S := by
    dsimp [S]
    unfold costaGTQuarterHalfSquare
    rw [interior_prod_eq,closure_prod_eq,
      closure_interior_Icc (by norm_num : (-(1/128:ℝ)) ≠ (1/128:ℝ)),
      closure_interior_Icc (by norm_num : (-(1/128:ℝ)) ≠ (0:ℝ))]
  have heq : Set.EqOn F G S := heqI.of_subset_closure (hF.continuousOn K.alpha_pos)
    hGreg.continuousOn interior_subset (by rw [hclosure])
  refine ⟨hGreg.congr heq,CG,?_⟩
  intro x hx y hy
  rw [iteratedFDerivWithin_congr heq hx n,iteratedFDerivWithin_congr heq hy n]
  exact hGH x hx y hy


/-- The established first-order source estimate follows from its canonical construction. -/
theorem costaGTQuarter_differentiatedBulk_C1Holder_from_canonical
    (K : CostaGTFlatObliqueControls) (Q : CostaGTFlatObliqueProblem K)
    (C3 CA CF C0 : ℝ≥0) (F : CostaGTPlane → ℝ)
    (hf : ContDiffOn ℝ 3 (fun q => Q.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hthird : HolderOnWith C3 K.alpha
      (iteratedFDerivWithin ℝ 3 (fun q => Q.solution (costaGTSpatialDilation (1/4) q))
        costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hA : ContDiffOn ℝ 2 (fun q => (Q.a11 (costaGTSpatialDilation (1/4) q),
      Q.a12 (costaGTSpatialDilation (1/4) q),Q.a22 (costaGTSpatialDilation (1/4) q))) costaGTQuarterHalfSquare)
    (hAH : HolderOnWith CA K.alpha
      (iteratedFDerivWithin ℝ 2 (fun q => (Q.a11 (costaGTSpatialDilation (1/4) q),
        Q.a12 (costaGTSpatialDilation (1/4) q),Q.a22 (costaGTSpatialDilation (1/4) q)))
        costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hs : ContDiffOn ℝ 2 (fun q => Q.source (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hsH : HolderOnWith CF K.alpha
      (iteratedFDerivWithin ℝ 2 (fun q => Q.source (costaGTSpatialDilation (1/4) q))
        costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hF : HolderOnWith C0 K.alpha F costaGTQuarterHalfSquare)
    (hinter : ∀ z ∈ interior costaGTQuarterHalfSquare,
      let y := costaGTSpatialDilation (1/4) z
      F z = fderiv ℝ Q.source y (1,0) -
        fderiv ℝ Q.a11 y (1,0) * Q.solutionHessian y ![(1,0),(1,0)] -
        fderiv ℝ Q.a12 y (1,0) * (Q.solutionHessian y ![(1,0),(0,1)] +
          Q.solutionHessian y ![(0,1),(1,0)]) -
        fderiv ℝ Q.a22 y (1,0) * Q.solutionHessian y ![(0,1),(0,1)])
 :
    ContDiffOn ℝ 1 F costaGTQuarterHalfSquare ∧
    ∃ M : ℝ≥0, HolderOnWith M K.alpha
      (fderivWithin ℝ F costaGTQuarterHalfSquare) costaGTQuarterHalfSquare := by
  obtain ⟨hFreg,CH,hFH⟩ := costaGTQuarter_differentiatedBulk_CnHolder_from_canonical 1 K Q C3 CA CF C0 F
    hf hthird hA hAH hs hsH hF hinter
  let L := (continuousMultilinearCurryFin1 ℝ CostaGTPlane ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hL : LipschitzOnWith ‖L‖₊ L Set.univ := L.lipschitzWith.lipschitzOnWith
  have hh := hL.holderOnWith.comp hFH (by intro z hz; trivial)
  have heq (z : CostaGTPlane) (hz : z ∈ costaGTQuarterHalfSquare) :
      fderivWithin ℝ F costaGTQuarterHalfSquare z =
        L (iteratedFDerivWithin ℝ 1 F costaGTQuarterHalfSquare z) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [L, continuousMultilinearCurryFin1_apply,
      iteratedFDerivWithin_one_apply (costaGTQuarter_uniqueDiffOn z hz)]
  refine ⟨hFreg,‖L‖₊*CH,?_⟩
  intro x hx y hy
  rw [heq x hx,heq y hy]
  simpa [L,Function.comp_def] using hh x hx y hy


end SteklovLean.Costa
