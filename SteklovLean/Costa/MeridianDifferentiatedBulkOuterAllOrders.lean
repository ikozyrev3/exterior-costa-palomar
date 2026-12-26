module

public import SteklovLean.Costa.MeridianDifferentiatedBulkAllOrders
public import SteklovLean.Costa.MeridianOuterHolderDilationAllOrders

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 30000
set_option maxSynthPendingDepth 8

/-- The exact rescaled source retains every finite Hölder within-jet on
 the outer half-square. -/
theorem costaGTOuter_twiceRescaledSource_CnHolder
    (n : ℕ) (α C : ℝ≥0) (F : CostaGTPlane → ℝ)
    (hF : ContDiffOn ℝ n F costaGTQuarterHalfSquare)
    (hFH : HolderOnWith C α (iteratedFDerivWithin ℝ n F costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare) :
    let G := fun z => (1/1024:ℝ) * F (costaGTSpatialDilation (1/4) z)
    ContDiffOn ℝ n G costaGTOuterHalfSquare ∧
    ∃ A : ℝ≥0, HolderOnWith A α (iteratedFDerivWithin ℝ n G costaGTOuterHalfSquare)
      costaGTOuterHalfSquare := by
  intro G
  let S := costaGTOuterHalfSquare
  let d := costaGTSpatialDilation (1/4)
  obtain ⟨hcomp,C',hcompH⟩ := costaGTOuter_dilation_CnHolder n α C F hF hFH
  let L : (CostaGTPlane [×n]→L[ℝ] ℝ) →L[ℝ] (CostaGTPlane [×n]→L[ℝ] ℝ) :=
    (1/1024:ℝ) • ContinuousLinearMap.id ℝ _
  have hL : LipschitzOnWith ‖L‖₊ L Set.univ := L.lipschitzWith.lipschitzOnWith
  have hh := hL.holderOnWith.comp hcompH (by intro z hz; trivial)
  have hreg : ContDiffOn ℝ n G S := by
    simpa [G,d,Function.comp_def,smul_eq_mul] using hcomp.const_smul (1/1024:ℝ)
  refine ⟨hreg,‖L‖₊*C',?_⟩
  intro x hx y hy
  have heq (z : CostaGTPlane) (hz : z ∈ S) :
      iteratedFDerivWithin ℝ n G S z = L (iteratedFDerivWithin ℝ n (F ∘ d) S z) := by
    change iteratedFDerivWithin ℝ n ((1/1024:ℝ) • (F ∘ d)) S z = _
    rw [iteratedFDerivWithin_const_smul_apply (𝕜 := ℝ) (i := n) (a := (1/1024:ℝ))
      (f := F ∘ d) (s := S) (x := z) (hcomp z hz) costaGTOuterHalfSquare_uniqueDiffOn hz]
    rfl
  rw [heq x hx,heq y hy]
  simpa [L,S,d,Function.comp_def] using hh x hx y hy


/-- The actual differentiated source has the same jet after the exact outer-chart scaling. -/
theorem costaGTOuter_differentiatedBulk_CnHolder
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
    let G := fun z => (1/1024:ℝ) * F (costaGTSpatialDilation (1/4) z)
    ContDiffOn ℝ n G costaGTOuterHalfSquare ∧
    ∃ A : ℝ≥0, HolderOnWith A K.alpha (iteratedFDerivWithin ℝ n G costaGTOuterHalfSquare)
      costaGTOuterHalfSquare := by
  obtain ⟨hreg,C',hholder⟩ := costaGTQuarter_differentiatedBulk_CnHolder n K Q C3 CA CF C0 F
    hf hthird hA hAH hs hsH hF hinter hdiff
  exact costaGTOuter_twiceRescaledSource_CnHolder n K.alpha C' F hreg hholder

end SteklovLean.Costa
