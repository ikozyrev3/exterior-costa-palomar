module

public import Mathlib.Analysis.InnerProductSpace.NormPow
public import SteklovLean.Costa.BoundaryChartContDiffThree

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 30000
set_option maxSynthPendingDepth 8

/-- The tangential derivative of the thrice-scaled original height is
exactly 1/16 of the newly Cⁿ,α scaled differentiated solution. -/
theorem costaGTQuarter_originalHeight_tangential_CnHolder
    (n : ℕ)
    (K K' : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (R : CostaGTFlatObliqueProblem K') (v : CostaGTPlane → ℝ)
    (hread : ∀ z ∈ costaGTQuarterHalfSquare,
      v z = (1/4:ℝ) * P.solutionGradient (costaGTSpatialDilation (1/4) z) (1,0))
    (hR : R.solution = fun z => v (costaGTSpatialDilation (1/4) z))
    (C : ℝ≥0)
    (hR3 : ContDiffOn ℝ n (fun q => R.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hR3H : HolderOnWith C K'.alpha
      (iteratedFDerivWithin ℝ n (fun q => R.solution (costaGTSpatialDilation (1/4) q))
        costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) :
    let d := costaGTSpatialDilation (1/4)
    let f := fun z => P.solution (d (d (d z)))
    let g := fun z => fderivWithin ℝ f costaGTQuarterHalfSquare z (1,0)
    (∀ z ∈ costaGTQuarterHalfSquare, g z = (1/16:ℝ) * R.solution (d z)) ∧
    ContDiffOn ℝ n g costaGTQuarterHalfSquare ∧
    ∃ C' : ℝ≥0, HolderOnWith C' K'.alpha (iteratedFDerivWithin ℝ n g costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  intro d f g
  let S := costaGTQuarterHalfSquare
  let L : CostaGTPlane →L[ℝ] CostaGTPlane := (1/64:ℝ) • ContinuousLinearMap.id ℝ CostaGTPlane
  have hL : (fun z => d (d (d z))) = L := by
    funext z
    simp [d,L,costaGTSpatialDilation,smul_smul]
    norm_num
  have hsub : S ⊆ costaGTOuterHalfSquare := costaGTQuarterHalfSquare_subset_inner.trans
    (fun z hz => (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1)
  have hmap : MapsTo (fun z => d (d (d z))) S costaGTOuterHalfSquare := by
    intro z hz
    have h1 : d z ∈ S := costaGTQuarterDilation_outer_to_quarter (hsub hz)
    have h2 : d (d z) ∈ S := costaGTQuarterDilation_outer_to_quarter (hsub h1)
    exact hsub (costaGTQuarterDilation_outer_to_quarter (hsub h2))
  have heq (z : CostaGTPlane) (hz : z ∈ S) : g z = (1/16:ℝ) * R.solution (d z) := by
    have h1 : d z ∈ S := costaGTQuarterDilation_outer_to_quarter (hsub hz)
    have h2 : d (d z) ∈ S := costaGTQuarterDilation_outer_to_quarter (hsub h1)
    have hd : HasFDerivWithinAt (fun z => d (d (d z))) L S z := by
      rw [hL]
      exact L.hasFDerivAt.hasFDerivWithinAt
    have hP := costaGTFlatObliqueProblem_solution_hasFDerivWithinAt K P (d (d (d z))) (hmap hz)
    have hh := hP.comp z hd hmap
    have he : (P.solutionGradient (d (d (d z)))).comp L =
        (1/64:ℝ) • P.solutionGradient (d (d (d z))) := by
      apply ContinuousLinearMap.ext
      intro w
      simp [L]
    change HasFDerivWithinAt f _ S z at hh
    rw [he] at hh
    change (fderivWithin ℝ f S z) (1,0) = _
    rw [hh.fderivWithin (costaGTQuarter_uniqueDiffOn z hz), hR]
    change ((1/64:ℝ) • P.solutionGradient (d (d (d z)))) (1,0) = (1/16:ℝ) * v (d (d z))
    rw [hread (d (d z)) h2]
    simp only [smul_apply,smul_eq_mul]
    ring
  let E : (CostaGTPlane [×n]→L[ℝ] ℝ) →L[ℝ] (CostaGTPlane [×n]→L[ℝ] ℝ) :=
    (1/16:ℝ) • ContinuousLinearMap.id ℝ (CostaGTPlane [×n]→L[ℝ] ℝ)
  have hLip : LipschitzOnWith ‖E‖₊ E Set.univ := E.lipschitzWith.lipschitzOnWith
  have hH := hLip.holderOnWith.comp hR3H (by intro z hz; trivial)
  have hregular : ContDiffOn ℝ n (fun z => (1/16:ℝ) * R.solution (d z)) S := by
    simpa only [smul_eq_mul] using hR3.const_smul (1/16:ℝ)
  refine ⟨heq,hregular.congr heq,‖E‖₊*C,?_⟩
  intro x hx y hy
  rw [iteratedFDerivWithin_congr heq hx n,iteratedFDerivWithin_congr heq hy n]
  change edist (iteratedFDerivWithin ℝ n ((1/16:ℝ) • (fun z => R.solution (d z))) S x)
    (iteratedFDerivWithin ℝ n ((1/16:ℝ) • (fun z => R.solution (d z))) S y) ≤ _
  rw [iteratedFDerivWithin_const_smul_apply (a := (1/16:ℝ)) (hR3 x hx) costaGTQuarter_uniqueDiffOn hx,
    iteratedFDerivWithin_const_smul_apply (a := (1/16:ℝ)) (hR3 y hy) costaGTQuarter_uniqueDiffOn hy]
  simpa [E,Function.comp_def,smul_eq_mul] using hH x hx y hy


/-- The tangential derivative of the thrice-scaled original height is
exactly 1/16 of the newly C³,α scaled differentiated solution. -/
theorem costaGTQuarter_originalHeight_tangential_C3Holder
    (K K' : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (R : CostaGTFlatObliqueProblem K') (v : CostaGTPlane → ℝ)
    (hread : ∀ z ∈ costaGTQuarterHalfSquare,
      v z = (1/4:ℝ) * P.solutionGradient (costaGTSpatialDilation (1/4) z) (1,0))
    (hR : R.solution = fun z => v (costaGTSpatialDilation (1/4) z))
    (C : ℝ≥0)
    (hR3 : ContDiffOn ℝ 3 (fun q => R.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hR3H : HolderOnWith C K'.alpha
      (iteratedFDerivWithin ℝ 3 (fun q => R.solution (costaGTSpatialDilation (1/4) q))
        costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) :
    let d := costaGTSpatialDilation (1/4)
    let f := fun z => P.solution (d (d (d z)))
    let g := fun z => fderivWithin ℝ f costaGTQuarterHalfSquare z (1,0)
    (∀ z ∈ costaGTQuarterHalfSquare, g z = (1/16:ℝ) * R.solution (d z)) ∧
    ContDiffOn ℝ 3 g costaGTQuarterHalfSquare ∧
    ∃ C' : ℝ≥0, HolderOnWith C' K'.alpha (iteratedFDerivWithin ℝ 3 g costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  exact costaGTQuarter_originalHeight_tangential_CnHolder 3 K K' P R v hread hR C hR3 hR3H

end SteklovLean.Costa
