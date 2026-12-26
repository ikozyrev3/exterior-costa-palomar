module

public import SteklovLean.Costa.MeridianFiveScaledEquation

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 50000
set_option maxSynthPendingDepth 8

/-- The tangential derivative after m+2 dilations reads the m-times scaled differentiated solution. -/
theorem costaGTQuarter_iterated_originalHeight_tangential_CnHolder (m : ℕ)
    (n : ℕ)
    (K K' : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (R : CostaGTFlatObliqueProblem K') (v : CostaGTPlane → ℝ)
    (hread : ∀ z ∈ costaGTQuarterHalfSquare,
      v z = (1/4:ℝ) * P.solutionGradient (costaGTSpatialDilation (1/4) z) (1,0))
    (hR : R.solution = fun z => v (costaGTSpatialDilation (1/4) z))
    (C : ℝ≥0)
    (hR3 : ContDiffOn ℝ n (fun q => R.solution ((costaGTSpatialDilation (1/4))^[m] q)) costaGTQuarterHalfSquare)
    (hR3H : HolderOnWith C K'.alpha
      (iteratedFDerivWithin ℝ n (fun q => R.solution ((costaGTSpatialDilation (1/4))^[m] q))
        costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) :
    let d := costaGTSpatialDilation (1/4)
    let f := fun z => P.solution (d (d (d^[m] z)))
    let g := fun z => fderivWithin ℝ f costaGTQuarterHalfSquare z (1,0)
    (∀ z ∈ costaGTQuarterHalfSquare, g z = ((1/4:ℝ)^(m+1)) * R.solution (d^[m] z)) ∧
    ContDiffOn ℝ n g costaGTQuarterHalfSquare ∧
    ∃ C' : ℝ≥0, HolderOnWith C' K'.alpha (iteratedFDerivWithin ℝ n g costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  intro d f g
  let S := costaGTQuarterHalfSquare
  let L : CostaGTPlane →L[ℝ] CostaGTPlane := ((1/4:ℝ)^(m+2)) • ContinuousLinearMap.id ℝ CostaGTPlane
  have hL : (fun z => d (d (d^[m] z))) = L := by
    funext z
    dsimp [d]
    rw [costaGTQuarter_iterate_apply]
    simp [L,costaGTSpatialDilation,smul_smul,pow_succ']
  have hsub : S ⊆ costaGTOuterHalfSquare := costaGTQuarterHalfSquare_subset_inner.trans
    (fun z hz => (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1)
  have hmap : MapsTo (fun z => d (d (d^[m] z))) S costaGTOuterHalfSquare := by
    intro z hz
    exact hsub (costaGTQuarter_iterate_maps 2 (costaGTQuarter_iterate_maps m hz))
  have heq (z : CostaGTPlane) (hz : z ∈ S) : g z = ((1/4:ℝ)^(m+1)) * R.solution (d^[m] z) := by
    have h4 : d (d^[m] z) ∈ S := costaGTQuarter_iterate_maps 1 (costaGTQuarter_iterate_maps m hz)
    have hd : HasFDerivWithinAt (fun z => d (d (d^[m] z))) L S z := by
      rw [hL]
      exact L.hasFDerivAt.hasFDerivWithinAt
    have hP := costaGTFlatObliqueProblem_solution_hasFDerivWithinAt K P (d (d (d^[m] z))) (hmap hz)
    have hh := hP.comp z hd hmap
    have he : (P.solutionGradient (d (d (d^[m] z)))).comp L =
        ((1/4:ℝ)^(m+2)) • P.solutionGradient (d (d (d^[m] z))) := by
      apply ContinuousLinearMap.ext
      intro w
      simp [L]
    change HasFDerivWithinAt f _ S z at hh
    rw [he] at hh
    change (fderivWithin ℝ f S z) (1,0) = _
    rw [hh.fderivWithin (costaGTQuarter_uniqueDiffOn z hz), hR]
    change (((1/4:ℝ)^(m+2)) • P.solutionGradient (d (d (d^[m] z)))) (1,0) = ((1/4:ℝ)^(m+1)) * v (d (d^[m] z))
    rw [hread (d (d^[m] z)) h4]
    simp only [smul_apply,smul_eq_mul]
    rw [pow_succ]
    ring
  let E : (CostaGTPlane [×n]→L[ℝ] ℝ) →L[ℝ] (CostaGTPlane [×n]→L[ℝ] ℝ) :=
    ((1/4:ℝ)^(m+1)) • ContinuousLinearMap.id ℝ (CostaGTPlane [×n]→L[ℝ] ℝ)
  have hLip : LipschitzOnWith ‖E‖₊ E Set.univ := E.lipschitzWith.lipschitzOnWith
  have hH := hLip.holderOnWith.comp hR3H (by intro z hz; trivial)
  have hregular : ContDiffOn ℝ n (fun z => ((1/4:ℝ)^(m+1)) * R.solution (d^[m] z)) S := by
    simpa only [smul_eq_mul] using hR3.const_smul ((1/4:ℝ)^(m+1))
  refine ⟨heq,hregular.congr heq,‖E‖₊*C,?_⟩
  intro x hx y hy
  rw [iteratedFDerivWithin_congr heq hx n,iteratedFDerivWithin_congr heq hy n]
  change edist (iteratedFDerivWithin ℝ n (((1/4:ℝ)^(m+1)) • (fun z => R.solution (d^[m] z))) S x)
    (iteratedFDerivWithin ℝ n (((1/4:ℝ)^(m+1)) • (fun z => R.solution (d^[m] z))) S y) ≤ _
  rw [iteratedFDerivWithin_const_smul_apply (a := ((1/4:ℝ)^(m+1))) (hR3 x hx) costaGTQuarter_uniqueDiffOn hx,
    iteratedFDerivWithin_const_smul_apply (a := ((1/4:ℝ)^(m+1))) (hR3 y hy) costaGTQuarter_uniqueDiffOn hy]
  simpa [E,Function.comp_def,smul_eq_mul] using hH x hx y hy


end SteklovLean.Costa
