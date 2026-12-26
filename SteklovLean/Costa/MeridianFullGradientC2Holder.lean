module

public import Mathlib.Analysis.InnerProductSpace.NormPow
public import SteklovLean.Costa.BoundaryChartContDiffThree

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

/-- A C³,α scalar has a full C²,α within-gradient on the closed quarter
square, with the exact tensor currying identity. -/
theorem costaGTQuarter_fullGradient_C2Holder
    (α C : ℝ≥0) (f : CostaGTPlane → ℝ)
    (hf : ContDiffOn ℝ 3 f costaGTQuarterHalfSquare)
    (hthird : HolderOnWith C α (iteratedFDerivWithin ℝ 3 f costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare) :
    let G := fderivWithin ℝ f costaGTQuarterHalfSquare
    ContDiffOn ℝ 2 G costaGTQuarterHalfSquare ∧
    (∀ z ∈ costaGTQuarterHalfSquare,
      iteratedFDerivWithin ℝ 2 G costaGTQuarterHalfSquare z =
        (continuousMultilinearCurryRightEquiv' ℝ 2 CostaGTPlane ℝ)
          (iteratedFDerivWithin ℝ 3 f costaGTQuarterHalfSquare z)) ∧
    ∃ A : ℝ≥0, HolderOnWith A α (iteratedFDerivWithin ℝ 2 G costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  intro G
  have hu := costaGTQuarter_uniqueDiffOn
  have hG : ContDiffOn ℝ 2 G costaGTQuarterHalfSquare := by
    intro z hz
    exact (hf z hz).fderivWithin_right hu (by norm_num) hz
  let L := (continuousMultilinearCurryRightEquiv' ℝ 2 CostaGTPlane ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have heq (z : CostaGTPlane) (hz : z ∈ costaGTQuarterHalfSquare) :
      iteratedFDerivWithin ℝ 2 G costaGTQuarterHalfSquare z =
        L (iteratedFDerivWithin ℝ 3 f costaGTQuarterHalfSquare z) := by
    have hh := iteratedFDerivWithin_succ_eq_comp_right (n := 2) (f := f) hu hz
    change iteratedFDerivWithin ℝ 3 f costaGTQuarterHalfSquare z =
      (continuousMultilinearCurryRightEquiv' ℝ 2 CostaGTPlane ℝ).symm
        (iteratedFDerivWithin ℝ 2 G costaGTQuarterHalfSquare z) at hh
    rw [hh]
    simp [L]
  have hLip : LipschitzOnWith ‖L‖₊ L Set.univ := L.lipschitzWith.lipschitzOnWith
  have hLH := hLip.holderOnWith.comp hthird (by intro z hz; trivial)
  refine ⟨hG,heq,‖L‖₊*C,?_⟩
  intro x hx y hy
  rw [heq x hx,heq y hy]
  simpa [L,Function.comp_def] using hLH x hx y hy

/-- The true original gradient pulled back to the quarter square has a
C²,α within-jet. The factor four is forced by the chart dilation. -/
theorem costaGTQuarter_originalGradient_C2Holder
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K) (C : ℝ≥0)
    (hf : ContDiffOn ℝ 3 (fun q => P.solution (costaGTSpatialDilation (1/4) q))
      costaGTQuarterHalfSquare)
    (hthird : HolderOnWith C K.alpha
      (iteratedFDerivWithin ℝ 3 (fun q => P.solution (costaGTSpatialDilation (1/4) q))
        costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) :
    let G := fun q => P.solutionGradient (costaGTSpatialDilation (1/4) q)
    ContDiffOn ℝ 2 G costaGTQuarterHalfSquare ∧
    ∃ A : ℝ≥0, HolderOnWith A K.alpha (iteratedFDerivWithin ℝ 2 G costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  intro G
  let f := fun q => P.solution (costaGTSpatialDilation (1/4) q)
  let D := fderivWithin ℝ f costaGTQuarterHalfSquare
  have hu := costaGTQuarter_uniqueDiffOn
  have hdata := costaGTQuarter_fullGradient_C2Holder K.alpha C f hf hthird
  obtain ⟨hD,hDeq,A,hDA⟩ := hdata
  have heq : Set.EqOn G (fun q => (4:ℝ) • D q) costaGTQuarterHalfSquare := by
    intro q hq
    have hh := costaGTQuarter_compWithinDerivative P.solution P.solutionGradient
      (costaGTFlatObliqueProblem_solution_hasFDerivWithinAt K P) q hq
    have hDq := hh.fderivWithin (hu q hq)
    change D q = (1/4:ℝ) • G q at hDq
    change G q = (4:ℝ) • D q
    rw [hDq,smul_smul]
    norm_num
  have hG : ContDiffOn ℝ 2 G costaGTQuarterHalfSquare := (hD.const_smul (4:ℝ)).congr heq
  have h2 (q : CostaGTPlane) (hq : q ∈ costaGTQuarterHalfSquare) :
      iteratedFDerivWithin ℝ 2 G costaGTQuarterHalfSquare q =
        (4:ℝ) • iteratedFDerivWithin ℝ 2 D costaGTQuarterHalfSquare q := by
    calc
      iteratedFDerivWithin ℝ 2 G costaGTQuarterHalfSquare q =
          iteratedFDerivWithin ℝ 2 (fun z => (4:ℝ) • D z) costaGTQuarterHalfSquare q :=
        iteratedFDerivWithin_congr heq hq 2
      _ = (4:ℝ) • iteratedFDerivWithin ℝ 2 D costaGTQuarterHalfSquare q :=
        iteratedFDerivWithin_const_smul_apply (𝕜 := ℝ) (i := 2) (a := (4:ℝ))
          (f := D) (s := costaGTQuarterHalfSquare) (x := q) (hD q hq) hu hq
  let L : (CostaGTPlane [×2]→L[ℝ] (CostaGTPlane →L[ℝ] ℝ)) →L[ℝ]
      (CostaGTPlane [×2]→L[ℝ] (CostaGTPlane →L[ℝ] ℝ)) :=
    (4:ℝ) • ContinuousLinearMap.id ℝ _
  have hLip : LipschitzOnWith ‖L‖₊ L Set.univ := L.lipschitzWith.lipschitzOnWith
  have hLH := hLip.holderOnWith.comp hDA (by intro z hz; trivial)
  refine ⟨hG,‖L‖₊*A,?_⟩
  intro x hx y hy
  rw [h2 x hx,h2 y hy]
  simpa [L,Function.comp_def] using hLH x hx y hy

end SteklovLean.Costa
