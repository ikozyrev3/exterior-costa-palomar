module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import SteklovLean.Costa.ActualGTBoundaryPullback
public import SteklovLean.Costa.BoundaryDifferenceQuarterRescale
public import SteklovLean.Costa.FlowHeightFlatHolder

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 30000
set_option maxSynthPendingDepth 8


/-- The source of the assembled twice-rescaled problem retains the
C¹,α jet, with the exact derivative factor 1/4096. -/
theorem costaGTQuarter_twiceRescaledSource_C1Holder
    (α C : ℝ≥0) (F : CostaGTPlane → ℝ)
    (hF : ContDiffOn ℝ 1 F costaGTQuarterHalfSquare)
    (hFH : HolderOnWith C α (fderivWithin ℝ F costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare) :
    let G := fun z => (1/1024:ℝ) * F (costaGTSpatialDilation (1/4) z)
    ContDiffOn ℝ 1 G costaGTOuterHalfSquare ∧
    (∀ z ∈ costaGTOuterHalfSquare, fderivWithin ℝ G costaGTOuterHalfSquare z =
      (1/4096:ℝ) • fderivWithin ℝ F costaGTQuarterHalfSquare (costaGTSpatialDilation (1/4) z)) ∧
    ∃ A : ℝ≥0, HolderOnWith A α (fderivWithin ℝ G costaGTOuterHalfSquare)
      costaGTOuterHalfSquare := by
  intro G
  let S := costaGTOuterHalfSquare
  let T := costaGTQuarterHalfSquare
  let d := costaGTSpatialDilation (1/4)
  let L : CostaGTPlane →L[ℝ] CostaGTPlane := (1/4:ℝ) • ContinuousLinearMap.id ℝ CostaGTPlane
  have hmap : MapsTo d S T := costaGTQuarterDilation_outer_to_quarter
  have hdEq : d = L := by funext z; simp [d,L,costaGTSpatialDilation]
  have hdcont : ContDiffOn ℝ 1 d S := by rw [hdEq]; exact L.contDiff.contDiffOn
  have hG : ContDiffOn ℝ 1 G S := by
    change ContDiffOn ℝ 1 (fun z => (1/1024:ℝ) * F (d z)) S
    exact contDiffOn_const.mul (hF.comp hdcont hmap)
  have hder (z : CostaGTPlane) (hz : z ∈ S) :
      fderivWithin ℝ G S z = (1/4096:ℝ) • fderivWithin ℝ F T (d z) := by
    have hFd : HasFDerivWithinAt F (fderivWithin ℝ F T (d z)) T (d z) :=
      ((hF (d z) (hmap hz)).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
    have hd : HasFDerivWithinAt d L S z := by rw [hdEq]; exact L.hasFDerivAt.hasFDerivWithinAt
    have hh := (hFd.comp z hd hmap).const_mul (1/1024:ℝ)
    have he : (1/1024:ℝ) • (fderivWithin ℝ F T (d z)).comp L =
        (1/4096:ℝ) • fderivWithin ℝ F T (d z) := by
      apply ContinuousLinearMap.ext
      intro v
      simp [L,smul_eq_mul]
      ring
    change HasFDerivWithinAt G _ S z at hh
    rw [he] at hh
    exact hh.fderivWithin (costaGTOuterHalfSquare_uniqueDiffOn z hz)
  have hdist (x y : CostaGTPlane) : dist (d x) (d y) ≤ dist x y := by
    change dist ((1/4:ℝ) • x) ((1/4:ℝ) • y) ≤ _
    rw [dist_smul₀]
    norm_num
    nlinarith [dist_nonneg (x := x) (y := y)]
  have hpre := costaHolderOnWith_of_dist_bound S α (C:ℝ)
    (fun z => fderivWithin ℝ F T (d z)) (by
      intro x hx y hy
      have hp := Real.rpow_le_rpow dist_nonneg (hdist x y) α.coe_nonneg
      exact (hFH.dist_le (hmap hx) (hmap hy)).trans (mul_le_mul_of_nonneg_left hp C.coe_nonneg))
  let V : (CostaGTPlane →L[ℝ] ℝ) →L[ℝ] (CostaGTPlane →L[ℝ] ℝ) :=
    (1/4096:ℝ) • ContinuousLinearMap.id ℝ (CostaGTPlane →L[ℝ] ℝ)
  have hV : LipschitzOnWith ‖V‖₊ V Set.univ := V.lipschitzWith.lipschitzOnWith
  have hVH := hV.holderOnWith.comp hpre (by intro z hz; trivial)
  refine ⟨hG,hder,‖V‖₊*C,?_⟩
  intro x hx y hy
  rw [hder x hx,hder y hy]
  simpa [V,Function.comp_def] using hVH x hx y hy

end SteklovLean.Costa
