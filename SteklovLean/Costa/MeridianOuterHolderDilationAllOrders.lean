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

/-- Quarter dilation carries a genuine finite-order Hölder within-jet from
 the closed quarter chart to the closed outer half-square. -/
theorem costaGTOuter_dilation_CnHolder
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (n : ℕ) (α C : ℝ≥0) (f : CostaGTPlane → Y)
    (hf : ContDiffOn ℝ n f costaGTQuarterHalfSquare)
    (hH : HolderOnWith C α (iteratedFDerivWithin ℝ n f costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare) :
    let d := costaGTSpatialDilation (1/4)
    ContDiffOn ℝ n (f ∘ d) costaGTOuterHalfSquare ∧
    ∃ A : ℝ≥0, HolderOnWith A α
      (iteratedFDerivWithin ℝ n (f ∘ d) costaGTOuterHalfSquare) costaGTOuterHalfSquare := by
  intro d
  let S := costaGTOuterHalfSquare
  let T := costaGTQuarterHalfSquare
  let E : CostaGTPlane ≃L[ℝ] CostaGTPlane := ContinuousLinearEquiv.smulLeft (Units.mk0 (1/4:ℝ) (by norm_num))
  let L : CostaGTPlane →L[ℝ] CostaGTPlane := E.toContinuousLinearMap
  have hd : d = L := by funext z; simp [d,L,E,costaGTSpatialDilation]
  have hmap : MapsTo d S T := costaGTQuarterDilation_outer_to_quarter
  have hpre : UniqueDiffOn ℝ (L ⁻¹' T) := E.uniqueDiffOn_preimage_iff.2 costaGTQuarter_uniqueDiffOn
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
    have he := L.iteratedFDerivWithin_comp_right hf costaGTQuarter_uniqueDiffOn hpre
      (by simpa only [← hd] using hmap hz) (i := n) (by simp)
    have hs := iteratedFDerivWithin_subset hSpre costaGTOuterHalfSquare_uniqueDiffOn hpre hcomp hz
    rw [← hd] at he hs
    exact hs.trans he
  refine ⟨hcompS,‖M‖₊*C,?_⟩
  intro x hx y hy
  rw [heq x hx,heq y hy]
  simpa [M,Function.comp_def] using hh x hx y hy

end SteklovLean.Costa
