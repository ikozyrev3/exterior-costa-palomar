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

/-- Finite-order Hölder within-jets restrict to the actual boundary interval,
including both endpoints, with the chart's quarter scaling. -/
theorem costaGTQuarter_boundaryTrace_CnHolder
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (n : ℕ) (α C : ℝ≥0) (f : CostaGTPlane → Y)
    (hf : ContDiffOn ℝ n f costaGTQuarterHalfSquare)
    (hH : HolderOnWith C α (iteratedFDerivWithin ℝ n f costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare) :
    let I := Icc (-(1/32:ℝ)) (1/32)
    let g := fun x : ℝ => f (((1/4:ℝ)*x),0)
    ContDiffOn ℝ n g I ∧
    ∃ A : ℝ≥0, HolderOnWith A α (iteratedFDerivWithin ℝ n g I) I := by
  intro I g
  let S := costaGTQuarterHalfSquare
  let L : ℝ →L[ℝ] CostaGTPlane := ((1/4:ℝ) • ContinuousLinearMap.id ℝ ℝ).prod 0
  have hL (x : ℝ) : L x = (((1/4:ℝ)*x),0) := by simp [L,smul_eq_mul]
  have hpre : L ⁻¹' S = I := by
    ext x
    change L x ∈ costaGTQuarterHalfSquare ↔ x ∈ Icc (-(1/32:ℝ)) (1/32)
    rw [hL]
    simp only [costaGTQuarterHalfSquare,mem_prod,mem_Icc]
    constructor
    · rintro ⟨⟨ha,hb⟩,_⟩
      exact ⟨by linarith,by linarith⟩
    · rintro ⟨ha,hb⟩
      exact ⟨⟨by linarith,by linarith⟩,by norm_num⟩
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by norm_num)
  have hpreU : UniqueDiffOn ℝ (L ⁻¹' S) := by rw [hpre]; exact hu
  have hmap : MapsTo L I S := by
    intro x hx
    change x ∈ L ⁻¹' S
    rw [hpre]
    exact hx
  have hreg : ContDiffOn ℝ n g I := by
    have hh := hf.comp L.contDiff.contDiffOn hmap
    simpa [g,hL,Function.comp_def] using hh
  let M := ContinuousMultilinearMap.compContinuousLinearMapL (F := Y) (fun _ : Fin n => L)
  have hdist (x y : ℝ) : dist (L x) (L y) ≤ dist x y := by
    have h : dist ((1/4:ℝ) • x) ((1/4:ℝ) • y) ≤ dist x y := by
      rw [dist_smul₀]
      norm_num
      nlinarith [dist_nonneg (x := x) (y := y)]
    simpa [hL,Prod.dist_eq,smul_eq_mul] using h
  have hp : HolderOnWith C α (fun x => iteratedFDerivWithin ℝ n f S (L x)) I := by
    have hh := costaHolderOnWith_of_dist_bound I α (C:ℝ)
      (fun x => iteratedFDerivWithin ℝ n f S (L x)) (by
        intro x hx y hy
        have hp := Real.rpow_le_rpow dist_nonneg (hdist x y) α.coe_nonneg
        exact (hH.dist_le (hmap hx) (hmap hy)).trans (mul_le_mul_of_nonneg_left hp C.coe_nonneg))
    simpa using hh
  have hM : LipschitzOnWith ‖M‖₊ M Set.univ := M.lipschitzWith.lipschitzOnWith
  have hh := hM.holderOnWith.comp hp (by intro z hz; trivial)
  have heq (x : ℝ) (hx : x ∈ I) :
      iteratedFDerivWithin ℝ n g I x = M (iteratedFDerivWithin ℝ n f S (L x)) := by
    have ht := L.iteratedFDerivWithin_comp_right hf costaGTQuarter_uniqueDiffOn hpreU (hmap hx) (i := n) (by simp)
    rw [hpre] at ht
    simpa [g,hL,M,S,Function.comp_def] using ht
  refine ⟨hreg,‖M‖₊*C,?_⟩
  intro x hx y hy
  rw [heq x hx,heq y hy]
  simpa [M,Function.comp_def] using hh x hx y hy


end SteklovLean.Costa
