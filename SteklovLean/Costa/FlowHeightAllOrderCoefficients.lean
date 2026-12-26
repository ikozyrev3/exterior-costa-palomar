module

public import SteklovLean.Costa.FlowHeightCoefficients
public import SteklovLean.Costa.FlowHeightLinearizedSource

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal RealInnerProductSpace
set_option maxHeartbeats 1500000
local notation "Grad" => (ℂ →L[ℝ] ℝ)
local notation "Hess" => (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
local notation "Jet" => ((ℂ × ℝ) × Grad × Hess)
local instance localInstance_084bb927_1 : NormedAddCommGroup Grad := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_084bb927_2 : NormedSpace ℝ Grad := ContinuousLinearMap.toNormedSpace
local instance localInstance_084bb927_3 : NormedAddCommGroup Hess := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_084bb927_4 : NormedSpace ℝ Hess := ContinuousLinearMap.toNormedSpace

theorem costaHeightCoefficients_regular_order (n : ℕ) (K : ℂ × ℝ → Space) (u : ℂ → ℝ) (x : ℂ)
    (hk : ContDiffAt ℝ ∞ K (x,u x)) (hu : ContDiffAt ℝ (n+1) u x) :
    ContDiffAt ℝ n (costaHeightCoefficients K u) x := by
  have hA := (hk.fderiv_right (m := n) (by simp)).comp (f := fun y => (y,u y)) x
    (contDiffAt_id.prodMk (hu.of_le (by simp)))
  have ht (v : ℂ) : ContDiffAt ℝ n
      (fun y => fderiv ℝ K (y,u y) (flowJetTangent (fderiv ℝ u y) v)) x :=
    hA.clm_apply (contDiffAt_const.prodMk
      ((hu.fderiv_right (m := n) (by simp)).clm_apply contDiffAt_const))
  exact ((ht I).inner ℝ (ht I)).prodMk
    (((ht 1).inner ℝ (ht I)).neg.prodMk ((ht 1).inner ℝ (ht 1)))

theorem costaHeightLinearizedSource_regular_order (n : ℕ) (K : ℂ × ℝ → Space) (u : ℂ → ℝ)
    (x v : ℂ) (hk : ContDiffAt ℝ ∞ K (x,u x))
    (hi : Function.Injective (fderiv ℝ K (x,u x))) (hu : ContDiffAt ℝ (n+2) u x) :
    ContDiffAt ℝ n (costaHeightLinearizedSource K u v) x := by
  let J : ℂ → Jet := fun y => ((y,u y),fderiv ℝ u y,fderiv ℝ (fderiv ℝ u) y)
  let W : ℂ → Jet := fun y => ((v,fderiv ℝ u y v),fderiv ℝ (fderiv ℝ u) y v,0)
  have h1 : ContDiffAt ℝ n u x := hu.of_le (by simp)
  have h2 : ContDiffAt ℝ n (fderiv ℝ u) x :=
    (hu.fderiv_right (m := n+1) (by push_cast; simp [add_assoc, show (2:ℕ∞ω) = 1+1 by norm_num])).of_le (by simp)
  have h3 : ContDiffAt ℝ n (fderiv ℝ (fderiv ℝ u)) x :=
    (hu.fderiv_right (m := n+1) (by push_cast; simp [add_assoc, show (2:ℕ∞ω) = 1+1 by norm_num])).fderiv_right (m := n) (by simp)
  have hJ : ContDiffAt ℝ n J x := (contDiffAt_id.prodMk h1).prodMk (h2.prodMk h3)
  have hW : ContDiffAt ℝ n W x :=
    (contDiffAt_const.prodMk (h2.clm_apply contDiffAt_const)).prodMk
      ((h3.clm_apply contDiffAt_const).prodMk contDiffAt_const)
  have hD : ContDiffAt ℝ n (fderiv ℝ (costaHeightJetOperator K)) (J x) :=
    ((costaHeight_smooth K x (u x) (fderiv ℝ u x) (fderiv ℝ (fderiv ℝ u) x) hk hi).fderiv_right
      (m := n) (by simp))
  exact ((hD.comp x hJ).clm_apply hW).neg


end SteklovLean.Costa
