module

public import SteklovLean.Costa.FlowHeightLinearizedScalar

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1500000

local notation "Grad" => (ℂ →L[ℝ] ℝ)
local notation "Hess" => (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
local instance localInstance_c31a6a7b_1 : NormedAddCommGroup Grad := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_c31a6a7b_2 : NormedSpace ℝ Grad := ContinuousLinearMap.toNormedSpace
local instance localInstance_c31a6a7b_3 : NormedAddCommGroup Hess := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_c31a6a7b_4 : NormedSpace ℝ Hess := ContinuousLinearMap.toNormedSpace

def costaHeightLinearizedSource (K : ℂ × ℝ → Space) (u : ℂ → ℝ) (v : ℂ) (x : ℂ) : ℝ :=
  let U := fderiv ℝ (fderiv ℝ u) x
  (-(fderiv ℝ (costaHeightJetOperator K) ((x,u x),fderiv ℝ u x,U)
    ((v, fderiv ℝ u x v), U v,0)))


theorem costaHeightLinearizedSource_equation (K : ℂ × ℝ → Space) (u : ℂ → ℝ)
    (x v : ℂ) (hk : ContDiffAt ℝ ∞ K (x,u x))
    (hi : Function.Injective (fderiv ℝ K (x,u x))) (hu : ContDiffAt ℝ 3 u x)
    (he : ∀ᶠ y in 𝓝 x,
      costaHeightOperator K (y,u y) (fderiv ℝ u y) (fderiv ℝ (fderiv ℝ u) y) = 0) :
    costaHeightPrincipal (fderiv ℝ K (x,u x)) (fderiv ℝ u x)
      (fderiv ℝ (fderiv ℝ (fun y => fderiv ℝ u y v)) x) =
        costaHeightLinearizedSource K u v x := by
  have h := costaHeight_linearized_scalar K u x v hk hi hu he
  unfold costaHeightLinearizedSource
  linarith


end SteklovLean.Costa
