module

public import SteklovLean.Costa.FlowHeightDifferentiated

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1500000
local instance localInstance_07c141fc_1 : NormedAddCommGroup (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_07c141fc_2 : NormedSpace ℝ (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance localInstance_07c141fc_3 : NormedAddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_07c141fc_4 : NormedSpace ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

theorem costaHeight_directional_hessian (u : ℂ → ℝ) (x v : ℂ) (hu : ContDiffAt ℝ 3 u x) :
    fderiv ℝ (fderiv ℝ (fun y => fderiv ℝ u y v)) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num))
  have h2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) x :=
    (((hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero)
  have hs : ContDiffAt ℝ 2 (fderiv ℝ u) x := hu.fderiv_right (m := 2) (by norm_num)
  have hsym := hs.isSymmSndFDerivAt (by norm_num)
  have hgrad : DifferentiableAt ℝ (fun y => fderiv ℝ u y v) x :=
    h1.clm_apply (differentiableAt_const v)
  have hgrad2 : DifferentiableAt ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ u z v) y) x :=
    (((hs.clm_apply contDiffAt_const).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  apply ContinuousLinearMap.ext
  intro w
  apply ContinuousLinearMap.ext
  intro b
  have hf : (fun y => fderiv ℝ (fun z => fderiv ℝ u z v) y b) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ (fderiv ℝ u) y b v) := by
    filter_upwards [hu.eventually (by norm_num)] with y hy
    rw [fderiv_clm_apply ((hy.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num))
      (differentiableAt_const v)]
    simp
  have hleft := fderiv_clm_apply hgrad2 (differentiableAt_const b)
  have hright := fderiv_clm_apply (h2.clm_apply (differentiableAt_const b)) (differentiableAt_const v)
  have hright' := fderiv_clm_apply h2 (differentiableAt_const b)
  have hslope := congrArg (fun L : ℂ →L[ℝ] ℝ => L w) hf.fderiv_eq
  rw [hleft,hright] at hslope
  simp at hslope
  have hh := congrArg (fun L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => L w v) hright'
  simp at hh
  rw [hh] at hslope
  have hsym2 : (fun y => fderiv ℝ (fderiv ℝ u) y b v) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ (fderiv ℝ u) y v b) := by
    filter_upwards [hu.eventually (by norm_num)] with y hy
    exact (hy.of_le (show (2:ℕ∞ω) ≤ 3 by norm_num)).isSymmSndFDerivAt (by norm_num) b v
  have hswap := congrArg (fun L : ℂ →L[ℝ] ℝ => L w) hsym2.fderiv_eq
  have hright2 := fderiv_clm_apply (h2.clm_apply (differentiableAt_const v)) (differentiableAt_const b)
  have hright2' := fderiv_clm_apply h2 (differentiableAt_const v)
  rw [hright,hright2] at hswap
  simp at hswap
  have hh2 := congrArg (fun L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => L w b) hright2'
  simp at hh2
  rw [hh,hh2] at hswap
  exact hslope.trans (hswap.trans (congrArg (fun L : ℂ →L[ℝ] ℝ => L b) (hsym w v)))

theorem costaHeight_linearized_scalar (K : ℂ × ℝ → Space) (u : ℂ → ℝ)
    (x v : ℂ) (hk : ContDiffAt ℝ ∞ K (x,u x))
    (hi : Function.Injective (fderiv ℝ K (x,u x))) (hu : ContDiffAt ℝ 3 u x)
    (he : ∀ᶠ y in 𝓝 x,
      costaHeightOperator K (y,u y) (fderiv ℝ u y) (fderiv ℝ (fderiv ℝ u) y) = 0) :
    let U := fderiv ℝ (fderiv ℝ u) x
    let w := ((v, fderiv ℝ u x v), U v)
    costaHeightPrincipal (fderiv ℝ K (x,u x)) (fderiv ℝ u x)
      (fderiv ℝ (fderiv ℝ (fun y => fderiv ℝ u y v)) x) +
      fderiv ℝ (costaHeightJetOperator K) ((x,u x),fderiv ℝ u x,U) (w.1,w.2,0) = 0 := by
  intro U w
  rw [costaHeight_directional_hessian u x v hu]
  exact costaHeight_linearized_equation K u x v hk hi hu he


end SteklovLean.Costa
