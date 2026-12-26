module

public import SteklovLean.Costa.FlowHeightLinearizedScalar
public import SteklovLean.Costa.FlowLinearCoefficientForcing

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1500000

local notation "Hess" => (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
local instance localInstance_52d6f297_1 : NormedAddCommGroup (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_52d6f297_2 : NormedSpace ℝ (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance localInstance_52d6f297_3 : NormedAddCommGroup Hess := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_52d6f297_4 : NormedSpace ℝ Hess := ContinuousLinearMap.toNormedSpace

def costaLinearDifferentiatedSource (q : ℂ → ℝ × ℝ × ℝ) (F w : ℂ → ℝ) (v x : ℂ) : ℝ :=
  fderiv ℝ F x v - costaLinearPrincipal (fderiv ℝ q x v) (fderiv ℝ (fderiv ℝ w) x)

theorem costaLinear_differentiated_equation (q : ℂ → ℝ × ℝ × ℝ) (F w : ℂ → ℝ)
    (x v : ℂ) (hq : ContDiffAt ℝ 1 q x)
    (hw : ContDiffAt ℝ 3 w x)
    (he : ∀ᶠ y in 𝓝 x, costaLinearPrincipal (q y) (fderiv ℝ (fderiv ℝ w) y) = F y) :
    costaLinearPrincipal (q x) (fderiv ℝ (fderiv ℝ (fun y => fderiv ℝ w y v)) x) =
      costaLinearDifferentiatedSource q F w v x := by
  let U := fun y => fderiv ℝ (fderiv ℝ w) y
  have hq' := (hq.differentiableAt one_ne_zero).hasFDerivAt
  have hU := (((hw.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hq1 := hq'.fst
  have hq2 := hq'.snd.fst
  have hq3 := hq'.snd.snd
  have h11 := (hU.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (1:ℂ) x)).clm_apply (hasFDerivAt_const (𝕜 := ℝ) (1:ℂ) x)
  have hi1 := (hU.clm_apply (hasFDerivAt_const (𝕜 := ℝ) I x)).clm_apply (hasFDerivAt_const (𝕜 := ℝ) (1:ℂ) x)
  have h1i := (hU.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (1:ℂ) x)).clm_apply (hasFDerivAt_const (𝕜 := ℝ) I x)
  have hii := (hU.clm_apply (hasFDerivAt_const (𝕜 := ℝ) I x)).clm_apply (hasFDerivAt_const (𝕜 := ℝ) I x)
  have hp := ((hq1.mul h11).add (hq2.mul (hi1.add h1i))).add (hq3.mul hii)
  have hp' := hp.fderiv
  change fderiv ℝ (fun y => costaLinearPrincipal (q y) (U y)) x = _ at hp'
  have heq : (fun y => costaLinearPrincipal (q y) (U y)) =ᶠ[𝓝 x] F := he
  have hderiv : fderiv ℝ (fun y => costaLinearPrincipal (q y) (U y)) x = fderiv ℝ F x :=
    heq.fderiv_eq
  have hd := congrArg (fun T : ℂ →L[ℝ] ℝ => T v) (hp'.symm.trans hderiv)
  simp at hd
  rw [costaHeight_directional_hessian w x v hw]
  dsimp [costaLinearDifferentiatedSource,costaLinearPrincipal,U] at *
  linarith

theorem costaLinearDifferentiatedSource_contDiffAt (n : ℕ)
    (q : ℂ → ℝ × ℝ × ℝ) (F w : ℂ → ℝ) (v x : ℂ)
    (hq : ContDiffAt ℝ (n+1) q x) (hF : ContDiffAt ℝ (n+1) F x)
    (hw : ContDiffAt ℝ (n+2) w x) :
    ContDiffAt ℝ n (costaLinearDifferentiatedSource q F w v) x := by
  have hq' : ContDiffAt ℝ n (fun y => fderiv ℝ q y v) x :=
    (hq.fderiv_right (m := n) (by simp)).clm_apply contDiffAt_const
  have hF' : ContDiffAt ℝ n (fun y => fderiv ℝ F y v) x :=
    (hF.fderiv_right (m := n) (by simp)).clm_apply contDiffAt_const
  have hw' : ContDiffAt ℝ n (fderiv ℝ (fderiv ℝ w)) x :=
    (hw.fderiv_right (m := n+1) (by push_cast; simp [add_assoc, show (2:ℕ∞ω) = 1+1 by norm_num])).fderiv_right (m := n) (by simp)
  have hp := (costaLinearPrincipal_smooth.contDiffAt.of_le (show (n:ℕ∞ω) ≤ ∞ by simp)).comp
    (f := fun y => (fderiv ℝ q y v,fderiv ℝ (fderiv ℝ w) y)) x (hq'.prodMk hw')
  exact hF'.sub hp

end SteklovLean.Costa
