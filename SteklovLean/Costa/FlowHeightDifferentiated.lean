module

public import SteklovLean.Costa.FlowHeightLinearization

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal RealInnerProductSpace
set_option maxHeartbeats 1500000

local notation "Grad" => (ℂ →L[ℝ] ℝ)
local notation "Hess" => (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
local notation "Jet" => ((ℂ × ℝ) × Grad × Hess)
local instance localInstance_3c60a368_1 : NormedAddCommGroup Grad := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_3c60a368_2 : NormedSpace ℝ Grad := ContinuousLinearMap.toNormedSpace
local instance localInstance_3c60a368_3 : NormedAddCommGroup Hess := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_3c60a368_4 : NormedSpace ℝ Hess := ContinuousLinearMap.toNormedSpace

def costaHeightJetOperator (K : ℂ × ℝ → Space) (q : Jet) : ℝ :=
  costaHeightOperator K q.1 q.2.1 q.2.2

theorem costaHeightJet_hessian_derivative (K : ℂ × ℝ → Space) (p : ℂ × ℝ)
    (l : Grad) (U V : Hess) (hk : ContDiffAt ℝ ∞ K p)
    (hi : Function.Injective (fderiv ℝ K p)) :
    fderiv ℝ (costaHeightJetOperator K) (p,l,U) (0,0,V) =
      costaHeightPrincipal (fderiv ℝ K p) l V := by
  have hs : DifferentiableAt ℝ (costaHeightJetOperator K) (p,l,U) :=
    (costaHeight_smooth K p.1 p.2 l U hk hi).differentiableAt (by simp)
  have hcurve : HasDerivAt (fun t : ℝ => (p,l,U+t • V)) (0,0,V) 0 := by
    have hv := (hasDerivAt_id (0:ℝ)).smul_const V |>.const_add U
    have hp := (hasDerivAt_const (0:ℝ) p).prodMk ((hasDerivAt_const (0:ℝ) l).prodMk hv)
    simpa using hp
  have hs' : HasFDerivAt (costaHeightJetOperator K) (fderiv ℝ (costaHeightJetOperator K) (p,l,U)) (p,l,U+(0:ℝ) • V) := by simpa using hs.hasFDerivAt
  have hc := hs'.comp_hasDerivAt 0 hcurve
  have hf : HasDerivAt (fun t : ℝ => costaHeightJetOperator K (p,l,U+t • V))
      (costaHeightPrincipal (fderiv ℝ K p) l V) 0 :=
    costaHeightOperator_hessian_directional_derivative K p l U V
  exact hc.unique hf

theorem costaHeightJet_frozen_decomposition (K : ℂ × ℝ → Space) (p : ℂ × ℝ)
    (l : Grad) (U V : Hess) (v : (ℂ × ℝ) × Grad) (hk : ContDiffAt ℝ ∞ K p)
    (hi : Function.Injective (fderiv ℝ K p)) :
    fderiv ℝ (costaHeightJetOperator K) (p,l,U) (v.1,v.2,V) =
      fderiv ℝ (costaHeightJetOperator K) (p,l,U) (v.1,v.2,0) +
        costaHeightPrincipal (fderiv ℝ K p) l V := by
  have he : ((v.1,v.2,V) : Jet) = (v.1,v.2,0)+(0,0,V) := by ext <;> simp
  rw [he,map_add,costaHeightJet_hessian_derivative K p l U V hk hi]

theorem costaHeight_linearized_equation (K : ℂ × ℝ → Space) (u : ℂ → ℝ)
    (x v : ℂ) (hk : ContDiffAt ℝ ∞ K (x,u x))
    (hi : Function.Injective (fderiv ℝ K (x,u x))) (hu : ContDiffAt ℝ 3 u x)
    (he : ∀ᶠ y in 𝓝 x,
      costaHeightOperator K (y,u y) (fderiv ℝ u y) (fderiv ℝ (fderiv ℝ u) y) = 0) :
    let U := fderiv ℝ (fderiv ℝ u) x
    let V := fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v
    let w := ((v, fderiv ℝ u x v), U v)
    costaHeightPrincipal (fderiv ℝ K (x,u x)) (fderiv ℝ u x) V +
      fderiv ℝ (costaHeightJetOperator K) ((x,u x),fderiv ℝ u x,U) (w.1,w.2,0) = 0 := by
  intro U V w
  have h1 := hu.differentiableAt (by norm_num)
  have h2 := ((hu.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num))
  have h3 := (((hu.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  let J : ℂ → Jet := fun y => ((y,u y),fderiv ℝ u y,fderiv ℝ (fderiv ℝ u) y)
  have hj : HasFDerivAt J
      (((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ u x)).prod
        ((fderiv ℝ (fderiv ℝ u) x).prod (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x))) x :=
    ((hasFDerivAt_id x).prodMk h1.hasFDerivAt).prodMk
      (h2.hasFDerivAt.prodMk h3.hasFDerivAt)
  have ho : DifferentiableAt ℝ (costaHeightJetOperator K) (J x) :=
    (costaHeight_smooth K x (u x) _ _ hk hi).differentiableAt (by simp)
  have hz : fderiv ℝ (costaHeightJetOperator K ∘ J) x = 0 := by
    have hconst : (costaHeightJetOperator K ∘ J) =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [he] with y hy
      exact hy
    simpa using hconst.fderiv_eq
  have hc := (ho.hasFDerivAt.comp x hj).fderiv
  rw [hz] at hc
  have hv := congrArg (fun A : ℂ →L[ℝ] ℝ => A v) hc
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply,zero_apply] at hv
  have hd := costaHeightJet_frozen_decomposition K (x,u x) (fderiv ℝ u x) U V w hk hi
  have hv' := hv.symm
  change fderiv ℝ (costaHeightJetOperator K) _ (w.1,w.2,V) = 0 at hv'
  rw [hd] at hv'
  linarith


end SteklovLean.Costa
