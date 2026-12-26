module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Costa.UniformLinearBootstrap

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Metric Filter Set Topology Complex CostaChallenge
open scoped NNReal ContDiff RealInnerProductSpace
set_option maxHeartbeats 2000000

variable {ι : Type} {l : Filter ι} {x : ℂ} {α : ℝ≥0} {u : ι → ℂ → ℝ}
    {K : ℂ × ℝ → Space} {n : ℕ} {c C : ℝ}

theorem costaUniform_identity (hl : α ≤ 1) (n : ℕ) :
    CostaUniformJet l x α n (fun _ => id : ι → ℂ → ℂ) := by
  induction n with
  | zero =>
    let M := max (‖x‖+1) 1
    refine ⟨ball x (1/4),ball_mem_nhds _ (by norm_num),M.toNNReal,Eventually.of_forall fun i =>
      ⟨fun y hy => ?_,?_⟩⟩
    · apply le_trans _ (Real.le_coe_toNNReal _)
      exact le_trans ((norm_le_norm_sub_add y x).trans (by
        rw [← dist_eq_norm]; linarith [mem_ball.mp hy] : ‖y-x‖ + ‖x‖ ≤ ‖x‖+1)) (le_max_left _ _)
    · apply costaHolderOnWith_of_dist_bound
      intro y hy z hz
      apply le_trans _ (le_mul_of_one_le_left (Real.rpow_nonneg dist_nonneg _) (le_max_right _ _))
      apply Real.self_le_rpow_of_le_one dist_nonneg _ (by exact_mod_cast hl)
      have ht := dist_triangle y x z
      rw [dist_comm x] at ht
      change dist y z ≤ 1
      linarith [mem_ball.mp hy,mem_ball.mp hz]
  | succ n ih =>
    refine ⟨ih.value,?_⟩
    have hs : CostaFamilySmooth l x (fun _ => id : ι → ℂ → ℂ) :=
      Eventually.of_forall fun _ => contDiffAt_id
    exact (ih.globalComp hs (fun _ => ContinuousLinearMap.id ℝ ℂ) contDiff_const).congr
      (Eventually.of_forall fun _ => (fderiv_id (𝕜 := ℝ)).symm)

local notation "Grad" => (ℂ →L[ℝ] ℝ)
local notation "Input" => ((ℂ × ℝ) × Grad)

def costaHeightMatrix (K : ℂ × ℝ → Space) (p : Input) : ℝ × ℝ × ℝ :=
  let a := fderiv ℝ K p.1 (flowJetTangent p.2 1)
  let b := fderiv ℝ K p.1 (flowJetTangent p.2 I)
  (⟪b,b⟫,-⟪a,b⟫,⟪a,a⟫)

def costaHeightRhs (K : ℂ × ℝ → Space) (p : Input) : ℝ :=
  -costaHeightLower K p.1 p.2

theorem costaHeightFields_smooth (p : Input) (hk : ContDiffAt ℝ ∞ K p.1)
    (hi : Function.Injective (fderiv ℝ K p.1)) :
    ContDiffAt ℝ ∞ (costaHeightMatrix K) p ∧ ContDiffAt ℝ ∞ (costaHeightRhs K) p := by
  have ht (v : ℂ) : ContDiffAt ℝ ∞
      (fun y : Input => fderiv ℝ K y.1 (flowJetTangent y.2 v)) p :=
    ((hk.fderiv_right (m := ∞) (by simp)).comp p contDiffAt_fst).clm_apply
      (contDiffAt_const.prodMk (contDiffAt_snd.clm_apply contDiffAt_const))
  refine ⟨((ht I).inner ℝ (ht I)).prodMk
    (((ht 1).inner ℝ (ht I)).neg.prodMk ((ht 1).inner ℝ (ht 1))),?_⟩
  have h := costaHeight_smooth K p.1.1 p.1.2 p.2 0 hk hi
  have he : costaHeightRhs K = fun y : Input => -costaHeightJetOperator K (y.1,y.2,0) := by
    funext y
    simp [costaHeightRhs,costaHeightJetOperator,costaHeightOperator,costaHeightPrincipal]
  rw [he]
  exact (h.comp p (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))).neg

theorem costaUniformHeight_gain
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (hp : 0 < α) (hl : α < 1) (hc : 0 < c) (hC : 0 < C)
    (hs : CostaFamilySmooth l x u) (hu : CostaUniformJet l x α (n+1) u)
    (hg : ∀ᶠ y in 𝓝 x, ∀ t, ContDiffAt ℝ ∞ K (y,t) ∧ Function.Injective (fderiv ℝ K (y,t)))
    (he : ∀ᶠ p in l ×ˢ 𝓝 x,
      costaPrincipalBounds c C (costaHeightCoefficients K (u p.1) p.2) ∧
      costaHeightOperator K (p.2,u p.1 p.2) (fderiv ℝ (u p.1) p.2)
        (fderiv ℝ (fderiv ℝ (u p.1)) p.2) = 0) :
    CostaUniformJet l x α (n+2) u := by
  let J := fun i y => ((y,u i y),fderiv ℝ (u i) y)
  have hid : CostaFamilySmooth l x (fun _ => id : ι → ℂ → ℂ) :=
    Eventually.of_forall fun _ => contDiffAt_id
  have hj : CostaUniformJet l x α n J :=
    ((costaUniform_identity hl.le n).prod hu.lower hid hs).prod hu.deriv (hid.prod hs) hs.deriv
  have hjs : CostaFamilySmooth l x J := (hid.prod hs).prod hs.deriv
  obtain ⟨U,hU,M,hM⟩ := hj.value
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hg
  let S := closedBall (0:Input) (M:ℝ) ∩ {p : Input | p.1.1 ∈ closedBall x r}
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_closedBall.preimage (continuous_fst.comp continuous_fst))
  have hm : ∀ᶠ p in l ×ˢ 𝓝 x, J p.1 p.2 ∈ S := by
    filter_upwards [prod_mem_prod hM hU,tendsto_snd.eventually (closedBall_mem_nhds x hr)]
      with p h hp
    exact ⟨mem_closedBall_zero_iff.mpr (h.1.1 _ h.2),hp⟩
  have hk (p : Input) (hp : p ∈ S) :=
    costaHeightFields_smooth (K := K) p (hsub hp.2 p.1.2).1 (hsub hp.2 p.1.2).2
  have hq := hj.comp hjs _ hS (fun p h => (hk p h).1) hm
  have hF := hj.comp hjs _ hS (fun p h => (hk p h).2) hm
  have hlin : CostaLinearFamily l x c C (fun i => costaHeightMatrix K ∘ J i)
      (fun i => costaHeightRhs K ∘ J i) u := by
    unfold CostaLinearFamily
    filter_upwards [he] with p h
    refine ⟨h.1,?_⟩
    change costaLinearPrincipal (costaHeightCoefficients K (u p.1) p.2) _ - -_ = 0
    rw [costaLinearPrincipal_height,sub_neg_eq_add]
    exact h.2
  apply hlin.gain O hp hl hc hC hs _ _ hq hF hu
  · exact (Filter.Eventually.and hjs hm).mono fun p h => (hk _ h.2).1.comp _ h.1
  · exact (Filter.Eventually.and hjs hm).mono fun p h => (hk _ h.2).2.comp _ h.1

end SteklovLean.Costa
