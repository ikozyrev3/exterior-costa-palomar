module

public import SteklovLean.Costa.MovingJetLimit
public import SteklovLean.Costa.SolvedHeightLimit

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Filter Set Topology
open scoped NNReal ContDiff
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000

lemma costaTimeJet_limit_two {ι : Type} {l : Filter ι} {x : ι → ℂ} {z : ℂ}
    {f : ι → ℂ → ℝ} (hf : ∀ᶠ i in l, ContDiffAt ℝ ∞ (f i) (x i))
    (ht : Tendsto (fun i => costaTimeJet (f i) (x i)) l (𝓝 0)) :
    CostaMovingJet l x z 2 f (fun _ => 0) := by
  have hd := hf.mono (fun i hi => hi.fderiv_right (m := ∞) (by simp))
  have hh := hd.mono (fun i hi => hi.fderiv_right (m := ∞) (by simp))
  apply CostaMovingJet.succ (g := fun _ => (0:ℝ)) contDiffAt_const hf (continuous_fst.continuousAt.tendsto.comp ht)
  rw [show fderiv ℝ (fun _ : ℂ => (0:ℝ)) = (fun _ => 0) from fderiv_const _]
  apply CostaMovingJet.succ (g := fun _ => (0:ℂ →L[ℝ] ℝ)) contDiffAt_const hd ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp ht)
  rw [show fderiv ℝ (fun _ : ℂ => (0:ℂ →L[ℝ] ℝ)) = (fun _ => 0) from fderiv_const _]
  refine ⟨contDiffAt_const,hh,?_⟩
  intro k hk
  obtain rfl := Nat.eq_zero_of_le_zero hk
  simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
  exact (continuousMultilinearCurryFin0 ℝ ℂ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)).symm.continuous.continuousAt.tendsto.comp
    ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp ht)

variable {D : CostaBackground} {v : ℝ → CostaSquareTorus → ℝ}

theorem costaLimit_kernel (ha : costaChallengeIsArticleBackground D)
    (H : HoffmanMeeks1985CostaEmbeddedness) {z : ℂ} (hz : z ∈ costaLimitDomain) :
    (∀ t, ContDiffAt ℝ ∞ (costaArticleSectionKernel D) (z,t)) ∧
    costaArticleSectionKernel D (z,0) = D.position (costaSquareProjection z) := by
  obtain ⟨hr,hn⟩ := costaLimitDomain_regular hz
  let b := costaInvariantTorusSaddleScale (costaTorusProjection z)
  have hb : 0 < b := costaInvariantTorusSaddleScale_pos _ hn
  have hi : z ∈ costaPhysicalHoleInteriorLift (b/2) := by
    exact interior_maximal (show {q | b/2 < costaInvariantTorusSaddleScale q} ⊆
      costaPhysicalHoleDomain (b/2) from fun q h =>
        (show b/2 < costaInvariantTorusSaddleScale q from h).le)
      (isOpen_lt continuous_const costaInvariantTorusSaddleScale_continuous) (half_lt_self hb)
  have hx := costaMeridian_lift_nonzero D ha H _ (half_pos hb) ⟨z,hi⟩ hr
  exact ⟨costaArticleSectionKernel_smooth D ha hr hx,
    (costaArticleSectionKernel_data D ha hr hx).2.1.trans
      ((congrFun ha.1 _).trans (costaChallenge_position_lift hr)).symm⟩

lemma costaLimitDomain_open : IsOpen costaLimitDomain := by
  have he : costaLimitDomain = costaRegularParameters ∩
      {z | costaTorusProjection z ≠ costaTorusProjection omega} := by
    ext z
    exact ⟨costaLimitDomain_regular,fun h => ⟨by
      rw [costaChallenge_regular,costaChallenge_projection]
      exact (mem_costaRegularTorusDomain _).mpr h.1,h.2⟩⟩
  rw [he]
  exact isOpen_costaRegularParameters.inter
    (isOpen_ne_fun isCoveringMap_costaTorusProjection.continuous continuous_const)

theorem costaLimit_deform_jet (ha : costaChallengeIsArticleBackground D)
    (H : HoffmanMeeks1985CostaEmbeddedness) {z : ℂ} (hz : z ∈ costaLimitDomain) {n : ℕ}
    (hj : CostaMovingJet (costaLimitFilter z) Prod.snd z n
      (fun p => v p.1 ∘ costaSquareProjection) (fun _ => 0)) :
    CostaMovingJet (costaLimitFilter z) Prod.snd z n
      (fun p => D.deform (v p.1) ∘ costaSquareProjection) (D.position ∘ costaSquareProjection) := by
  have hi : CostaMovingJet (costaLimitFilter z) Prod.snd z n (fun _ => id) id :=
    CostaMovingJet.fixed tendsto_snd contDiffAt_id (Eventually.of_forall (fun _ => contDiffAt_id))
  have hh := (hi.prod hj).comp (costaArticleSectionKernel D) ((costaLimit_kernel ha H hz).1 0)
    ((tendsto_snd.eventually (costaLimitDomain_open.eventually_mem hz)).mono
      (fun p hp => (costaLimit_kernel ha H hp).1 _))
  have he : D.position ∘ costaSquareProjection =ᶠ[𝓝 z]
      costaArticleSectionKernel D ∘ (fun t => (id t,0)) :=
    (costaLimitDomain_open.eventually_mem hz).mono fun t ht => (costaLimit_kernel ha H ht).2.symm
  refine ⟨hh.1.congr_of_eventuallyEq he,hh.2.1,?_⟩
  intro k hk
  rw [(he.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
  exact hh.2.2 k hk

end SteklovLean.Costa
