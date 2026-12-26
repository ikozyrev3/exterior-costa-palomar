module

public import SteklovLean.Costa.ConstructedCompactLimit
public import SteklovLean.Costa.SolvedHeightHolder
public import SteklovLean.Costa.UniformDerivativeLimit
public import SteklovLean.Costa.UniformHeightBootstrap

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Metric Filter Set Topology Complex CostaChallenge
open scoped NNReal ContDiff RealInnerProductSpace
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000

variable {D : CostaBackground} {v : ℝ → CostaSquareTorus → ℝ} {z : ℂ}
  {H : HoffmanMeeks1985CostaEmbeddedness} {α : ℝ≥0} {M : ℝ}

lemma costaLimit_nonzero (ha : costaChallengeIsArticleBackground D)
    (h : HoffmanMeeks1985CostaEmbeddedness) (hz : z ∈ costaLimitDomain) :
    costaEuclideanCover z ≠ 0 := by
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_prod_iff.mp (costaLimit_interior hz)
  obtain ⟨s,hs,hs'⟩ := ((eventually_mem_set.mpr hA).and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  have hi := hAB (show (s,z) ∈ A ×ˢ B from ⟨hs,mem_of_mem_nhds hB⟩)
  exact costaMeridian_lift_nonzero D ha h s hs' ⟨z,hi.1⟩ hi.2

theorem costaLimit_elliptic (ha : costaChallengeIsArticleBackground D)
    (h : HoffmanMeeks1985CostaEmbeddedness) (hz : z ∈ costaLimitDomain)
    {u : ℝ → ℂ → ℝ}
    (ht : Tendsto (fun p : ℝ × ℂ => costaTimeJet (u p.1) p.2) (costaLimitFilter z) (𝓝 0)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ p in costaLimitFilter z,
      costaPrincipalBounds c C (costaHeightCoefficients (costaArticleSectionKernel D) (u p.1) p.2) := by
  obtain ⟨c,C,hc,hC,hb⟩ := costaArticle_height_local_bounds D ha (costaLimitDomain_regular hz).1
    (costaLimit_nonzero ha h hz) 0
  have hg : Tendsto (fun p : ℝ × ℂ => (p.2,u p.1 p.2)) (costaLimitFilter z) (𝓝 (z,0)) :=
    tendsto_snd.prodMk_nhds (continuous_fst.continuousAt.tendsto.comp ht)
  have hl : Tendsto (fun p : ℝ × ℂ => fderiv ℝ (u p.1) p.2) (costaLimitFilter z) (𝓝 0) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp ht
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [hg.eventually hb,hl.norm.eventually (gt_mem_nhds (by simp : ‖(0:ℂ →L[ℝ] ℝ)‖ < 1))]
    with p hy hly
  obtain ⟨a,_,hnorm,he⟩ := hy (fderiv ℝ (u p.1) p.2)
  intro ξ
  let b := ξ.1 • reCLM + ξ.2 • imCLM
  have hh := he 0 b
  dsimp only at hh
  rw [costaHeight_decompose] at hh
  have hv : b 1 = ξ.1 := by simp [b]
  have hw : b I = ξ.2 := by simp [b]
  simp only [map_add,map_smul,hnorm,smul_eq_mul,mul_one,add_sub_cancel_left,
    costaHeightPrincipal,ContinuousLinearMap.smulRight_apply,hv,hw,smul_apply,
    add_apply,zero_apply,zero_add,max_eq_left hly.le,one_pow] at hh
  dsimp only [costaHeightCoefficients]
  constructor <;> linarith only [hh.1,hh.2]

lemma costaHeight_germ_zero {K : ℂ × ℝ → Space} {f g : ℂ → ℝ} (h : f =ᶠ[𝓝 z] g)
    (he : costaHeightOperator K (z,g z) (fderiv ℝ g z) (fderiv ℝ (fderiv ℝ g) z) = 0) :
    costaHeightOperator K (z,f z) (fderiv ℝ f z) (fderiv ℝ (fderiv ℝ f) z) = 0 := by
  rw [h.eq_of_nhds,h.fderiv_eq (𝕜 := ℝ),(h.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
  exact he

theorem costaSolved_height_equation (ha : costaChallengeIsArticleBackground D)
    (hv : ∀ᶠ s in 𝓝[>] (0:ℝ), costaSolvedDisplacement H D α M s (v s))
    (hz : z ∈ costaLimitDomain) :
    ∀ᶠ p in costaLimitFilter z, let f := v p.1 ∘ costaSquareProjection;
      costaHeightOperator (costaArticleSectionKernel D) (p.2,f p.2) (fderiv ℝ f p.2)
        (fderiv ℝ (fderiv ℝ f) p.2) = 0 := by
  obtain ⟨b,hb,he⟩ := costaMeridian_height_equation D ha H α
  have ht : Tendsto Prod.fst (costaLimitFilter z) (𝓝 (0:ℝ)) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have ht' : Tendsto (fun p => M*p.1) (costaLimitFilter z) (𝓝 0) := by
    simpa using ht.const_mul M
  filter_upwards [tendsto_fst.eventually hv,costaLimit_interior hz,ht'.eventually (gt_mem_nhds hb)]
    with p hsol hi hsmall
  obtain ⟨e,he',u,hu,heq,hv'⟩ := hsol
  have hn := (costaPhysicalHoleWeightedArticleSize_comparison H e.val e.property.1 α u.val).1.trans hu
  rw [← he'] at hi hsmall
  have hg := costaWeightedValue_germ H e.val e.property.1 α u.val hi.1
  rw [hv']
  exact costaHeight_germ_zero hg (he e.val e.property.1 u.val (hn.trans_lt hsmall) heq p.2 hi.1 hi.2).2

theorem costaSolved_height_uniform_all (ha : costaChallengeIsArticleBackground D)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (hp : 0 < α) (hl : α < 1)
    (hv : ∀ᶠ s in 𝓝[>] (0:ℝ), costaSolvedDisplacement H D α M s (v s))
    (hz : z ∈ costaLimitDomain) (n : ℕ) :
    CostaUniformJet (𝓝[>] (0:ℝ)) z α n (fun s => v s ∘ costaSquareProjection) := by
  let u := fun s => v s ∘ costaSquareProjection
  obtain ⟨hs,ht⟩ := costaSolved_height_jet_limit ha O hp hl hv hz
  obtain ⟨c,C,hc,hC,he⟩ := costaLimit_elliptic (u := u) ha H hz ht
  have hg : ∀ᶠ y in 𝓝 z, ∀ t, ContDiffAt ℝ ∞ (costaArticleSectionKernel D) (y,t) ∧
      Function.Injective (fderiv ℝ (costaArticleSectionKernel D) (y,t)) := by
    filter_upwards [costaLimitDomain_open.eventually_mem hz] with y hy
    exact fun t => ⟨(costaLimit_kernel ha H hy).1 t,costaArticleSectionKernel_injective D ha
      (costaLimitDomain_regular hy).1 (costaLimit_nonzero ha H hy) t⟩
  have h0 : CostaUniformJet (𝓝[>] (0:ℝ)) z α 1 u := by
    obtain ⟨U,hU,L,hL⟩ := costaSolved_height_holder hl.le hv hz
    let A := ContinuousLinearMap.fst ℝ ℝ ((ℂ →L[ℝ] ℝ) × (ℂ →L[ℝ] ℂ →L[ℝ] ℝ))
    let B := (ContinuousLinearMap.fst ℝ (ℂ →L[ℝ] ℝ) (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ _)
    exact ⟨⟨U,hU,_,hL.mono fun _ hi => hi.post A⟩,⟨U,hU,_,hL.mono fun _ hi => hi.post B⟩⟩
  suffices h : ∀ k, CostaUniformJet (𝓝[>] (0:ℝ)) z α (k+1) u from (h n).lower
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    exact costaUniformHeight_gain O hp hl hc hC hs ih hg (he.and (costaSolved_height_equation ha hv hz))

theorem costaSolved_smoothLimit (ha : costaChallengeIsArticleBackground D)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (hp : 0 < α) (hl : α < 1)
    (hv : ∀ᶠ s in 𝓝[>] (0:ℝ), costaSolvedDisplacement H D α M s (v s)) :
    D.SmoothLimit v := by
  apply costaSmoothLimit_of_height ha H
  refine costaUniformJet_all (l := 𝓝[>] (0:ℝ)) (f := fun s => v s ∘ costaSquareProjection)
    (m := 2) hp costaLimitDomain_open ?_ ?_
  · intro y hy
    obtain ⟨hf,ht⟩ := costaSolved_height_jet_limit ha O hp hl hv hy
    exact costaTimeJet_limit_two hf ht
  · intro n _ y hy
    obtain ⟨U,hU,L,hL⟩ := (costaSolved_height_uniform_all ha O hp hl hv hy (n+1)).iterated
    exact ⟨U,hU,L,hL.mono fun _ hi => hi.2⟩

end SteklovLean.Costa
