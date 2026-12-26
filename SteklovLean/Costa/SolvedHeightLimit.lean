module

public import SteklovLean.Costa.ConstructedGeometricFamily
public import SteklovLean.Costa.MeridianCorrectedInteriorSmooth

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Filter Set Topology
open scoped NNReal ContDiff
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000

abbrev costaLimitFilter (z : ℂ) := (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 z
def costaLimitDomain : Set ℂ :=
  {z | costaSquareProjection z ∈ costaRegular ∧ costaSquareProjection z ≠ costaSaddle}

lemma costaLimitDomain_regular {z : ℂ} (hz : z ∈ costaLimitDomain) :
    z ∈ costaRegularParameters ∧ costaTorusProjection z ≠ costaTorusProjection omega := by
  obtain ⟨h,h'⟩ := hz
  rw [costaChallenge_regular,costaChallenge_projection] at h
  exact ⟨(mem_costaRegularTorusDomain z).mp h,h'⟩

lemma costaLimit_interior {z : ℂ} (hz : z ∈ costaLimitDomain) :
    ∀ᶠ p in costaLimitFilter z, p.2 ∈ costaPhysicalHoleInteriorLift p.1 ∧
      p.2 ∈ costaRegularParameters := by
  obtain ⟨hr,hn⟩ := costaLimitDomain_regular hz
  have ht : Tendsto Prod.fst (costaLimitFilter z) (𝓝 (0:ℝ)) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hc := costaInvariantTorusSaddleScale_continuous.comp isCoveringMap_costaTorusProjection.continuous
  filter_upwards [ht.eventually_lt (hc.continuousAt.tendsto.comp tendsto_snd)
    (costaInvariantTorusSaddleScale_pos _ hn),
    tendsto_snd.eventually (isOpen_costaRegularParameters.eventually_mem hr)] with p hp hr'
  refine ⟨?_,hr'⟩
  exact interior_maximal (show {q | p.1 < costaInvariantTorusSaddleScale q} ⊆
    costaPhysicalHoleDomain p.1 from fun q h => (show p.1 < costaInvariantTorusSaddleScale q from h).le)
    (isOpen_lt continuous_const costaInvariantTorusSaddleScale_continuous) hp

lemma costaWeightedValue_germ (H : HoffmanMeeks1985CostaEmbeddedness)
    (s : ℝ) (hs : 0 < s) (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H s hs α)
    {z : ℂ} (hz : z ∈ costaPhysicalHoleInteriorLift s) :
    costaChallengeWeightedValue H s hs α u ∘ costaSquareProjection =ᶠ[𝓝 z]
      costaTimeReading H s hs α u := by
  filter_upwards [(costaPhysicalHoleInteriorLift_isOpen s).eventually_mem hz] with y hy
  rw [Function.comp_apply,costaTimeReading,openLiftReading_mem _ _ _ ⟨y,hy⟩]
  unfold costaChallengeWeightedValue
  split
  · rfl
  · rename_i hn
    exact (hn (interior_subset (show costaTorusProjection y ∈ interior (costaPhysicalHoleDomain s) from hy))).elim

lemma costaTimeJet_germ {u v : ℂ → ℝ} {z : ℂ} (h : u =ᶠ[𝓝 z] v) :
    costaTimeJet u z = costaTimeJet v z := by
  unfold costaTimeJet
  rw [h.eq_of_nhds,h.fderiv_eq (𝕜 := ℝ),(h.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]

variable {H : HoffmanMeeks1985CostaEmbeddedness} {α : ℝ≥0} {D : CostaBackground}
  {M : ℝ} {v : ℝ → CostaSquareTorus → ℝ}

theorem costaSolved_height_jet_limit (ha : costaChallengeIsArticleBackground D)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (hp : 0 < α) (hl : α < 1)
    (hv : ∀ᶠ s in 𝓝[>] (0:ℝ), costaSolvedDisplacement H D α M s (v s))
    {z : ℂ} (hz : z ∈ costaLimitDomain) :
    (∀ᶠ p in costaLimitFilter z, ContDiffAt ℝ ∞ (v p.1 ∘ costaSquareProjection) p.2) ∧
    Tendsto (fun p : ℝ × ℂ => costaTimeJet (v p.1 ∘ costaSquareProjection) p.2)
      (costaLimitFilter z) (𝓝 0) := by
  obtain ⟨b,hb,hsm⟩ := costaMeridian_height_smooth_interior_corrected D ha H O α hp
    (by exact_mod_cast hl)
  let w := costaArticleSaddleWeight H ∘ costaTorusProjection
  have hw : 0 < w z := costaArticleSaddleWeight_pos H _ (costaLimitDomain_regular hz).2
  let c := w z / 2
  have hc : 0 < c := half_pos hw
  have hwc : Continuous w :=
    (costaArticleSaddleWeight_continuous H).comp isCoveringMap_costaTorusProjection.continuous
  have ht : Tendsto Prod.fst (costaLimitFilter z) (𝓝 (0:ℝ)) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have ht' : Tendsto (fun p => M * p.1) (costaLimitFilter z) (𝓝 0) := by
    simpa using ht.const_mul M
  have hall : ∀ᶠ p in costaLimitFilter z,
      ContDiffAt ℝ ∞ (v p.1 ∘ costaSquareProjection) p.2 ∧
      ‖costaTimeJet (v p.1 ∘ costaSquareProjection) p.2‖ ≤ M*p.1/c := by
    filter_upwards [tendsto_fst.eventually hv, costaLimit_interior hz, ht'.eventually (gt_mem_nhds hb),
      tendsto_snd.eventually (hwc.continuousAt.eventually (lt_mem_nhds (half_lt_self hw)))]
      with p hsol hi hsmall hweight
    obtain ⟨e,he,u,hu,heq,hv'⟩ := hsol
    have hn := (costaPhysicalHoleWeightedArticleSize_comparison H e.val e.property.1 α u.val).1.trans hu
    rw [← he] at hi hsmall
    have hg := costaWeightedValue_germ H e.val e.property.1 α u.val hi.1
    rw [hv']
    rw [← he]
    refine ⟨(hsm e.val e.property.1 u.val (hn.trans_lt hsmall) heq ⟨p.2,hi.1⟩ hi.2).congr_of_eventuallyEq hg,?_⟩
    rw [costaTimeJet_germ hg]
    exact (costaTimeReading_bound H e.val e.property.1 α u.val ⟨p.2,hi.1⟩ c hc
      (le_of_lt hweight)).trans (div_le_div_of_nonneg_right hn hc.le)
  exact ⟨hall.mono (fun _ h => h.1),squeeze_zero_norm' (f := fun p : ℝ × ℂ => costaTimeJet (v p.1 ∘ costaSquareProjection) p.2) (hall.mono fun _ h => h.2)
    (by simpa using ht'.div_const c)⟩

end SteklovLean.Costa
