module

public import SteklovLean.Costa.ArticleLocalGluing
public import SteklovLean.Costa.ArticleRobinFlatHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set MeasureTheory Manifold
open scoped Topology NNReal ContDiff Manifold Bundle
set_option maxHeartbeats 800000
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
set_option synthInstance.maxHeartbeats 100000
local notation "π₀" => costaTorusProjection
local notation "T" => CostaParameterTorus
local notation "D₂" => costaCompactC2Hessian

lemma periodize {α : ℝ≥0} {c : ℂ} (f : ℂ → ℝ) (hf : HasCompactSupport f)
    (hd : ContDiff ℝ 2 f) (hb : tsupport f ⊆ ball c (1/4 : ℝ))
    (hh : ∀ x ∈ tsupport f, ∃ U ∈ 𝓝 x, ∃ K, HolderOnWith K α
      (fderiv ℝ (fderiv ℝ f)) U) :
    ∃ u : costaCompactC2ScalarDomain, MemHolder α (D₂ u) ∧
      EqOn (u.val ∘ π₀) f (ball c (1/4 : ℝ)) := by
  let p := costaTorusPeriodization f
  have hp : ContDiff ℝ 2 (p ∘ π₀) := by
    rw [show p ∘ π₀ = costaLatticePeriodization f from funext (costaTorusPeriodization_coe f)]
    apply contDiff_iff_contDiffAt.mpr
    intro z
    obtain ⟨S,hS⟩ := costaLatticePeriodization_local_sum f hf z
    have hc : ContDiff ℝ 2 (fun w : ℂ => ∑ l ∈ S, f (w + l)) :=
      ContDiff.sum (fun l _ => hd.comp (contDiff_id.add contDiff_const))
    apply hc.contDiffAt.congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds z zero_lt_one] with w hw
    exact hS w hw
  have pc : Continuous p :=
    (QuotientAddGroup.isQuotientMap_mk squareLattice.toAddSubgroup).continuous_iff.mpr hp.continuous
  let u : costaCompactC2ScalarDomain := ⟨p,costaTorus_C2_of_contDiff_cover p pc hp⟩
  have he : EqOn (u.val ∘ π₀) f (ball c (1/4 : ℝ)) := fun z hz =>
    (costaTorusPeriodization_coe f z).trans
      (costaLatticePeriodization_eq_on_quarter_ball_of_support_subset f c hb hz)
  have hess (z : ℂ) (hz : z ∈ ball c (1/4 : ℝ)) :
      D₂ u (π₀ z) = fderiv ℝ (fderiv ℝ f) z := by
    rw [costaCompactC2Hessian_lift]
    exact (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).fderiv.fderiv_eq
  refine ⟨u,?_,he⟩
  refine compact_memHolder_of_locally_holder (F := ℂ →L[ℝ] ℂ →L[ℝ] ℝ) α (D₂ u) ?_
  intro q
  by_cases hq : q ∈ tsupport p
  · obtain ⟨z,hz,rfl⟩ := costaTorusPeriodization_tsupport_subset_projection_image f hf hq
    obtain ⟨U,hU,K,hK⟩ := hh z hz
    obtain ⟨V,hV,ho,hz'⟩ := _root_.mem_nhds_iff.mp
      (inter_mem hU (isOpen_ball.mem_nhds (hb hz)))
    refine ⟨π₀ '' V,isCoveringMap_costaTorusProjection.isOpenMap _ ho,⟨_,hz',rfl⟩,K,?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hess x (hV hx).2,hess y (hV hy).2,edist_dist (π₀ x),
      costaTorusProjection_dist_eq_on_quarter_ball c (hV hx).2 (hV hy).2,← edist_dist]
    exact hK x (hV hx).1 y (hV hy).1
  · have hz (x : T) (hx : x ∉ tsupport p) : D₂ u x = 0 := by
      induction x using Quotient.inductionOn with
      | _ z =>
        have e : (u.val ∘ π₀) =ᶠ[𝓝 z] 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp hx).comp_tendsto
            (isCoveringMap_costaTorusProjection.continuous.tendsto z)
        change D₂ u (π₀ z) = 0
        rw [costaCompactC2Hessian_lift,e.fderiv.fderiv_eq]
        simp
    refine ⟨(tsupport p)ᶜ,(isClosed_tsupport p).isOpen_compl,hq,0,?_⟩
    intro x hx y hy
    rw [hz x hx,hz y hy,edist_self]
    exact bot_le


theorem costaArticle_flat_germ_periodize {α K : ℝ≥0} (ha : 0 < α) (hl : α ≤ 1)
    (w : T → ℝ) (c : ℂ) {d : ℝ} (hd : 0 < d) (hlt : d < 1/4)
    (hc : ∀ y ∈ closedBall c d, ContDiffAt ℝ 2 (w ∘ π₀) y)
    (hh : HolderOnWith K α (fderiv ℝ (fderiv ℝ (w ∘ π₀))) (closedBall c d)) :
    ∃ u : costaCompactC2ScalarDomain, MemHolder α (D₂ u) ∧ u.val =ᶠ[𝓝 (π₀ c)] w := by
  let b : ContDiffBump c := ⟨d/4,d/2,by positivity,by linarith⟩
  let f := ⇑b * (w ∘ π₀)
  have sub : tsupport f ⊆ closedBall c (d/2) := by
    apply (tsupport_mul_subset_left (f := ⇑b) (g := w ∘ π₀)).trans
    rw [b.tsupport_eq]
  have small : tsupport f ⊆ ball c d := sub.trans (closedBall_subset_ball (by linarith))
  have hb := small.trans (ball_subset_ball hlt.le)
  have hs : HasCompactSupport f := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport f) sub
  have hdiff : ContDiff ℝ 2 f := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport f
    · exact b.contDiff.contDiffAt.mul (hc x (ball_subset_closedBall (small hx)))
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)
  obtain ⟨u,hu,he⟩ := periodize (α := α) f hs hdiff hb (fun x hx =>
    costaArticle_cutoff_hessian_local ha hl
      (mem_of_superset (isOpen_ball.mem_nhds (small hx)) ball_subset_closedBall)
      b.contDiff (hc x (ball_subset_closedBall (small hx))) hh)
  refine ⟨u,hu,?_⟩
  filter_upwards [isCoveringMap_costaTorusProjection.isOpenMap.image_mem_nhds
    (ball_mem_nhds c (show 0 < d/4 by positivity))] with q hq
  obtain ⟨x,hx,rfl⟩ := hq
  exact (he (ball_subset_ball (by linarith : d/4 ≤ 1/4) hx)).trans
    (show b x * w (π₀ x) = w (π₀ x) by
      rw [b.one_of_mem_closedBall (ball_subset_closedBall hx),one_mul])


local notation "B" => CostaPhysicalHoleBoundary
set_option linter.style.haveILetI false
attribute [local instance] weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

/-- Recovery in the physical weighted source from the character-sector weak
equation with intrinsic boundary regularity. -/
theorem costaArticle_robin_weighted_recovery (HM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
      ∀ (ha : s < costaBoundaryAtlasRadius HM) (hn : s < costaBoundaryNormalRadius HM),
        letI := costaPhysicalBoundaryChartedSpace HM s hs ha
        letI := costaPhysicalBoundary_isManifold HM s hs ha
        ∀ (α : ℝ≥0), 0 < α → α < 1 → ∀ (m : ℝ) (hm : 0 < m)
        (hf : ∀ x : B s, m ≤ Real.exp (costaConformalLogFactor
          (costaPhysicalBoundaryToRegular HM s ha x)))
        (f : CostaPhysicalHoleHolderTarget HM s α) (g : C(B s,ℝ))
        (U : costaArticlePhysicalHoleEnergyCompletion HM s hs ha hn α),
      let W := costaArticlePhysicalHoleCompletedValueL2 HM s hs ha hn α
      let F := costaPhysicalHoleHolderTargetToContinuous HM s hs α f
      U ∈ costaArticleCharacterEnergySubmodule HM s hs ha hn α →
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 g →
      MemHolder α (costaBoundaryArclengthDerivative HM s hs hn g) →
      (∀ v, inner ℝ U v - (costaCompactifiedPotentialSup + 1) * inner ℝ (W U) (W v) =
        (costaArticlePhysicalHoleMixedForcing HM s hs ha hn m hm hf α (-F) g).fromCompletion v) →
      ∃ a : CostaPhysicalHoleWeightedSource HM s hs α,
        costaArticlePhysicalHoleEnergyCompletionEmbedding HM s hs ha hn α ⟨a⟩ = U ∧
        a ∈ costaPhysicalHoleArticleWeightedSource HM s hs α ∧
        costaWeightedHoleJacobiContinuousOperator HM s hs α a = F ∧
        costaWeightedSourceBoundaryRobinContinuousOperator HM s hs hn α a = g := by
  let A := costaArticle_robin_flat_holder HM
  let E := costaArticle_representative_of_boundary_germs HM
  refine ⟨min A.choose E.choose,lt_min A.choose_spec.1 E.choose_spec.1,?_⟩
  intro s hs hd ha hn
  letI := costaPhysicalBoundaryChartedSpace HM s hs ha
  letI := costaPhysicalBoundary_isManifold HM s hs ha
  intro α hα hl m hm hf f g U W F hU hg hD hu
  refine E.choose_spec.2 s hs (lt_min_iff.mp hd).2 ha hn α hα hl m hm hf f g U hU hu ?_
  intro q
  obtain ⟨O,w,c,d,ho,hq,he,hd',hlt,hx,hc,K,hK⟩ :=
    A.choose_spec.2 s hs (lt_min_iff.mp hd).1 ha hn α hα hl m hm hf f g U hg hD hu q
  obtain ⟨u,hu,hw⟩ := costaArticle_flat_germ_periodize hα hl.le w c hd' hlt hc hK
  rw [he] at hw
  obtain ⟨V,hV,hopen,hmem⟩ := _root_.mem_nhds_iff.mp hw
  refine ⟨O ∩ V,ho.inter hopen,⟨hq,hmem⟩,u,hu,?_⟩
  filter_upwards [hx] with x hxx hm'
  exact (hxx hm'.1).trans (show u.val x.val = w x.val from hV hm'.2).symm

end SteklovLean.Costa
