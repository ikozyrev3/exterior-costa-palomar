module

public import SteklovLean.Costa.ArticleRobinPhysicalGerm

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set
open scoped ContDiff Topology NNReal
set_option maxHeartbeats 220000

def LocalH {E F : Type} [MetricSpace E] [MetricSpace F]
    (α : ℝ≥0) (f : E → F) (x : E) :=
  ∃ S ∈ 𝓝 x, ∃ K, HolderOnWith K α f S

namespace LocalH
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {α : ℝ≥0} {x : E} {f : E → F} {g : E → G}

lemma smooth (hl : α ≤ 1) (h : ContDiffAt ℝ 1 f x) : LocalH α f x := by
  obtain ⟨K,S,hs,hf⟩ := h.exists_lipschitzOnWith
  refine ⟨S ∩ ball x 1,inter_mem hs (ball_mem_nhds _ one_pos),_,
    (hf.mono inter_subset_left).holderOnWith.of_le (D := 2) ?_ hl⟩
  intro y hy z hz
  rw [edist_dist, ENNReal.coe_ofNat, ← ENNReal.ofReal_ofNat]
  apply ENNReal.ofReal_le_ofReal
  have a := mem_ball.mp hy.2
  have b := mem_ball.mp hz.2
  linarith [dist_triangle_right y z x]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] in
lemma pair (hf : LocalH α f x) (hg : LocalH α g x) :
    LocalH α (fun z => (f z,g z)) x := by
  obtain ⟨S,hs,A,ha⟩ := hf
  obtain ⟨T,ht,B,hb⟩ := hg
  refine ⟨S ∩ T,inter_mem hs ht,max A B,?_⟩
  intro y hy z hz
  rw [Prod.edist_eq]
  exact max_le ((ha y hy.1 z hz.1).trans (by gcongr; exact le_max_left _ _))
    ((hb y hy.2 z hz.2).trans (by gcongr; exact le_max_right _ _))

omit [NormedSpace ℝ E] in
lemma post {p : F → G} (ha : 0 < α) (hf : LocalH α f x)
    (hp : ContDiffAt ℝ 1 p (f x)) : LocalH α (p ∘ f) x := by
  obtain ⟨S,hs,A,hA⟩ := hf
  obtain ⟨B,T,ht,hB⟩ := hp.exists_lipschitzOnWith
  have u := (hA.continuousOn ha).continuousAt hs
  have m : MapsTo f (S ∩ f ⁻¹' T) T := fun _ h => h.2
  have h := hB.holderOnWith.comp (hA.mono inter_subset_left) m
  rw [one_mul] at h
  exact ⟨_,inter_mem hs (u.preimage_mem_nhds ht),_,h⟩

omit [NormedSpace ℝ G] in
lemma pre {p : F → G} (hp : LocalH α p (f x))
    (hf : ContDiffAt ℝ 1 f x) : LocalH α (p ∘ f) x := by
  obtain ⟨S,hs,A,hA⟩ := hp
  obtain ⟨B,T,ht,hB⟩ := hf.exists_lipschitzOnWith
  have m : MapsTo f (T ∩ f ⁻¹' S) S := fun _ h => h.2
  have h := hA.comp (hB.mono inter_subset_left).holderOnWith m
  rw [mul_one] at h
  exact ⟨_,inter_mem ht (hf.continuousAt.preimage_mem_nhds hs),_,h⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma congr {p : E → F} (hf : LocalH α f x) (h : p =ᶠ[𝓝 x] f) :
    LocalH α p x := by
  obtain ⟨S,hs,A,hA⟩ := hf
  refine ⟨S ∩ {y | p y = f y},inter_mem hs h,A,?_⟩
  intro y hy z hz
  rw [show p y = f y from hy.2,show p z = f z from hz.2]
  exact hA y hy.1 z hz.1

omit [NormedSpace ℝ E] in
lemma clm {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a : E → G →L[ℝ] H} {b : E → F →L[ℝ] G} (ha : 0 < α)
    (u : LocalH α a x) (v : LocalH α b x) :
    LocalH α (fun z => (a z).comp (b z)) x := by
  have result := post (p := fun p : (G →L[ℝ] H) × (F →L[ℝ] G) => p.1.comp p.2)
    ha (pair u v) (contDiffAt_fst.clm_comp contDiffAt_snd)
  exact result

omit [NormedSpace ℝ E] in
lemma add {b : E → F} (ha : 0 < α) (u : LocalH α f x) (v : LocalH α b x) :
    LocalH α (fun z => f z + b z) x :=
  post (p := fun p : F × F => p.1 + p.2) ha (pair u v) (contDiffAt_fst.add contDiffAt_snd)

lemma lin (T : F →L[ℝ] G) (hl : α ≤ 1) (hf : ContDiffAt ℝ 1 f x) :
    LocalH α (fun y => T (f y)) x := smooth hl (T.contDiff.contDiffAt.comp x hf)

lemma second {p : F → G} (ha : 0 < α) (hl : α ≤ 1)
    (hp : ContDiffAt ℝ 2 p (f x)) (hf : ContDiffAt ℝ 3 f x)
    (h : LocalH α (fderiv ℝ (fderiv ℝ p)) (f x)) :
    LocalH α (fderiv ℝ (fderiv ℝ (p ∘ f))) x := by
  have f₁ : ContDiffAt ℝ 1 f x := hf.of_le (by norm_num)
  have f₂ : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right le_rfl
  have p₁ : ContDiffAt ℝ 1 (fderiv ℝ p) (f x) := hp.fderiv_right le_rfl
  let B := ContinuousLinearMap.compL ℝ E F G
  have a := lin (F := F →L[ℝ] G) (G := (E →L[ℝ] F) →L[ℝ] E →L[ℝ] G) B hl (p₁.comp x f₁)
  have b := lin (F := E →L[ℝ] F) (G := (F →L[ℝ] G) →L[ℝ] E →L[ℝ] G) B.flip hl (f₂.of_le (by norm_num))
  have l := clm ha a (smooth hl (f₂.fderiv_right (m := 1) le_rfl))
  have r := clm ha b (clm ha (pre h f₁) (smooth hl (f₂.of_le (by norm_num))))
  have e : fderiv ℝ (p ∘ f) =ᶠ[𝓝 x] fun y => (fderiv ℝ p (f y)).comp (fderiv ℝ f y) := by
    filter_upwards [hf.eventually (by simp),hf.continuousAt.eventually
      (hp.eventually (by simp))] with y hy hz
    exact fderiv_comp y (hz.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num))
  apply (add ha l r).congr
  refine e.fderiv.trans ?_
  filter_upwards [hf.eventually (by simp), f₂.eventually (by simp),
    hf.continuousAt.eventually (p₁.eventually (by simp))] with y hy hz ht
  exact (((ht.differentiableAt one_ne_zero).hasFDerivAt.comp y
    (hy.differentiableAt (by norm_num)).hasFDerivAt).clm_comp
    (hz.differentiableAt (by norm_num)).hasFDerivAt).fderiv

end LocalH

/-- The flat lift has a Hölder Hessian on a closed neighborhood of the
chosen lift of the physical boundary point. -/
theorem CostaArticleConformalPatch.flat_holder {s : ℝ} {q : CostaPhysicalHoleBoundary s}
    (P : CostaArticleConformalPatch s q) {w : CostaParameterTorus → ℝ} {v : ℂ → ℝ}
    {r : ℝ} {α K : ℝ≥0} (ha : 0 < α) (hl : α ≤ 1)
    (hr : 0 < r) (hw : ∀ z ∈ ball (0 : ℂ) r, w (costaTorusProjection (P.e z)) = v z)
    (hc : ContDiffOn ℝ 2 v (ball 0 r))
    (hK : HolderOnWith K α (fderiv ℝ (fderiv ℝ v)) (ball 0 r)) :
    let u := w ∘ costaTorusProjection
    ∃ d : ℝ, 0 < d ∧ d < 1/4 ∧
      (∀ y ∈ closedBall (P.e 0) d, ContDiffAt ℝ 2 u y) ∧
      ∃ M, HolderOnWith M α (fderiv ℝ (fderiv ℝ u)) (closedBall (P.e 0) d) := by
  obtain ⟨he,hu⟩ := P.flat_germ hr hw hc
  have hi : ContDiffAt ℝ 3 (⇑P.e.symm) (P.e 0) :=
    (P.inverse 0 (mem_closedBall_self P.pos.le)).contDiffAt.restrict_scalars ℝ
  have hb : ball (0 : ℂ) r ∈ 𝓝 (P.e.symm (P.e 0)) := by
    rw [P.e.left_inv (P.source (mem_closedBall_self P.pos.le))]
    exact ball_mem_nhds _ hr
  have h := LocalH.second ha hl (hc.contDiffAt hb) hi ⟨_,hb,K,hK⟩
  obtain ⟨S,hs,M,hM⟩ := h.congr (he.fderiv.fderiv)
  obtain ⟨d,hd,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hs (hu.eventually (by simp)))
  have sub := (closedBall_subset_closedBall (min_le_left d (1/8))).trans hsub
  exact ⟨min d (1/8), by positivity, (min_le_right _ _).trans_lt (by norm_num),
    fun _ hy => (sub hy).2, M, hM.mono (sub.trans inter_subset_left)⟩

open Manifold MeasureTheory
open scoped Manifold Bundle
set_option linter.style.haveILetI false
local notation "B" => CostaPhysicalHoleBoundary
local notation "T" => CostaParameterTorus

theorem costaArticle_robin_flat_holder (HM : HoffmanMeeks1985CostaEmbeddedness) :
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
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 g →
      MemHolder α (costaBoundaryArclengthDerivative HM s hs hn g) →
      (∀ v, inner ℝ U v - (costaCompactifiedPotentialSup + 1) * inner ℝ (W U) (W v) =
        (costaArticlePhysicalHoleMixedForcing HM s hs ha hn m hm hf α (-F) g).fromCompletion v) →
      ∀ q : B s, ∃ (O : Set T) (w : T → ℝ) (c : ℂ) (d : ℝ),
        IsOpen O ∧ q.val ∈ O ∧ costaTorusProjection c = q.val ∧ 0 < d ∧ d < 1/4 ∧
        (∀ᵐ x ∂costaPhysicalHoleFlatAreaMeasure s, x.val ∈ O → W U x = w x.val) ∧
        (∀ y ∈ closedBall c d, ContDiffAt ℝ 2 (w ∘ costaTorusProjection) y) ∧
        ∃ M, HolderOnWith M α (fderiv ℝ (fderiv ℝ (w ∘ costaTorusProjection)))
          (closedBall c d) := by
  obtain ⟨δ,hδ,h⟩ := costaArticle_robin_physical_germ HM
  refine ⟨δ,hδ,?_⟩
  intro s hs hd ha hn
  letI := costaPhysicalBoundaryChartedSpace HM s hs ha
  letI := costaPhysicalBoundary_isManifold HM s hs ha
  intro α hα hl m hm hf f g U W F hg hD hu q
  obtain ⟨P,_,_,_,_,_,_,he⟩ := h s hs hd ha hn q
  obtain ⟨O,w,v,r,ho,hq,hr,_,hx,_,hw,hc,K,hK⟩ :=
    he α hα hl m hm hf f g U hg hD hu
  obtain ⟨d,hpos,hlt,hdiff,hh⟩ := P.flat_holder hα hl.le hr hw hc hK
  exact ⟨O,w,P.e 0,d,ho,hq,P.center,hpos,hlt,hx,hdiff,hh⟩


lemma local_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → ℝ} {g : ℂ → E} {α : ℝ≥0} {x : ℂ} (ha : 0 < α)
    (hf : LocalH α f x) (hg : LocalH α g x) : LocalH α (fun y => f y • g y) x :=
  LocalH.post (p := fun p : ℝ × E => p.1 • p.2) ha (hf.pair hg)
    (contDiffAt_fst.smul contDiffAt_snd)

theorem costaArticle_cutoff_hessian_local {α K : ℝ≥0} (ha : 0 < α) (hl : α ≤ 1)
    {x : ℂ} {f g : ℂ → ℝ} {S : Set ℂ} (hs : S ∈ 𝓝 x)
    (hf : ContDiff ℝ 3 f) (hg : ContDiffAt ℝ 2 g x)
    (h : HolderOnWith K α (fderiv ℝ (fderiv ℝ g)) S) :
    ∃ U ∈ 𝓝 x, ∃ M, HolderOnWith M α (fderiv ℝ (fderiv ℝ (f * g))) U := by
  have f₀ : ContDiffAt ℝ 1 f x := hf.contDiffAt.of_le (by norm_num)
  have f₁ : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right le_rfl
  have f₂ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ f)) x := f₁.contDiffAt.fderiv_right le_rfl
  have g₁ : ContDiffAt ℝ 1 (fderiv ℝ g) x := hg.fderiv_right le_rfl
  have d₁ : ContDiffAt ℝ 1 (fderiv ℝ f) x := f₁.contDiffAt.of_le (by norm_num)
  have a := local_smul ha (LocalH.smooth hl f₀)
    (show LocalH α (fderiv ℝ (fderiv ℝ g)) x from ⟨_,hs,K,h⟩)
  have b := LocalH.smooth hl (d₁.smulRight g₁)
  have c := local_smul ha (LocalH.smooth hl (hg.of_le (by norm_num))) (LocalH.smooth hl f₂)
  have d := LocalH.smooth hl (g₁.smulRight d₁)
  have e : fderiv ℝ (f * g) =ᶠ[𝓝 x] (f • fderiv ℝ g + g • fderiv ℝ f) := by
    filter_upwards [hg.eventually (by simp)] with y hy
    exact (((hf.differentiable (by norm_num)) y).hasFDerivAt.mul
      (hy.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  apply (LocalH.add ha (LocalH.add ha a b) (LocalH.add ha c d)).congr
  refine e.fderiv.trans ?_
  filter_upwards [hg.eventually (by simp),g₁.eventually (by simp)] with y hy ht
  exact ((((hf.differentiable (by norm_num)) y).hasFDerivAt.smul
    (ht.differentiableAt one_ne_zero).hasFDerivAt).add
    ((hy.differentiableAt (by norm_num)).hasFDerivAt.smul
      ((f₁.differentiable (by norm_num)) y).hasFDerivAt)).fderiv

end SteklovLean.Costa
