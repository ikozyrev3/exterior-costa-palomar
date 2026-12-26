module

public import SteklovLean.Costa.FlowEndNeighborhood
public import SteklovLean.Costa.FlowEndPolynomial

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Complex Filter CostaChallenge
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 600000

def costaVerticalProductJet (j b : CostaTimeJet) : CostaVerticalJet :=
  let P := fun v => b.1 * j.2.1 v + j.1 * b.2.1 v
  let H := fun u v => j.2.2 u v * b.1 + j.2.1 v * b.2.1 u +
    j.2.1 u * b.2.1 v + j.1 * b.2.2 u v
  (P 1,P I,H 1 1,H 1 I + H I 1,H I I)

def costaVerticalReadout (j : CostaTimeJet) : CostaVerticalJet :=
  (j.2.1 1,j.2.1 I,j.2.2 1 1,j.2.2 1 I + j.2.2 I 1,j.2.2 I I)

theorem costaVerticalProductJet_mul {u b : ℂ → ℝ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) (hb : ContDiffAt ℝ 2 b z) :
    costaVerticalReadout (costaTimeJet (fun x => u x * b x) z) =
      costaVerticalProductJet (costaTimeJet u z) (costaTimeJet b z) := by
  have h (x y : ℂ) := fderiv_fderiv_mul_apply_of_contDiffAt u b z y x hu hb
  have hd (f : ℂ → ℝ) (hf : ContDiffAt ℝ 2 f z) (x y : ℂ) :
      fderiv ℝ (fun w => fderiv ℝ f w y) z x = fderiv ℝ (fderiv ℝ f) z x y := by
    rw [fderiv_clm_apply ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero) (differentiableAt_const y)]
    simp
  have hh (x y : ℂ) := h x y
  simp only [hd _ (hu.mul hb),hd _ hu,hd _ hb] at hh
  simp only [costaVerticalReadout,costaTimeJet,costaVerticalProductJet,hh]
  rw [fderiv_fun_mul (hu.differentiableAt (by norm_num)) (hb.differentiableAt (by norm_num))]
  simp [mul_comm,add_comm]

abbrev CostaEndTimeData := CostaEndParameters × CostaTimeJet

def costaEndTimePolynomial (p : CostaEndTimeData × CostaTimeJet) : ℝ :=
  costaEndPolynomial p.1.1 (costaVerticalProductJet p.2 p.1.2)

theorem costaEndTimePolynomial_smooth : ContDiff ℝ ∞ costaEndTimePolynomial := by
  apply costaEndPolynomial_smooth.comp (f := fun p : CostaEndTimeData × CostaTimeJet =>
    (p.1.1,costaVerticalProductJet p.2 p.1.2))
  unfold costaVerticalProductJet
  dsimp only
  fun_prop

lemma vertical_derivatives {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z)
    (e : CostaAmbient) :
    let Y := fun x => f x • e
    (∀ v, fderiv ℝ Y z v = fderiv ℝ f z v • e) ∧
      ∀ u v, fderiv ℝ (fderiv ℝ Y) z u v = fderiv ℝ (fderiv ℝ f) z u v • e := by
  intro Y
  have he (v : ℂ) : (fun w => fderiv ℝ Y w v) =ᶠ[𝓝 z] fun w => fderiv ℝ f w v • e := by
    filter_upwards [hf.eventually (by simp)] with w hw
    unfold Y
    rw [fderiv_smul_const (hw.differentiableAt (by norm_num))]
    rfl
  refine ⟨fun v => (he v).eq_of_nhds,?_⟩
  intro u v
  have hy : ContDiffAt ℝ 2 Y z := hf.smul (contDiffAt_const (c := e))
  have hd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hd' := ((hy.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have h := (he v).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_smul_const (hd.clm_apply (differentiableAt_const v)),
    fderiv_clm_apply hd' (differentiableAt_const v),
    fderiv_clm_apply hd (differentiableAt_const v)] at h
  simpa using congrArg (fun L : ℂ →L[ℝ] CostaAmbient => L u) h

lemma lip_norm {V : Type} [NormedAddCommGroup V] {f : ℂ → V} {K : NNReal} {U : Set ℂ}
    (h : LipschitzOnWith K f U) (x : ℂ) (hx : x ∈ U) (y : ℂ) (hy : y ∈ U) :
    ‖f x - f y‖ ≤ K * ‖x-y‖ := by simpa only [dist_eq_norm] using h.dist_le_mul x hx y hy

theorem costaEndTimePolynomial_data {a : ℂ} (ha : a ∈ ({0,1 / 2,I / 2} : Set ℂ)) :
    ∃ d : ℂ → CostaEndTimeData, CostaLipGerm d ∧
      ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ u : ℂ → ℝ, ContDiffAt ℝ 2 u (a+w) →
        costaEndVerticalTrace (a+w) (costaVerticalReadout
          (costaTimeJet (fun x => u x * costaEndVerticalFactor a x) (a+w))) =
        costaEndTimePolynomial (d w,costaTimeJet u (a+w)) := by
  obtain ⟨d,hd,he⟩ := costaEndPolynomial_germ ha
  have hb := (costaEndVerticalFactor_extension ha).1
  have ht : ContDiffAt ℝ 1 (costaTimeJet (costaEndVerticalFactor a)) a :=
    (hb.of_le (by simp)).prodMk (((hb.fderiv_right (m := ∞) (by simp)).of_le
      (by simp)).prodMk ((hb.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)))
  have hc : ContDiffAt ℝ 1 (fun w => costaTimeJet (costaEndVerticalFactor a) (a+w)) 0 := by
    apply ContDiffAt.comp (g := costaTimeJet (costaEndVerticalFactor a)) (f := fun w => a+w)
    · simpa using ht
    · fun_prop
  obtain ⟨K,U,hU,hK⟩ := hc.exists_lipschitzOnWith
  have hl : CostaLipGerm (fun w => costaTimeJet (costaEndVerticalFactor a) (a+w)) := by
    refine ⟨K,K.coe_nonneg,U,hU,fun x hx y hy => ?_⟩
    exact lip_norm hK x hx y hy
  have hs : Tendsto (fun w => a+w) (𝓝[≠] (0 : ℂ)) (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add
      (show Tendsto (fun w : ℂ => w) (𝓝[≠] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
  refine ⟨_,hd.prod hl,?_⟩
  filter_upwards [he,hs.eventually ((hb.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).eventually
    (by simp))] with w hw h
  intro u hu
  rw [hw,costaVerticalProductJet_mul hu h]
  rfl

lemma shift_germ {a : ℂ} {P : ℂ → Prop}
    (h : ∀ᶠ w in 𝓝[≠] (0 : ℂ), P (a+w)) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ᶠ x in 𝓝 (a+w), P x := by
  have ht : Tendsto (fun x => x-a) (𝓝[≠] a) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((show Tendsto (fun x : ℂ => x) (𝓝 a) (𝓝 a) from tendsto_id).sub_const a).mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] a ≤ 𝓝 a)
    filter_upwards [self_mem_nhdsWithin] with x hx using sub_ne_zero.mpr hx
  have he : ∀ᶠ x in 𝓝 a, x ≠ a → P x := by
    change ∀ᶠ x in 𝓝 a, x ∈ ({a} : Set ℂ)ᶜ → P x
    rw [← eventually_nhdsWithin_iff]
    simpa using ht.eventually h
  have hs : Tendsto (fun w => a+w) (𝓝[≠] (0 : ℂ)) (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add
      (show Tendsto (fun w : ℂ => w) (𝓝[≠] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin,hs.eventually he.eventually_nhds] with w hw hp
  have hn : a+w ≠ a := by simpa using (show w ≠ 0 from hw)
  filter_upwards [hp,eventually_ne_nhds hn] with x hx hn' using hx hn'

theorem costaEndTimePolynomial_flow (D : CostaBackground) (hd : costaChallengeIsArticleBackground D)
    {a : ℂ} (ha : a ∈ ({0,1 / 2,I / 2} : Set ℂ)) :
    ∃ d : ℂ → CostaEndTimeData, CostaLipGerm d ∧
      ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ u : ℂ → ℝ, ContDiffAt ℝ 2 u (a+w) → |u (a+w)| < 1/6 →
        costaJetMultiplier (a+w) * costaArticleScalarJet (costaArticleSectionKernel D)
          (a+w) (costaTimeJet u (a+w)) =
        costaEndTimePolynomial (d w,costaTimeJet u (a+w)) := by
  obtain ⟨d,hl,he⟩ := costaEndTimePolynomial_data ha
  refine ⟨d,hl,?_⟩
  have hs := shift_germ (a := a) (P := fun z => ∀ t : ℝ, |t| < 1/6 →
    costaArticleSectionKernel D (z,t) - costaEuclideanCover z = costaEndDisplacement a (z,t))
      (costaEndDisplacement_smooth_extension D hd ha).2
  have hr : ∀ᶠ w in 𝓝[≠] (0 : ℂ), costaEndVerticalRegion D (a+w) := by
    filter_upwards [costaEndVerticalRegion_eventually D] with w h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl
    · simpa using h.1
    · exact h.2.1
    · exact h.2.2
  have ht : Tendsto (fun w => a+w) (𝓝[≠] (0 : ℂ)) (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add
      (show Tendsto (fun w : ℂ => w) (𝓝[≠] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
  have hb : ContDiffAt ℝ 2 (costaEndVerticalFactor a) a :=
    (costaEndVerticalFactor_extension ha).1.of_le (by simp)
  filter_upwards [he,hs,hr,ht.eventually (hb.eventually (by simp))] with w hw hf hz h
  intro u hu hsmall
  let f := fun x => u x * costaEndVerticalFactor a x
  have hy : (fun x => costaArticleSectionKernel D (x,u x) - costaEuclideanCover x) =ᶠ[𝓝 (a+w)]
      fun x => f x • costaVerticalUnitDirection := by
    filter_upwards [hf,hu.continuousAt.abs.eventually (gt_mem_nhds hsmall)]
      with x hx ht' using hx (u x) ht'
  obtain ⟨hp,hk⟩ := vertical_derivatives (hu.mul h) costaVerticalUnitDirection
  rw [← hw u hu,costaArticleScalarJet_reduced D hd hz.1 hz.2.1 u hu]
  dsimp only [costaVerticalReadout,costaTimeJet]
  rw [hy.fderiv.fderiv_eq,hy.fderiv_eq]
  apply costaReducedScalar_vertical
  · exact hp 1
  · exact hp I
  · exact hk 1 1
  · rw [add_smul]
    exact congrArg₂ (· + ·) (hk 1 I) (hk I 1)
  · exact hk I I

lemma line_remainder {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F G : E → ℝ) (v : E) (c : ℝ) (hf : DifferentiableAt ℝ F 0)
    (hg : DifferentiableAt ℝ G 0) (h : ∀ᶠ t : ℝ in 𝓝 0, G (t • v) = c * F (t • v))
    (hv : G v = c * F v) :
    c * costaFirstOrderRemainder F 0 v = costaFirstOrderRemainder G 0 v := by
  have line (f : E → ℝ) (hd : DifferentiableAt ℝ f 0) :
      HasDerivAt (fun t : ℝ => f (t • v)) (fderiv ℝ f 0 v) 0 := by
    have hl := (hasDerivAt_id' (0 : ℝ)).smul_const v
    rw [one_smul] at hl
    have hh : HasFDerivAt f (fderiv ℝ f 0) ((fun t : ℝ => t • v) 0) := by
      simpa using hd.hasFDerivAt
    exact hh.comp_hasDerivAt 0 hl
  have hd := (line G hg).unique (((line F hf).const_mul c).congr_of_eventuallyEq h)
  have h0 := h.self_of_nhds
  simp only [zero_smul] at h0
  unfold costaFirstOrderRemainder
  rw [sub_zero,hd,h0,hv]
  ring

local instance endTimeJetModule : Module ℝ CostaTimeJet := (inferInstance : NormedSpace ℝ CostaTimeJet).toModule

theorem costaEndTimePolynomial_residual (D : CostaBackground) (hd : costaChallengeIsArticleBackground D)
    {a : ℂ} (ha : a ∈ ({0,1 / 2,I / 2} : Set ℂ)) :
    ∃ d : ℂ → CostaEndTimeData, CostaLipGerm d ∧
      ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ u : ℂ → ℝ, ContDiffAt ℝ 2 u (a+w) → |u (a+w)| < 1/6 →
        costaNormalizedJetResidual D (a+w) (costaTimeJet u (a+w)) =
          costaFirstOrderRemainder (fun j => costaEndTimePolynomial (d w,j)) 0
            (costaTimeJet u (a+w)) := by
  obtain ⟨d,hl,he⟩ := costaEndTimePolynomial_flow D hd ha
  refine ⟨d,hl,?_⟩
  have hr : ∀ᶠ w in 𝓝[≠] (0 : ℂ), costaEndVerticalRegion D (a+w) := by
    filter_upwards [costaEndVerticalRegion_eventually D] with w h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl
    · simpa using h.1
    · exact h.2.1
    · exact h.2.2
  filter_upwards [he,hr] with w hw hz
  intro u hu hs
  have hk := costaArticleSectionKernel_smooth D hd hz.1 hz.2.1 0
  have hf : ContDiffAt ℝ ∞ (costaArticleScalarJet (costaArticleSectionKernel D) (a+w)) 0 :=
    (costaArticleScalarJet_smooth _ hz.1 hk).comp (0 : CostaTimeJet)
      ((contDiffAt_const (c := a+w)).prodMk contDiffAt_id)
  have hg : ContDiff ℝ ∞ (fun j => costaEndTimePolynomial (d w,j)) :=
    costaEndTimePolynomial_smooth.comp (contDiff_const.prodMk contDiff_id)
  refine line_remainder _ _ _ _ (hf.differentiableAt (by simp))
    (hg.differentiable (by simp) _) ?_ (hw u hu hs).symm
  have ht : ContinuousAt (fun t : ℝ => |t * u (a+w)|) 0 := by fun_prop
  filter_upwards [ht.eventually (gt_mem_nhds (show |(0 : ℝ) * u (a+w)| < 1/6 by norm_num))]
    with t h
  rw [← costaTimeJet_smul]
  exact (hw (t • u) (contDiffAt_const.smul hu) h).symm

end SteklovLean.Costa
