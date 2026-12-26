module

public import SteklovLean.Costa.FlowSaddleExtension

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

noncomputable section
namespace SteklovLean.Costa
open Metric Filter Set CostaChallenge
open scoped Topology ContDiff RealInnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1400000

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem fiberResidual (F : V × E → ℝ) (z : V)
    (hf : ContDiffAt ℝ 3 F (z,0)) (v w : E) :
    costaFirstOrderRemainder (fun j => F (z,j)) 0 (v+w) -
      costaFirstOrderRemainder (fun j => F (z,j)) 0 v =
      F ((z,0)+(0,v)+(0,w)) - F ((z,0)+(0,v)) - fderiv ℝ F (z,0) (0,w) := by
  have hd := ((hf.differentiableAt (by norm_num)).hasFDerivAt.comp (0 : E)
    ((hasFDerivAt_const (𝕜 := ℝ) z (0 : E)).prodMk (hasFDerivAt_id (𝕜 := ℝ) 0))).fderiv
  change fderiv ℝ (fun j => F (z,j)) 0 = _ at hd
  unfold costaFirstOrderRemainder
  rw [sub_zero, sub_zero, map_add, hd]
  simp
  ring


theorem costaCompactFiber_taylor [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    (T : Set V) (ht : IsCompact T) (F : V × E → ℝ)
    (hf : ∀ z ∈ T, ContDiffAt ℝ 3 F (z,0)) :
    ∃ r > 0, ∃ C ≥ 0, ∀ p ∈ T, ∀ q ∈ T,
      ∀ x y a b : E, ∀ A B δ : ℝ, A ≤ r → ‖p-q‖ ≤ δ →
      ‖x‖ + ‖a‖ ≤ A → ‖y‖ + ‖b‖ ≤ A → ‖b‖ ≤ B →
      ‖x-y‖ + ‖a-b‖ ≤ A * δ → ‖a-b‖ ≤ B * δ →
      let U := fun z => costaFirstOrderRemainder (fun j => F (z,j)) 0
      ‖U q (y+b) - U q y‖ ≤ C*A*B ∧
      ‖(U p (x+a) - U p x) - (U q (y+b) - U q y)‖ ≤ C*A*B*δ := by

  obtain ⟨r,hr,L,hL,M,hM,hpair⟩ := compactTaylor_pair (T ×ˢ ({0} : Set E))
    (ht.prod isCompact_singleton) F (by
      rintro ⟨z,j⟩ ⟨hz,hj⟩
      change j = 0 at hj
      subst j
      exact hf z hz)
  let C := 2*L + M*(1+1)
  refine ⟨min r 1,by positivity,C,by unfold C; positivity,?_⟩
  intro p hp q hq x y a b A B δ hr' hd' hx hy hb hxy hab U
  have hA := (add_nonneg (norm_nonneg x) (norm_nonneg a)).trans hx
  have hB := (norm_nonneg b).trans hb
  have hδ := (norm_nonneg _).trans hd'
  obtain ⟨har,ha1⟩ := le_min_iff.mp hr'
  have pair (p q : V) (hp : p ∈ T) (hq : q ∈ T) (x y a b : E)
      (hx : ‖x‖ + ‖a‖ ≤ A) (hy : ‖y‖ + ‖b‖ ≤ A) :
      let t := ‖x-y‖ + ‖a-b‖
      ‖(U p (x+a) - U p x) - (U q (y+b) - U q y)‖ ≤
        L*(‖x‖+‖a‖)*‖a-b‖ + (L*t + M*(‖p-q‖+t)*(‖y‖+‖b‖))*‖b‖ := by
    unfold U
    rw [fiberResidual F _ (hf p hp),fiberResidual F _ (hf q hq)]
    have hh := hpair (p,0) ⟨hp,rfl⟩ (q,0) ⟨hq,rfl⟩ (0,x) (0,y) (0,a) (0,b)
      (by simpa [Prod.norm_def] using hx.trans har) (by simpa [Prod.norm_def] using hy.trans har)
    simpa [Prod.norm_def] using hh
  constructor
  · have h0 := pair q q hq hq y y b 0 hy (by simpa using
      (le_add_of_nonneg_right (norm_nonneg b)).trans hy)
    simp only [add_zero,sub_self,sub_zero,norm_zero,mul_zero] at h0
    have hl : L ≤ C := by unfold C; linarith
    exact h0.trans (by gcongr)
  · refine (pair p q hp hq x y a b hx hy).trans ?_
    have ht' := add_le_add hd' (hxy.trans (mul_le_of_le_one_left hδ ha1))
    calc
      _ ≤ L*A*(B*δ) + (L*(A*δ) + M*(δ+δ)*A)*B := by gcongr
      _ = _ := by unfold C; ring


theorem multiplierSmooth {z : ℂ} (hz : z ∈ costaRegularParameters) :
    ContDiffAt ℝ 3 costaJetMultiplier z := by
  have h : ContDiffAt ℝ 3 (fun y => fderiv ℝ costaEuclideanCover y 1) z :=
    ((contDiffAt_costaEuclideanCover hz).fderiv_right (m := 3) (by simp)).clm_apply contDiffAt_const
  apply ((h.inner ℝ h).pow 3).inv
  rw [costaEuclideanCover_conformal_metric hz]
  simpa using pow_ne_zero 3 (costaRealDifferential_length_pos hz).ne'

def costaSaddleTaylorResidual (r : ℝ) (y : ℂ) (j : CostaTimeJet) : ℝ :=
  costaJetMultiplier (omega + r • y) * costaFirstOrderRemainder (costaSaddleScalar r y) 0 j

local instance saddleTaylorModule : Module ℝ CostaTimeJet := (inferInstance : NormedSpace ℝ CostaTimeJet).toModule

open Metric in
theorem costaSaddleTaylorResidual_pair {K : Set ℂ} (hk : IsCompact K) (h0 : 0 ∉ K) :
    ∃ s > 0, ∃ r > 0, ∃ C ≥ 0, ∀ t : ℝ, 0 < t → t ≤ s → ∀ p ∈ K, ∀ q ∈ K,
      ∀ x y a b : CostaTimeJet, ∀ A B δ : ℝ, A ≤ r → ‖p-q‖ ≤ δ →
      ‖x‖ + ‖a‖ ≤ A → ‖y‖ + ‖b‖ ≤ A → ‖b‖ ≤ B →
      ‖x-y‖ + ‖a-b‖ ≤ A * δ → ‖a-b‖ ≤ B * δ →
      let U := costaSaddleTaylorResidual t
      ‖U q (y+b) - U q y‖ ≤ C*A*B ∧
      ‖(U p (x+a) - U p x) - (U q (y+b) - U q y)‖ ≤ C*A*B*δ := by
  obtain ⟨u,hu,hg⟩ := costaSaddleExtendedScalar_compact hk h0
  let z := fun p : ℝ × ℂ => omega + p.1 • p.2
  have ho := isOpen_costaRegularParameters.preimage (show Continuous z by unfold z; fun_prop)
  have hs : IsCompact (({0} : Set ℝ) ×ˢ K) := isCompact_singleton.prod hk
  obtain ⟨v,hv,hreg⟩ := hs.exists_cthickening_subset_open ho (by
    rintro ⟨t,p⟩ ⟨ht,_⟩
    change t = 0 at ht
    subst t
    simpa [z] using omega_mem_costaRegularParameters)
  let s := min u v
  let T := Icc 0 s ×ˢ K
  let F := fun w : (ℝ × ℂ) × CostaTimeJet =>
    costaJetMultiplier (z w.1) * costaSaddleExtendedScalar w
  have hG (t p) (ht : t ∈ Icc 0 s) (hp : p ∈ K) :=
    hg t (by rw [abs_of_nonneg ht.1]; exact ht.2.trans (min_le_left _ _)) p hp
  have hf (w) (hw : w ∈ T) : ContDiffAt ℝ 3 F (w,0) := by
    obtain ⟨t,p⟩ := w
    have ht : |t| ≤ v := by rw [abs_of_nonneg hw.1.1]; exact hw.1.2.trans (min_le_right _ _)
    have hz : z (t,p) ∈ costaRegularParameters := hreg
      (mem_cthickening_of_dist_le (t,p) (0,p) v _ ⟨rfl,hw.2⟩
        (by simpa [Prod.dist_eq,Real.dist_eq] using ht))
    exact ((multiplierSmooth hz).comp (f := fun x : (ℝ × ℂ) × CostaTimeJet => z x.1)
      ((t,p),0) (by unfold z; fun_prop)).mul (hG t p hw.1 hw.2).1
  obtain ⟨r,hr,C,hC,H⟩ := costaCompactFiber_taylor T (isCompact_Icc.prod hk) F hf
  refine ⟨s,by unfold s; positivity,r,hr,C,hC,?_⟩
  intro t ht hts p hp q hq x y a b A B δ ha hd hx hy hb hxy hab U
  have ht' : t ∈ Icc 0 s := ⟨ht.le,hts⟩
  have he (w : ℂ) (hw : w ∈ K) :
      costaFirstOrderRemainder (fun j => F ((t,w),j)) 0 = U w := by
    let G := fun j => costaSaddleExtendedScalar ((t,w),j)
    have hdiff : DifferentiableAt ℝ G (0 : CostaTimeJet) :=
      ((hG t w ht' hw).1.differentiableAt (by norm_num)).comp 0
        (differentiableAt_const _ |>.prodMk differentiableAt_id)
    have heq : costaSaddleScalar t w = G := (funext ((hG t w ht' hw).2 ht.ne')).symm
    funext j
    unfold U costaSaddleTaylorResidual
    rw [heq]
    change costaFirstOrderRemainder (fun k => costaJetMultiplier (z (t,w)) * G k) 0 j =
      costaJetMultiplier (z (t,w)) * costaFirstOrderRemainder G 0 j
    unfold costaFirstOrderRemainder
    rw [(hdiff.hasFDerivAt.const_mul _).fderiv]
    simp
    ring
  have h := H (t,p) ⟨ht',hp⟩ (t,q) ⟨ht',hq⟩ x y a b A B δ ha
    (by simpa [Prod.norm_def] using hd) hx hy hb hxy hab
  simpa only [he p hp,he q hq] using h

theorem costaNormalizedJetResidual_saddle_pair (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) {K : Set ℂ} (hk : IsCompact K) (h0 : 0 ∉ K) :
    ∃ s > 0, ∃ r > 0, ∃ C ≥ 0, ∀ t : ℝ, 0 < t → t ≤ s → ∀ p ∈ K, ∀ q ∈ K,
      (∀ w ∈ ({p,q} : Set ℂ), omega + t • w ∈ costaRegularParameters ∧
        costaEuclideanCover (omega + t • w) ≠ 0 ∧
        ‖costaEuclideanCover (omega + t • w)‖ < 2 * D.radius) →
      ∀ x y a b : CostaTimeJet, ∀ A B δ : ℝ,
      let J := costaSaddleJet t
      let R := fun w => costaNormalizedJetResidual D (omega + t • w)
      A ≤ r → ‖p-q‖ ≤ δ →
      ‖J x‖ + ‖J a‖ ≤ A → ‖J y‖ + ‖J b‖ ≤ A → ‖J b‖ ≤ B →
      ‖J x-J y‖ + ‖J a-J b‖ ≤ A * δ → ‖J a-J b‖ ≤ B * δ →
      t * ‖R q (y+b) - R q y‖ ≤ C*A*B ∧
      t * ‖(R p (x+a) - R p x) - (R q (y+b) - R q y)‖ ≤ C*A*B*δ := by
  obtain ⟨s,hs,r,hr,C,hC,H⟩ := costaSaddleTaylorResidual_pair hk h0
  refine ⟨s,hs,r,hr,C,hC,?_⟩
  intro t ht hts p hp q hq hg x y a b A B δ J R hA hd hx hy hb hxy hab
  have he (w : ℂ) (hw : w ∈ ({p,q} : Set ℂ)) (j : CostaTimeJet) :
      costaSaddleTaylorResidual t w (J j) = t * R w j :=
    costaSaddleScalar_residual D ha ht w (hg w hw).1 (hg w hw).2.1 (hg w hw).2.2 j
  have hadd (j k : CostaTimeJet) : J j + J k = J (j+k) := by
    simp [J,costaSaddleJet,add_div]
    exact (smul_add t j.2.2 k.2.2).symm
  have h := H t ht hts p hp q hq (J x) (J y) (J a) (J b) A B δ hA hd hx hy hb hxy hab
  simpa only [hadd,he p (by simp),he q (by simp),← mul_sub,norm_mul,Real.norm_eq_abs,
    abs_of_pos ht] using h

end SteklovLean.Costa
