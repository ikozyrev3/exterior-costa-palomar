module

public import SteklovLean.Costa.FlowArticleJet
public import SteklovLean.Costa.GraphMeanCurvatureJetVariation

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

noncomputable section
namespace SteklovLean.Costa
open Metric Filter Set CostaChallenge
open scoped Topology ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pairPath {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : E → V) (p q a b : E) (A B : E →L[ℝ] V) (C : ℝ)
    (h : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ f (p+t • a) ∧
      DifferentiableAt ℝ f (q+t • b) ∧
      ‖(fderiv ℝ f (p+t • a) - A) a - (fderiv ℝ f (q+t • b) - B) b‖ ≤ C) :
    ‖(f (p+a) - f p - A a) - (f (q+b) - f q - B b)‖ ≤ C := by
  let g := fun (x v : E) (L : E →L[ℝ] V) (t : ℝ) => f (x+t • v) - f x - t • L v
  have hd (x v : E) (L : E →L[ℝ] V) (t : ℝ) (hf : DifferentiableAt ℝ f (x+t • v)) :
      HasDerivAt (g x v L) ((fderiv ℝ f (x+t • v) - L) v) t := by
    have hl (w : E) : HasDerivAt (fun s : ℝ => x+s • w) w t := by
      simpa using ((hasDerivAt_id' t).smul_const w).const_add x
    have hr := ((hf.hasFDerivAt.comp_hasDerivAt t (hl v)).sub_const (f x)).sub
      ((hasDerivAt_id' t).smul_const (L v))
    rw [one_smul] at hr
    exact hr
  have hm := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => ((hd p a A t (h t ht).1).sub
      (hd q b B t (h t ht).2.1)).hasDerivWithinAt)
    (fun t ht => (h t ht).2.2) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [g] using hm

theorem pairApply {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A B : E →L[ℝ] V) (a b : E) (M N : ℝ) (ha : ‖A‖ ≤ M) (hb : ‖A-B‖ ≤ N) :
    ‖A a - B b‖ ≤ M * ‖a-b‖ + N * ‖b‖ := by
  rw [show A a - B b = A (a-b) + (A-B) b by simp]
  exact (norm_add_le _ _).trans (add_le_add
    ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _)))
    (((A-B).le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))))

theorem pairGradient (f : E → ℝ) (p q a b : E) (L M : ℝ)
    (h : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ (fderiv ℝ f) (p+t • a) ∧
      DifferentiableAt ℝ (fderiv ℝ f) (q+t • b) ∧
      ‖fderiv ℝ (fderiv ℝ f) (p+t • a)‖ ≤ L ∧
      ‖fderiv ℝ (fderiv ℝ f) (p+t • a) - fderiv ℝ (fderiv ℝ f) (q+t • b)‖ ≤ M) :
    ‖(fderiv ℝ f (p+a) - fderiv ℝ f p) - (fderiv ℝ f (q+b) - fderiv ℝ f q)‖ ≤
      L * ‖a-b‖ + M * ‖b‖ := by
  simpa using pairPath (fderiv ℝ f) p q a b 0 0 (L * ‖a-b‖ + M * ‖b‖) (by
    intro t ht
    obtain ⟨hp,hq,hL,hM⟩ := h t ht
    refine ⟨hp,hq,?_⟩
    rw [sub_zero,sub_zero]
    exact pairApply _ _ _ _ _ _ hL hM)

lemma smallSmul (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x : E) :
    ‖t • x‖ ≤ ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

/-- Compare Taylor differences based at two points. The increments a,b
start at offsets x,y from the respective expansion points p,q. -/
theorem compactTaylor_pair [FiniteDimensional ℝ E] (S : Set E) (hs : IsCompact S)
    (f : E → ℝ) (hf : ∀ z ∈ S, ContDiffAt ℝ 3 f z) :
    ∃ r > 0, ∃ L ≥ 0, ∃ M ≥ 0, ∀ p ∈ S, ∀ q ∈ S, ∀ x y a b : E,
      ‖x‖ + ‖a‖ ≤ r → ‖y‖ + ‖b‖ ≤ r →
      let d := ‖x-y‖ + ‖a-b‖
      ‖(f (p+x+a) - f (p+x) - fderiv ℝ f p a) -
        (f (q+y+b) - f (q+y) - fderiv ℝ f q b)‖ ≤
        L * (‖x‖ + ‖a‖) * ‖a-b‖ +
        (L * d + M * (‖p-q‖ + d) * (‖y‖ + ‖b‖)) * ‖b‖ := by
  let U := {p | ContDiffAt ℝ 3 f p}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun p hp =>
    (show ContDiffAt ℝ 3 f p from hp).eventually (by norm_num)
  obtain ⟨r,hr,hu⟩ := hs.exists_cthickening_subset_open ho (fun z hz => hf z hz)
  let T := cthickening r S
  let D := fderiv ℝ f
  let H := fderiv ℝ D
  have hd (z) (hz : z ∈ T) : ContDiffAt ℝ 2 D z :=
    (show ContDiffAt ℝ 3 f z from hu hz).fderiv_right (by norm_num)
  have hh (z) (hz : z ∈ T) : ContDiffAt ℝ 1 H z :=
    (hd z hz).fderiv_right (by norm_num)
  have lip (G : E → E →L[ℝ] ℝ) (hg : ∀ z ∈ T, ContDiffAt ℝ 1 G z) :
      LocallyLipschitzOn T G := by
    intro z hz
    obtain ⟨C,V,hV,hC⟩ := (hg z hz).exists_lipschitzOnWith
    exact ⟨C,V,mem_nhdsWithin_of_mem_nhds hV,hC⟩
  have hT : IsCompact T := hs.cthickening
  obtain ⟨B,hB⟩ := hT.exists_bound_of_continuousOn (f := H)
    (show ContinuousOn H T from fun z hz => (hh z hz).continuousAt.continuousWithinAt)
  obtain ⟨C,hC⟩ := (lip D (fun z hz => (hd z hz).of_le (by norm_num))).exists_lipschitzOnWith_of_compact hT
  have hl : LocallyLipschitzOn T H := by
    intro z hz
    obtain ⟨K,V,hV,hK⟩ := (hh z hz).exists_lipschitzOnWith
    exact ⟨K,V,mem_nhdsWithin_of_mem_nhds hV,hK⟩
  obtain ⟨M,hM⟩ := hl.exists_lipschitzOnWith_of_compact hT
  let L := max B (C : ℝ)
  have hL : 0 ≤ L := C.coe_nonneg.trans (le_max_right _ _)
  refine ⟨r,hr,L,hL,M,M.coe_nonneg,?_⟩
  intro p hp q hq x y a b hx hy d
  have mem (z w : E) (hz : z ∈ S) (hw : ‖w‖ ≤ r) : z+w ∈ T :=
    mem_cthickening_of_dist_le _ z r S hz (by simpa [dist_eq_norm] using hw)
  apply pairPath f (p+x) (q+y) a b (D p) (D q)
  intro t ht
  let u := x+t • a
  let v := y+t • b
  have hu' : ‖u‖ ≤ ‖x‖ + ‖a‖ := norm_add_le_of_le le_rfl (smallSmul t ht a)
  have hv' : ‖v‖ ≤ ‖y‖ + ‖b‖ := norm_add_le_of_le le_rfl (smallSmul t ht b)
  have huv : ‖u-v‖ ≤ d := by
    unfold u v
    rw [add_sub_add_comm, ← smul_sub]
    exact norm_add_le_of_le le_rfl (smallSmul t ht _)
  rw [add_assoc,add_assoc q]
  refine ⟨(show ContDiffAt ℝ 3 f (p+u) from hu (mem p u hp (hu'.trans hx))).differentiableAt
    (by norm_num), (show ContDiffAt ℝ 3 f (q+v) from hu (mem q v hq (hv'.trans hy))).differentiableAt
    (by norm_num), pairApply _ _ _ _ _ _ ?_ ?_⟩
  · have hp' : p ∈ T := by simpa using mem p 0 hp (by simpa using hr.le)
    have h := hC.norm_sub_le (mem p u hp (hu'.trans hx)) hp'
    rw [add_sub_cancel_left] at h
    exact h.trans (mul_le_mul (le_max_right _ _) hu' (norm_nonneg _) hL)
  · refine (pairGradient f p q u v L (M * (‖p-q‖ + d)) ?_).trans
      (add_le_add (mul_le_mul_of_nonneg_left huv hL)
        (mul_le_mul_of_nonneg_left hv' (by unfold d; positivity)))
    intro s hs'
    have h1 := mem p _ hp ((smallSmul s hs' u).trans (hu'.trans hx))
    have h2 := mem q _ hq ((smallSmul s hs' v).trans (hv'.trans hy))
    refine ⟨(hd _ h1).differentiableAt (by norm_num), (hd _ h2).differentiableAt
      (by norm_num), (hB _ h1).trans (le_max_left _ _), (hM.norm_sub_le h1 h2).trans ?_⟩
    rw [add_sub_add_comm, ← smul_sub]
    exact mul_le_mul_of_nonneg_left (norm_add_le_of_le le_rfl
      ((smallSmul s hs' _).trans huv)) M.coe_nonneg

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 600000

private theorem fiberResidual (F : ℂ × E → ℝ) (z : ℂ)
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

def costaArticleJetResidual (D : CostaBackground) (z : ℂ) (x : CostaTimeJet) : ℝ :=
  costaFirstOrderRemainder (costaArticleScalarJet (costaArticleSectionKernel D) z) 0 x

theorem costaArticleJetResidual_pair (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (S : Set ℂ) (hs : IsCompact S) (hreg : S ⊆ costaRegularParameters)
    (hne : ∀ z ∈ S, costaEuclideanCover z ≠ 0) :
    ∃ r > 0, ∃ L ≥ 0, ∃ M ≥ 0, ∀ p ∈ S, ∀ q ∈ S, ∀ x y a b : CostaTimeJet,
      ‖x‖ + ‖a‖ ≤ r → ‖y‖ + ‖b‖ ≤ r →
      let d := ‖x-y‖ + ‖a-b‖
      let R := costaArticleJetResidual D
      ‖(R p (x+a) - R p x) - (R q (y+b) - R q y)‖ ≤
        L * (‖x‖ + ‖a‖) * ‖a-b‖ +
        (L * d + M * (‖p-q‖ + d) * (‖y‖ + ‖b‖)) * ‖b‖ := by
  let F := fun p : ℂ × CostaTimeJet => costaArticleScalarJet (costaArticleSectionKernel D) p.1 p.2
  have hf (z : ℂ) (hz : z ∈ S) : ContDiffAt ℝ 3 F (z,0) :=
    (costaArticleScalarJet_smooth _ (hreg hz)
      (costaArticleSectionKernel_data D ha (hreg hz) (hne z hz)).1).of_le (by simp)
  obtain ⟨r,hr,L,hL,M,hM,h⟩ := compactTaylor_pair (S ×ˢ ({0} : Set CostaTimeJet))
    (hs.prod isCompact_singleton) F (by
      rintro ⟨z,j⟩ ⟨hz,hj⟩
      change j = 0 at hj
      subst j
      exact hf z hz)
  refine ⟨r,hr,L,hL,M,hM,?_⟩
  intro p hp q hq x y a b hx hy d R
  unfold R costaArticleJetResidual
  rw [fiberResidual F p (hf p hp), fiberResidual F q (hf q hq)]
  have hb := h (p,0) ⟨hp,rfl⟩ (q,0) ⟨hq,rfl⟩ (0,x) (0,y) (0,a) (0,b)
    (by simpa [Prod.norm_def] using hx) (by simpa [Prod.norm_def] using hy)
  simpa only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
    max_eq_right (le_max_of_le_left (norm_nonneg _)), max_eq_left (norm_nonneg _), d] using hb

end SteklovLean.Costa
