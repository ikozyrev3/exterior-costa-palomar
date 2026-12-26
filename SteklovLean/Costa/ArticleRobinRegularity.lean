module

public import SteklovLean.Costa.ArticleRobinVolume

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set Metric Filter InnerProductSpace Laplacian
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1500000

def CostaArticleHolderOn {X : Type} [MetricSpace X] (α : ℝ≥0) (s : Set X) (f : X → ℝ) :=
  ∃ M, HolderOnWith M α f s

namespace CostaArticleHolderOn
variable {X : Type} [MetricSpace X] {s t : Set X} {α : ℝ≥0} {f g : X → ℝ}

theorem mono (hf : CostaArticleHolderOn α s f) (ht : t ⊆ s) : CostaArticleHolderOn α t f :=
  hf.imp fun _ h => h.mono ht

theorem continuousOn (hf : CostaArticleHolderOn α s f) (ha : 0 < α) : ContinuousOn f s :=
  hf.choose_spec.continuousOn ha

theorem of_bound {M : ℝ≥0} (h : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ M * dist x y ^ (α : ℝ)) :
    CostaArticleHolderOn α s f := by
  refine ⟨M,?_⟩
  intro x hx y hy
  rw [edist_dist,edist_dist,Real.dist_eq]
  simpa only [ENNReal.ofReal_mul M.coe_nonneg,ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg (dist_nonneg : 0 ≤ dist x y) α.coe_nonneg] using
    ENNReal.ofReal_le_ofReal (h x hx y hy)

theorem add (hf : CostaArticleHolderOn α s f) (hg : CostaArticleHolderOn α s g) :
    CostaArticleHolderOn α s (fun x => f x + g x) := by
  obtain ⟨M,hM⟩ := hf
  obtain ⟨N,hN⟩ := hg
  apply of_bound (M := M+N)
  intro x hx y hy
  rw [add_sub_add_comm,NNReal.coe_add,add_mul]
  simpa only [Real.dist_eq] using (abs_add_le _ _).trans
    (add_le_add (show |f x-f y| ≤ _ from by rw [← Real.dist_eq]; exact hM.dist_le hx hy)
      (show |g x-g y| ≤ _ from by rw [← Real.dist_eq]; exact hN.dist_le hx hy))

theorem mul (hf : CostaArticleHolderOn α s f) (hg : CostaArticleHolderOn α s g)
    (ha : 0 < α) (hs : IsCompact s) :
    CostaArticleHolderOn α s (fun x => f x * g x) := by
  obtain ⟨A,hA⟩ := hs.exists_bound_of_continuousOn (hf.continuousOn ha)
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn (hg.continuousOn ha)
  obtain ⟨M,hM⟩ := hf
  obtain ⟨N,hN⟩ := hg
  apply of_bound (M := A.toNNReal * N + B.toNNReal * M)
  intro x hx y hy
  have h₁ := hM.dist_le hx hy
  have h₂ := hN.dist_le hx hy
  rw [Real.dist_eq] at h₁ h₂
  have hx' : |f x| ≤ A.toNNReal := (hA x hx).trans (Real.le_coe_toNNReal A)
  have hy' : |g y| ≤ B.toNNReal := (hB y hy).trans (Real.le_coe_toNNReal B)
  rw [show f x*g x - f y*g y = f x*(g x-g y) + g y*(f x-f y) by ring,
    NNReal.coe_add,NNReal.coe_mul,NNReal.coe_mul,add_mul,mul_assoc,mul_assoc]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  gcongr

theorem const (c : ℝ) : CostaArticleHolderOn α s (fun _ => c) := by
  apply of_bound (M := 0)
  simp

theorem sub (hf : CostaArticleHolderOn α s f) (hg : CostaArticleHolderOn α s g)
    (ha : 0 < α) (hs : IsCompact s) :
    CostaArticleHolderOn α s (fun x => f x - g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((const (-1)).mul hg ha hs)

theorem of_lip {M : ℝ≥0} (hf : LipschitzOnWith M f s) (hl : α ≤ 1) (hs : IsCompact s) :
    CostaArticleHolderOn α s f := by
  have hd : ∀ x ∈ s, ∀ y ∈ s, edist x y ≤ ((Metric.diam s).toNNReal : ENNReal) := by
    intro x hx y hy
    rw [edist_dist,ENNReal.coe_nnreal_eq,Real.coe_toNNReal _ Metric.diam_nonneg]
    exact ENNReal.ofReal_le_ofReal (Metric.dist_le_diam_of_mem hs.isBounded hx hy)
  exact ⟨_,hf.holderOnWith.of_le hd hl⟩

end CostaArticleHolderOn

local notation "H" => CostaArticleHolderOn
local notation "D" => costaArticle_upperHalfDisk

variable {α : ℝ≥0} {b r : ℝ}

def CostaArticleC1On (α : ℝ≥0) (b : ℝ) (f : ℝ → ℝ) :=
  ∃ p : ℝ → ℝ, (∀ t ∈ closedBall (0 : ℝ) b, HasDerivAt f (p t) t) ∧ H α (closedBall 0 b) p

namespace CostaArticleC1On
variable {f g : ℝ → ℝ}

theorem mono (hf : CostaArticleC1On α b f) (hr : r ≤ b) : CostaArticleC1On α r f := by
  obtain ⟨p,hp,h⟩ := hf
  exact ⟨p,fun t ht => hp t (closedBall_subset_closedBall hr ht),
    h.mono (closedBall_subset_closedBall hr)⟩

theorem holder (hf : CostaArticleC1On α b f) (ha : 0 < α) (hl : α ≤ 1) :
    H α (closedBall 0 b) f := by
  obtain ⟨p,hp,h⟩ := hf
  obtain ⟨M,hM⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn (h.continuousOn ha)
  apply CostaArticleHolderOn.of_lip (M := M.toNNReal) _ hl (isCompact_closedBall _ _)
  apply (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun t ht => (hp t ht).hasDerivWithinAt)
  intro t ht
  exact (show ‖p t‖ ≤ (M.toNNReal : ℝ) from (hM t ht).trans (Real.le_coe_toNNReal M))

theorem mul (hf : CostaArticleC1On α b f) (hg : CostaArticleC1On α b g)
    (ha : 0 < α) (hl : α ≤ 1) : CostaArticleC1On α b (fun t => f t * g t) := by
  have h₁ := hf.holder ha hl
  have h₂ := hg.holder ha hl
  obtain ⟨p,hp,hp'⟩ := hf
  obtain ⟨q,hq,hq'⟩ := hg
  exact ⟨_,fun t ht => (hp t ht).mul (hq t ht),
    (hp'.mul h₂ ha (isCompact_closedBall _ _)).add (h₁.mul hq' ha (isCompact_closedBall _ _))⟩

theorem sub (hf : CostaArticleC1On α b f) (hg : CostaArticleC1On α b g)
    (ha : 0 < α) : CostaArticleC1On α b (fun t => f t - g t) := by
  obtain ⟨p,hp,hp'⟩ := hf
  obtain ⟨q,hq,hq'⟩ := hg
  exact ⟨_,fun t ht => (hp t ht).sub (hq t ht),hp'.sub hq' ha (isCompact_closedBall _ _)⟩

theorem const (c : ℝ) : CostaArticleC1On α b (fun _ => c) :=
  ⟨fun _ => 0,fun t _ => hasDerivAt_const t c,CostaArticleHolderOn.const _⟩

end CostaArticleC1On
def CostaArticleReflectedEquation (b : ℝ) (u F : ℂ → ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball 0 b →
    (∫ z in closedBall (0 : ℂ) b, Δ ψ z * u z - F z * ψ z) =
      ∫ t in closedBall (0 : ℝ) b, g t * ψ t

theorem CostaArticleReflectedEquation.mono {u F : ℂ → ℝ} {g : ℝ → ℝ}
    (he : CostaArticleReflectedEquation b u F g) (hr : r ≤ b) :
    CostaArticleReflectedEquation r u F g := by
  intro ψ hψ ht
  have h := he ψ hψ (ht.trans (ball_subset_ball hr))
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isClosed_closedBall.measurableSet
    (closedBall_subset_closedBall hr),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isClosed_closedBall.measurableSet
    (closedBall_subset_closedBall hr)] at h
  · exact h
  · intro x hx
    have hn : (x : ℂ) ∉ tsupport ψ := by
      intro h'
      exact hx.2 (by simpa [mem_closedBall] using
        (ball_subset_closedBall (ht h') : (x : ℂ) ∈ closedBall 0 r))
    rw [image_eq_zero_of_notMem_tsupport hn,mul_zero]
  · intro z hz
    have hn : z ∉ tsupport ψ := fun h' => hz.2 (ball_subset_closedBall (ht h'))
    have hzero : ψ =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hn] with x hx
      exact image_eq_zero_of_notMem_tsupport hx
    rw [(laplacian_congr_nhds hzero).eq_of_nhds,image_eq_zero_of_notMem_tsupport hn]
    simp

theorem costaArticle_robin_regular (hb : 0 < b) (hs : b ≤ 1/16) (ha : 0 < α) (hl : α < 1)
    (s : ℝ) {u F : ℂ → ℝ} {k g : ℝ → ℝ}
    (hu : H α (closedBall 0 b) u) (hf : H α (closedBall 0 b) F)
    (hk : CostaArticleC1On α b k) (hg : CostaArticleC1On α b g)
    (he : CostaArticleReflectedEquation b u F
      (fun t => 2 * k t * (s⁻¹ * u t - g t))) :
    CostaArticleC1On α (b/4) (fun t : ℝ => u t) ∧
    ContDiffOn ℝ 2 u (D (b/16)) ∧
    ∃ (P : ℂ → ℂ →L[ℝ] ℝ) (Q : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ),
      (∀ z ∈ D (b/16), HasFDerivWithinAt u (P z) (D (b/16)) z) ∧
      (∀ z ∈ D (b/16), HasFDerivWithinAt P (Q z) (D (b/16)) z) ∧
      ∃ M, HolderOnWith M α Q (D (b/16)) := by
  let Y := fun t : ℝ => u t
  let line := fun t : ℝ => 2 * k t * (s⁻¹ * Y t - g t)
  have hY : H α (closedBall 0 b) Y := by
    obtain ⟨N,hN⟩ := hu
    refine ⟨N,?_⟩
    intro x hx y hy
    have hm (t : ℝ) (ht : t ∈ closedBall 0 b) : (t : ℂ) ∈ closedBall 0 b := by
      simpa [mem_closedBall] using ht
    simpa [edist_dist,dist_eq_norm,← Complex.ofReal_sub,Y] using hN x (hm x hx) y (hm y hy)
  have hc := isCompact_closedBall (0 : ℝ) b
  have hline : H α (closedBall 0 b) line :=
    ((CostaArticleHolderOn.const 2).mul (hk.holder ha hl.le) ha hc).mul
      (((CostaArticleHolderOn.const s⁻¹).mul hY ha hc).sub (hg.holder ha hl.le) ha hc) ha hc
  obtain ⟨v,hv,heq,_⟩ := costaArticle_robin_split_regular hb hs ha hl hf.choose_spec
    (hu.continuousOn ha) (hline.continuousOn ha) he
  have hy : CostaArticleC1On α (b/4) Y :=
    costaArticle_robin_axis_C1 hb hs (by linarith : b/4 < b/2) ha hl hv heq hline.choose_spec
  have h₁ : b/4 ≤ b := by linarith
  have hline' : CostaArticleC1On α (b/4) line :=
    ((CostaArticleC1On.const 2).mul (hk.mono h₁) ha hl.le).mul
      (((CostaArticleC1On.const s⁻¹).mul hy ha hl.le).sub (hg.mono h₁) ha) ha hl.le
  obtain ⟨w,hw,heq',K,hK⟩ := costaArticle_robin_split_regular (by linarith : 0 < b/4)
    (h₁.trans hs) ha hl (hf.choose_spec.mono (closedBall_subset_closedBall h₁))
    ((hu.continuousOn ha).mono (closedBall_subset_closedBall h₁))
    ((hline.continuousOn ha).mono (closedBall_subset_closedBall h₁)) (he.mono h₁)
  obtain ⟨p,hp,N,hN⟩ := hline'
  obtain ⟨h2,hP,hQ,hM⟩ := costaArticle_robin_upper_C2 (by linarith : 0 < b/4)
    (h₁.trans hs) (by linarith : b/16 < b/4/2) ha hl hw heq' hK hp hN
  exact ⟨hy,h2,_,_,hP,hQ,hM⟩

local notation "σ" => costaArticle_fold

theorem costaArticle_fold_lipschitz : LipschitzWith 2 σ := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have he (z : ℂ) : σ z = (z.re : ℂ) + (|z.im| : ℝ) * Complex.I := by
    unfold costaArticle_fold
    split
    · rename_i h
      rw [abs_of_nonneg h,Complex.re_add_im]
    · rename_i h
      apply Complex.ext <;> simp [abs_of_neg (lt_of_not_ge h)]
  rw [he,he,dist_eq_norm,add_sub_add_comm,← sub_mul,← Complex.ofReal_sub,← Complex.ofReal_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,dist_eq_norm]
  norm_num
  have h₁ : |x.re-y.re| ≤ ‖x-y‖ := by simpa using Complex.abs_re_le_norm (x-y)
  have h₂ : |x.im-y.im| ≤ ‖x-y‖ := by simpa using Complex.abs_im_le_norm (x-y)
  linarith [abs_abs_sub_abs_le_abs_sub x.im y.im]

theorem CostaArticleConformalPatch.volume_holder {s : ℝ} {q : CostaPhysicalHoleBoundary s}
    (P : CostaArticleConformalPatch s q) (hr : r ≤ P.r)
    (ha : 0 < α) (hl : α ≤ 1) (f : C(CostaPhysicalHoleCarrier s,ℝ))
    (hf : MemHolder α f) (v : ℂ → ℝ) (hv : H α (closedBall 0 r) v) :
    let j := fun z => ‖deriv (⇑P.e) z‖ ^ 2
    let F := costaArticle_patch_reading s f P.e
    H α (closedBall (0 : ℂ) r) (fun z => j (σ z) * F (σ z) - v z * (j (σ z) *
      costaCompactifiedPotential (costaTorusProjection (P.e (σ z))))) := by
  intro j F
  let S := closedBall (0 : ℂ) r
  have hk := isCompact_closedBall (0 : ℂ) r
  have he : ContDiffOn ℝ 1 (⇑P.e) (closedBall 0 P.r) :=
    fun z hz => ((P.analytic z hz).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  have hj : ContDiffOn ℝ 1 j (closedBall 0 P.r) := by
    intro z hz
    have hd : ContDiffAt ℝ 1 (deriv (⇑P.e)) z := (P.analytic z hz).deriv.contDiffAt.restrict_scalars ℝ
    exact (hd.norm_sq (𝕜 := ℂ)).contDiffWithinAt
  obtain ⟨M,hM⟩ := he.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  obtain ⟨N,hN⟩ := hj.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  have hm : MapsTo σ S (closedBall 0 P.r) := fun z hz => (costaArticle_fold_maps P.r
    (closedBall_subset_closedBall hr hz)).1
  have hj' : H α S (j ∘ σ) := CostaArticleHolderOn.of_lip
    (hN.comp (costaArticle_fold_lipschitz.lipschitzOnWith) hm) hl hk
  have hp := costaTorusProjection_lipschitz.comp_lipschitzOnWith
    (hM.comp costaArticle_fold_lipschitz.lipschitzOnWith hm)
  have hV := (costaCompactifiedPotential_memHolder α hl).holderWith.comp_holderOnWith hp.holderOnWith
  rw [mul_one] at hV
  have hF : H α S (F ∘ σ) := by
    have hmem (z : ℂ) (hz : z ∈ S) := (P.side _ (hm hz)).mpr
      (costaArticle_fold_maps P.r (closedBall_subset_closedBall hr hz)).2
    let p : S → CostaPhysicalHoleCarrier s := fun z => ⟨_,hmem z z.property⟩
    have hpl : LipschitzWith (1 * (M * 2)) p := fun x y => hp x.property y.property
    have hh := hf.holderWith.comp hpl.holderWith
    rw [mul_one] at hh
    refine ⟨nnHolderNorm α f * (1 * (M * 2)) ^ (α : ℝ),?_⟩
    intro x hx y hy
    unfold F
    simp only [Function.comp_apply,costaArticle_patch_reading_apply _ _ _ _ (hmem x hx),
      costaArticle_patch_reading_apply _ _ _ _ (hmem y hy)]
    exact hh ⟨x,hx⟩ ⟨y,hy⟩
  exact (hj'.mul hF ha hk).sub (hv.mul (hj'.mul ⟨_,hV⟩ ha hk) ha hk) ha hk


theorem CostaArticleConformalPatch.regular_reflection {s : ℝ} {q : CostaPhysicalHoleBoundary s}
    (P : CostaArticleConformalPatch s q) (hb : 0 < b) (hs : b ≤ 1/16) (hr : b ≤ P.r)
    (ha : 0 < α) (hl : α < 1) (f : C(CostaPhysicalHoleCarrier s,ℝ))
    (hf : MemHolder α f) (v : ℂ → ℝ) (hv : H α (closedBall 0 b) v)
    (k g : ℝ → ℝ) (hk : CostaArticleC1On α b k) (hg : CostaArticleC1On α b g) :
    let j := fun z => ‖deriv (⇑P.e) z‖ ^ 2
    let F := costaArticle_patch_reading s f P.e
    CostaArticleReflectedEquation b v (fun z => j (σ z) * F (σ z) - v z * (j (σ z) *
      costaCompactifiedPotential (costaTorusProjection (P.e (σ z)))))
      (fun t => 2 * k t * (s⁻¹ * v t - g t)) →
    CostaArticleC1On α (b/4) (fun t : ℝ => v t) ∧
    ContDiffOn ℝ 2 v (D (b/16)) ∧
    ∃ (P₁ : ℂ → ℂ →L[ℝ] ℝ) (P₂ : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ),
      (∀ z ∈ D (b/16), HasFDerivWithinAt v (P₁ z) (D (b/16)) z) ∧
      (∀ z ∈ D (b/16), HasFDerivWithinAt P₁ (P₂ z) (D (b/16)) z) ∧
      ∃ M, HolderOnWith M α P₂ (D (b/16)) := by
  intro j F he
  exact costaArticle_robin_regular hb hs ha hl s hv (P.volume_holder hr ha hl.le f hf v hv) hk hg he

theorem costaArticle_robin_regular_of_chart_data (HM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
      ∀ (ha : s < costaBoundaryAtlasRadius HM) (hn : s < costaBoundaryNormalRadius HM)
        (q : CostaPhysicalHoleBoundary s), ∃ P : CostaArticleConformalPatch s q,
      ∃ a : ℝ, 0 < a ∧ a < P.r ∧ ∃ p : ℝ → CostaPhysicalHoleBoundary s, Continuous p ∧
        (∀ t, |t| ≤ a → (p t).val = costaTorusProjection (P.e t)) ∧
        ∀ (α : ℝ≥0), 0 < α → α < 1 → ∀ (m : ℝ) (hm : 0 < m)
        (hf : ∀ x : CostaPhysicalHoleBoundary s, m ≤ Real.exp (costaConformalLogFactor
          (costaPhysicalBoundaryToRegular HM s ha x)))
        (f : C(CostaPhysicalHoleCarrier s,ℝ)) (g : C(CostaPhysicalHoleBoundary s,ℝ))
        (U : costaArticlePhysicalHoleEnergyCompletion HM s hs ha hn α),
      let W := costaArticlePhysicalHoleCompletedValueL2 HM s hs ha hn α
      let Y := costaArticleCompletedTrace HM s hs ha hn α m hm hf U
      (∀ v, inner ℝ U v - (costaCompactifiedPotentialSup + 1) * inner ℝ (W U) (W v) =
        (costaArticlePhysicalHoleMixedForcing HM s hs ha hn m hm hf α (-f) g).fromCompletion v) →
      let u := costaArticle_patch_reading s (W U) P.e
      let k := fun t : ℝ => ‖deriv (⇑P.e) t‖ *
        costaArticlePhysicalHoleShiftedRobinExponential HM s hs ha (p t)
      MemHolder α f →
      (∃ d : ℝ, 0 < d ∧ CostaArticleC1On α d k ∧ CostaArticleC1On α d (g ∘ p)) →
      ∃ r : ℝ, 0 < r ∧ r < a ∧ ∃ v : ℂ → ℝ,
        (∀ᵐ z : ℂ ∂volume, z ∈ ball 0 r → u (σ z) = v z) ∧
        (∀ᵐ t : ℝ ∂volume, t ∈ ball 0 r → Y (p t) = v t) ∧
        ContDiffOn ℝ 2 v (D r) ∧
        ∃ (P₁ : ℂ → ℂ →L[ℝ] ℝ) (P₂ : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ),
          (∀ z ∈ D r, HasFDerivWithinAt v (P₁ z) (D r) z) ∧
          (∀ z ∈ D r, HasFDerivWithinAt P₁ (P₂ z) (D r) z) ∧
          ∃ M, HolderOnWith M α P₂ (D r) := by
  obtain ⟨δ,hδ,h⟩ := costaArticle_robin_subunit_holder HM
  refine ⟨δ,hδ,?_⟩
  intro s hs hd ha hn q
  obtain ⟨P,a,hpos,hlt,p,hp,hval,he⟩ := h s hs hd ha hn q
  refine ⟨P,a,hpos,hlt,p,hp,hval,?_⟩
  intro α hα hl m hm hf f g U W Y hu u k hF hdata
  obtain ⟨d,hd',hk,hg⟩ := hdata
  obtain ⟨b,hb,hba,hbs,v,hv,ht,_,_,hw,_,hH⟩ := he α hl.le m hm hf f g U hu
  let c := min d (b/32)
  have hc : 0 < c := lt_min hd' (by linarith)
  have hcd : c ≤ d := min_le_left _ _
  have hcb : c ≤ b/32 := min_le_right _ _
  obtain ⟨M,hM⟩ := hH α hα hl
  have hv' : H α (closedBall 0 c) v :=
    ⟨M,hM.mono (closedBall_subset_ball (by linarith))⟩
  have hreg := P.regular_reflection hc (by linarith) (by linarith) hα hl f hF v hv'
    k (g ∘ p) (hk.mono hcd) (hg.mono hcd)
    (CostaArticleReflectedEquation.mono (b := b/8) hw (by linarith))
  refine ⟨c/16,by linarith,by linarith,v,?_,?_,hreg.2⟩
  · filter_upwards [hv] with z hz
    exact fun h => hz (ball_subset_ball (by linarith : c/16 ≤ b/2) h)
  · filter_upwards [ht] with t ht'
    exact fun h => ht' (ball_subset_ball (by linarith : c/16 ≤ b/4) h)

end SteklovLean.Costa
