module

public import SteklovLean.Costa.FlowHeightSymbol
public import SteklovLean.Costa.FlowResidualContinuity
public import SteklovLean.Costa.FlowSectionEllipticity

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1400000

theorem costaSection_local_bounds (A : ℂ × ℝ →L[ℝ] Space) (hi : Function.Injective A) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ B in 𝓝 A, ∀ w : ℂ × ℝ,
      c * ‖w‖ ≤ ‖B w‖ ∧ ‖B w‖ ≤ C * ‖w‖ := by
  obtain ⟨K,hK,h⟩ := A.injective_iff_antilipschitz.mp hi
  have hk : 0 < (K : ℝ) := hK
  let c := (K : ℝ)⁻¹ / 2
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,‖A‖ + 1,hc,by positivity,?_⟩
  filter_upwards [Metric.ball_mem_nhds A hc,Metric.ball_mem_nhds A one_pos] with B hb hd
  rw [Metric.mem_ball,dist_eq_norm] at hb hd
  intro w
  have h0 := h.le_mul_dist w 0
  rw [map_zero,dist_zero_right,dist_zero_right] at h0
  have h1 : c * ‖w‖ + c * ‖w‖ ≤ ‖A w‖ := by
    rw [← add_mul,show c+c = (K:ℝ)⁻¹ by unfold c; ring,inv_mul_le_iff₀ hk]
    exact h0
  have h2 : ‖B w - A w‖ ≤ c * ‖w‖ :=
    ((B-A).le_opNorm w).trans (mul_le_mul_of_nonneg_right hb.le (norm_nonneg _))
  constructor
  · linarith [norm_sub_norm_le (A w) (B w),norm_sub_rev (B w) (A w)]
  · exact (B.le_opNorm w).trans (mul_le_mul_of_nonneg_right
      (by linarith [norm_sub_norm_le B A]) (norm_nonneg _))

theorem costaHeight_rotated_norm (l ξ : ℂ →L[ℝ] ℝ) :
    let w := ξ 1 • flowJetTangent l I - ξ I • flowJetTangent l 1
    ‖w.1‖ ^ 2 = (ξ 1)^2 + (ξ I)^2 ∧
    ‖w‖ ≤ max 1 ‖l‖ * ‖w.1‖ := by
  intro w
  have hw : w.2 = l w.1 := by
    change ξ 1 * l I - ξ I * l 1 = l (ξ 1 • I - ξ I • (1:ℂ))
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  constructor
  · change ‖ξ 1 • I - ξ I • (1:ℂ)‖ ^ 2 = _
    simp [Complex.sq_norm,Complex.normSq_apply]
    ring
  · rw [Prod.norm_def,hw,max_mul_of_nonneg _ _ (norm_nonneg _),one_mul]
    exact max_le_max le_rfl (l.le_opNorm _)

theorem costaArticle_height_local_bounds (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    {z : ℂ} (hz : z ∈ costaRegularParameters) (hx : costaEuclideanCover z ≠ 0) (t : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ p in 𝓝 (z,t),
      let K := costaArticleSectionKernel D
      let A := fderiv ℝ K p
      let H := fderiv ℝ (fderiv ℝ K) p
      ∀ l : ℂ →L[ℝ] ℝ, ∃ n : Space →L[ℝ] ℝ,
        (∀ v, n (A (flowJetTangent l v)) = 0) ∧ n (A (0,1)) = 1 ∧
        ∀ (U : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (ξ : ℂ →L[ℝ] ℝ),
          let Δ := n (flowCurvatureJet 1 I A H l (U + ξ.smulRight ξ)) -
            n (flowCurvatureJet 1 I A H l U)
          c * ((ξ 1)^2 + (ξ I)^2) ≤ Δ ∧
          Δ ≤ C * (max 1 ‖l‖)^2 * ((ξ 1)^2 + (ξ I)^2) := by
  have hi := costaArticleSectionKernel_injective D ha hz hx t
  obtain ⟨c,C,hc,hC,hb⟩ := costaSection_local_bounds _ hi
  have hcont := ((costaArticleSectionKernel_smooth D ha hz hx t).fderiv_right
    (m := ∞) (by simp)).continuousAt
  refine ⟨c^2,C^2,by positivity,by positivity,?_⟩
  filter_upwards [hcont.eventually hb, hcont.eventually
    (ContinuousLinearMap.isOpen_injective.eventually_mem hi)] with p hp hpi
  intro K A H l
  have hs : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap)
      (by simp [Module.finrank_prod])).mp hpi
  let B := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hpi)
    (LinearMap.range_eq_top.mpr hs)
  refine ⟨costaHeightCovector B l,?_,?_,?_⟩
  · intro v
    exact (costaHeightCovector_apply B l (flowJetTangent l v)).trans (sub_self _)
  · exact (costaHeightCovector_apply B l (0,1)).trans (by simp)
  intro U ξ Δ
  let w := ξ 1 • flowJetTangent l I - ξ I • flowJetTangent l 1
  have he : Δ = ‖A w‖ ^ 2 := by
    have h := costaHeight_symbol B H l U ξ
    rw [← map_smul,← map_smul,← map_sub B] at h
    exact h
  obtain ⟨heq,hw⟩ := costaHeight_rotated_norm l ξ
  change ‖w.1‖ ^ 2 = _ at heq
  rw [he,← heq,← mul_pow,← mul_pow,← mul_pow]
  constructor
  · exact pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_left (norm_fst_le w) hc.le).trans (hp w).1) _
  · rw [mul_assoc]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hp w).2.trans
      (mul_le_mul_of_nonneg_left hw hC.le)) _

end SteklovLean.Costa
