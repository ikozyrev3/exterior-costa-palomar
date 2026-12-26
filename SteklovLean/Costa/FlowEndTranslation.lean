module

public import SteklovLean.Costa.ArticleCutoffFlowEndSpeed
public import SteklovLean.Costa.FlowArticleSection

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Filter
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 700000
open scoped RealInnerProductSpace Topology

def costaVerticalSectionKernel (p : ℂ × ℝ) : CostaAmbient :=
  costaEuclideanCover p.1 +
    (p.2 / ⟪costaVerticalUnitDirection,costaGaussNormal p.1⟫) • costaVerticalUnitDirection


variable (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
include ha

theorem costaArticleSectionKernel_vertical {z : ℂ} (hz : z ∈ costaRegularParameters)
    (hx : costaEuclideanCover z ≠ 0)
    (ho : 2 * D.outerRadius ≤ ‖costaArticleAmbientHorizontalPosition (costaEuclideanCover z)‖)
    (hh : |costaEuclideanCover z 2| < 1 / 2 ∨ 2 ≤ |costaEuclideanCover z 2|)
    {t : ℝ} (ht : |t| < 1 / 6) :
    costaArticleSectionKernel D (z,t) = costaVerticalSectionKernel (z,t) := by
  let X := costaEuclideanCover z
  have hp : D.position (costaSquareProjection z) = X :=
    (congrFun ha.1 _).trans (costaChallenge_position_lift hz)
  obtain ⟨s,hs,hf⟩ : ∃ s : ℝ, s ≠ 0 ∧ ∀ r : ℝ, |r| < 1 / 3 →
      D.flow r X = costaArticleVerticalPath X s r := by
    rw [ha.2.2.2.2.2.2.1]
    unfold costaArticleCutoffFlowAmbientMap
    simp only [dite_eq_left (show X ≠ 0 from hx)]
    rcases hh with h|h
    · exact ⟨-1,by norm_num,fun _ hr =>
        costaArticleCutoffFlow_eq_verticalPath_of_small_height _ _ _ _ _ _ _ hx ho h hr⟩
    · exact ⟨1,one_ne_zero,fun _ hr =>
        costaArticleCutoffFlow_eq_verticalPath_of_two_le_abs_height _ _ _ _ _ _ _ hx ho h hr⟩
  have he : (fun r => D.flow r X) =ᶠ[𝓝 0] costaArticleVerticalPath X s := by
    filter_upwards [continuous_abs.continuousAt.eventually
      (gt_mem_nhds (show |(0 : ℝ)| < 1 / 3 by norm_num))] with r hr using hf r hr
  have hd := (D.flow_ode X hx 0).unique
    ((hasDerivAt_costaArticleVerticalPath X s 0).congr_of_eventuallyEq he)
  rw [D.flow_zero X hx] at hd
  have hb := D.theta_bound (costaSquareProjection z) (by
    rw [costaChallenge_regular,costaChallenge_projection]
    exact (mem_costaRegularTorusDomain z).mpr hz)
  have hθ : D.theta (costaSquareProjection z) =
      s * ⟪costaVerticalUnitDirection,costaGaussNormal z⟫ := by
    rw [ha.2.2.2.2.2.2.2]
    dsimp only
    rw [hp, hd, real_inner_smul_left, ha.2.1]
    rfl
  have hr : |t / D.theta (costaSquareProjection z)| < 1 / 3 := by
    have hpos : 0 < D.theta (costaSquareProjection z) := by linarith
    rw [abs_div,abs_of_pos hpos,div_lt_iff₀ hpos]
    linarith
  unfold costaArticleSectionKernel costaVerticalSectionKernel
  dsimp only
  rw [hp,hf _ hr,costaArticleVerticalPath,smul_smul,hθ,mul_comm s,← div_div,
    div_mul_cancel₀ _ hs]


end SteklovLean.Costa
