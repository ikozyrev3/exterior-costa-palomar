module

public import SteklovLean.Costa.FlowHeightBounds
public import SteklovLean.Costa.FlowHeightEquation

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

def costaHeightCoefficients (K : ℂ × ℝ → Space) (u : ℂ → ℝ) (x : ℂ) : ℝ × ℝ × ℝ :=
  let A := fderiv ℝ K (x,u x)
  let l := fderiv ℝ u x
  let a := A (flowJetTangent l 1)
  let b := A (flowJetTangent l I)
  (⟪b,b⟫,-⟪a,b⟫,⟪a,a⟫)


theorem costaHeightCoefficients_regular (K : ℂ × ℝ → Space) (u : ℂ → ℝ) (x : ℂ)
    (hk : ContDiffAt ℝ ∞ K (x,u x)) (hu : ContDiffAt ℝ 2 u x) :
    ContDiffAt ℝ 1 (costaHeightCoefficients K u) x := by
  have hA := (hk.fderiv_right (m := 1) (by simp)).comp (f := fun y => (y,u y)) x
    (contDiffAt_id.prodMk (hu.of_le (by norm_num)))
  have ht (v : ℂ) : ContDiffAt ℝ 1
      (fun y => fderiv ℝ K (y,u y) (flowJetTangent (fderiv ℝ u y) v)) x :=
    hA.clm_apply (contDiffAt_const.prodMk
      ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const))
  exact ((ht I).inner ℝ (ht I)).prodMk
    (((ht 1).inner ℝ (ht I)).neg.prodMk ((ht 1).inner ℝ (ht 1)))

theorem costaArticle_height_matrix_bounds (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    {x : ℂ} (hx : x ∈ costaRegularParameters) (hn : costaEuclideanCover x ≠ 0)
    (u : ℂ → ℝ) (hu : ContDiffAt ℝ 2 u x) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ ξ : ℝ × ℝ,
      let q := costaHeightCoefficients (costaArticleSectionKernel D) u y
      let Q := q.1 * ξ.1^2 + 2*q.2.1*ξ.1*ξ.2 + q.2.2 * ξ.2^2
      c * (ξ.1^2 + ξ.2^2) ≤ Q ∧ Q ≤ C * (ξ.1^2 + ξ.2^2) := by
  obtain ⟨c,C,hc,hC,hb⟩ := costaArticle_height_local_bounds D ha hx hn (u x)
  have hg : ContinuousAt (fun y => (y,u y)) x := continuousAt_id.prodMk hu.continuousAt
  have hl := (hu.fderiv_right (m := 1) (by norm_num)).continuousAt.norm
  let L := ‖fderiv ℝ u x‖ + 1
  have hL : 1 ≤ L := le_add_of_nonneg_left (norm_nonneg _)
  have hpos : 0 < L := by linarith
  refine ⟨c,C*L^2,hc,by positivity,?_⟩
  filter_upwards [hg.eventually hb,hl.eventually (gt_mem_nhds
    (show ‖fderiv ℝ u x‖ < L by unfold L; linarith))] with y hy hly
  obtain ⟨n,_,hnorm,he⟩ := hy (fderiv ℝ u y)
  intro ξ q Q
  let v := ξ.1 • reCLM + ξ.2 • imCLM
  have h := he 0 v
  dsimp only at h
  rw [costaHeight_decompose] at h
  simp only [map_add,map_smul,hnorm,smul_eq_mul,mul_one,
    add_sub_cancel_left] at h
  have hv : v 1 = ξ.1 := by simp [v]
  have hw : v I = ξ.2 := by simp [v]
  simp only [costaHeightPrincipal,ContinuousLinearMap.smulRight_apply,smul_eq_mul,
    hv,hw,smul_apply,add_apply,zero_apply,zero_add] at h
  have hmax : max 1 ‖fderiv ℝ u y‖ ≤ L := max_le hL (le_of_lt hly)
  have hupper := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmax 2) hC.le)
    (show 0 ≤ ξ.1^2 + ξ.2^2 by positivity)
  dsimp only [Q,q,costaHeightCoefficients]
  constructor <;> linarith only [h.1,h.2,hupper]

theorem costaArticle_height_coefficients (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource H ε hε α)
    (x : costaPhysicalHoleInteriorLift ε) (hx : x.val ∈ costaRegularParameters) :
    let F := costaHeightCoefficients (costaArticleSectionKernel D) (costaTimeReading H ε hε α u)
    ∃ r M c C : ℝ, ∃ B : ℝ≥0, 0 < r ∧ 0 < M ∧ 0 < c ∧ 0 < C ∧
      ∀ a : ℂ, ‖a‖ ≤ r →
        LipschitzOnWith B (fun y => F (y+a)) (closedBall x.val r) ∧
        ∀ y ∈ closedBall x.val r, ‖F (y+a)‖ ≤ M ∧ ∀ ξ : ℝ × ℝ,
          let q := F (y+a)
          let Q := q.1 * ξ.1^2 + 2*q.2.1*ξ.1*ξ.2 + q.2.2 * ξ.2^2
          c * (ξ.1^2 + ξ.2^2) ≤ Q ∧ Q ≤ C * (ξ.1^2 + ξ.2^2) := by
  intro F
  have hn := costaMeridian_lift_nonzero D ha H ε hε x hx
  have hu := (costaPhysicalHoleWeightedSource_contDiffOn H ε hε α u).contDiffAt
    ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds x.property)
  have hd : ContDiffAt ℝ 1 F x.val := costaHeightCoefficients_regular _ _ _
    (costaArticleSectionKernel_smooth D ha hx hn _) hu
  obtain ⟨B,T,hT,hB⟩ := hd.exists_lipschitzOnWith
  obtain ⟨c,C,hc,hC,he⟩ := costaArticle_height_matrix_bounds D ha hx hn
    (costaTimeReading H ε hε α u) hu
  have hm := hd.continuousAt.norm.eventually (gt_mem_nhds
    (show ‖F x.val‖ < ‖F x.val‖ + 1 by linarith))
  obtain ⟨s,hs,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((eventually_mem_set.mpr hT).and (hm.and he) : ∀ᶠ _ in 𝓝 x.val, _)
  refine ⟨s/2,‖F x.val‖+1,c,C,B,by positivity,by positivity,hc,hC,?_⟩
  intro a ha'
  have hb (y : ℂ) (hy : y ∈ closedBall x.val (s/2)) : y+a ∈ closedBall x.val s := by
    rw [mem_closedBall] at hy ⊢
    apply (dist_triangle _ y _).trans
    rw [dist_eq_norm,add_sub_cancel_left]
    linarith
  constructor
  · apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    simpa using hB.dist_le_mul _ (hsub (hb y hy)).1 _ (hsub (hb z hz)).1
  intro y hy
  exact ⟨le_of_lt (hsub (hb y hy)).2.1,(hsub (hb y hy)).2.2⟩

end SteklovLean.Costa
