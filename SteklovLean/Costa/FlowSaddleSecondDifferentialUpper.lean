module

public import SteklovLean.Costa.FlowSaddleSecondDifferentialLipschitz

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal RealInnerProductSpace
set_option maxHeartbeats 4000000
local instance localInstance_c29f9643_1 : NormedAddCommGroup ((ℂ × ℝ) →L[ℝ] (ℂ × ℝ) →L[ℝ] CostaAmbient) := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_c29f9643_2 : NormedSpace ℝ ((ℂ × ℝ) →L[ℝ] (ℂ × ℝ) →L[ℝ] CostaAmbient) := ContinuousLinearMap.toNormedSpace

/-- A common pointwise bound for second derivatives of the actual
rescaled saddle sections. -/
theorem costaSaddleSection_secondDifferential_uniform_upper :
    ∃ M > 0, ∃ δ > 0, ∀ r : ℝ, 0 < r → r ≤ δ →
      ∀ y ∈ costaSaddleAnnulus, ∀ t : ℝ, |t| ≤ δ →
      ‖fderiv ℝ (fderiv ℝ (costaSaddleSection r)) (y,t)‖ ≤ M := by
  let A := fun p : ℝ × ℂ × ℝ =>
    fderiv ℝ (fderiv ℝ (fun q => costaSaddleExtendedSection (p.1,q))) (p.2.1,p.2.2)
  have hne : costaSaddleAnnulus.Nonempty := by
    refine ⟨1,?_⟩
    norm_num [costaSaddleAnnulus]
  have hcont : ContinuousOn (fun y : ℂ => ‖A (0,y,0)‖) costaSaddleAnnulus := by
    intro y hy
    have hy0 : y ≠ 0 := fun h => costaSaddleAnnulus_avoids (h ▸ hy)
    have hh := ((costaSaddleExtendedSection_secondDifferential_smooth hy0).continuousAt).comp
      (f := fun z : ℂ => ((0 : ℝ),z,(0 : ℝ))) (by fun_prop)
    exact hh.norm.continuousWithinAt
  obtain ⟨y₀,hy₀,hmax⟩ := costaSaddleAnnulus_compact.exists_isMaxOn hne hcont
  let M := ‖A (0,y₀,0)‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let S := ({0} : Set ℝ) ×ˢ (costaSaddleAnnulus ×ˢ ({0} : Set ℝ))
  have hs : IsCompact S := isCompact_singleton.prod (costaSaddleAnnulus_compact.prod isCompact_singleton)
  let U := {p : ℝ × ℂ × ℝ | p.1 ≠ 0 → ‖fderiv ℝ (fderiv ℝ (costaSaddleSection p.1)) (p.2.1,p.2.2)‖ ≤ M}
  have hsu : S ⊆ interior U := by
    rintro ⟨r,y,t⟩ ⟨hr,hy,ht⟩
    change r = 0 at hr
    change t = 0 at ht
    subst r t
    have hy0 : y ≠ 0 := fun h => costaSaddleAnnulus_avoids (h ▸ hy)
    apply mem_interior_iff_mem_nhds.mpr
    have hA := ((costaSaddleExtendedSection_secondDifferential_smooth hy0).continuousAt).eventually
      (Metric.ball_mem_nhds (A (0,y,0)) zero_lt_one)
    have hgerm := (show ContinuousAt (fun p : ℝ × ℂ × ℝ => (p.1,p.2.1)) (0,y,0) by
      fun_prop).eventually (costaSaddleExtendedSection_germ y)
    filter_upwards [hA,hgerm] with p hp hg
    intro hr
    have hd := ((hg hr p.2.2).fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
    have hdist : ‖A p - A (0,y,0)‖ ≤ 1 := by
      simpa [Metric.mem_ball,dist_eq_norm] using (Metric.mem_ball.mp hp).le
    have hm := hmax hy
    change ‖A (0,y,0)‖ ≤ ‖A (0,y₀,0)‖ at hm
    have hnorm : ‖A p‖ ≤ M := by
      dsimp [M]
      linarith [norm_sub_norm_le (A p) (A (0,y,0))]
    simpa [A,hd] using hnorm
  obtain ⟨δ,hδ,hδU⟩ := hs.exists_cthickening_subset_open (isOpen_interior (s := U)) hsu
  refine ⟨M,hM,δ,hδ,?_⟩
  intro r hr hrδ y hy t ht
  have hdist : dist (r,y,t) (0,y,0) ≤ δ := by
    simp only [Prod.dist_eq,dist_self,dist_zero_right,Real.norm_eq_abs]
    exact max_le (by simpa [abs_of_pos hr] using hrδ) (max_le hδ.le ht)
  have hp : (r,y,t) ∈ U := interior_subset (hδU (mem_cthickening_of_dist_le _
    (0,y,0) δ S ⟨rfl,hy,rfl⟩ hdist))
  exact hp hr.ne'


/-- The center weight times the actual article-kernel second differential
has a uniform norm bound near the saddle. -/
theorem costaArticleSectionKernel_scaledSecondDifferential_near_saddle_uniform_upper
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) :
    ∃ M > 0, ∃ δ > 0, ∀ (ε : ℝ) (hε : 0 < ε)
      (u : CostaPhysicalHoleWeightedSource H ε hε α),
      ‖u‖ ≤ δ → ∀ p : CostaPhysicalHoleCarrier ε, costaPhysicalHoleWeight H ε p < δ →
      ∀ z : ℂ, costaTorusProjection z = p.val →
      ‖(costaPhysicalHoleWeight H ε p) • fderiv ℝ (fderiv ℝ (costaArticleSectionKernel D))
        (z,(costaCarrierTimeJet H ε hε α u p).1)‖ ≤ M := by
  obtain ⟨c,hc,h⟩ := costaSaddleAnnulus_lift H D
  obtain ⟨M,hM,s,hs,hg⟩ := costaSaddleSection_secondDifferential_uniform_upper
  let L : ℝ := 2 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap H) : ℝ)
  have hl : 0 < L := by unfold L; positivity
  refine ⟨M,hM,min c (min s (s/L)),by positivity,?_⟩
  intro ε hε u hu p hp z hz
  let r := costaPhysicalHoleWeight H ε p
  have hr : 0 < r := costaPhysicalHoleWeight_pos H ε hε p
  have hpball : p ∈ Metric.ball p (r / (8 * Real.pi)) := Metric.mem_ball_self (by positivity)
  obtain ⟨y,hy,he,_,hreg,hx,hi,_⟩ := h ε hε p (lt_min_iff.mp hp).1 p hpball
  have hsource : L * ‖u‖ ≤ s := by
    rw [mul_comm]
    exact (le_div_iff₀ hl).mp (le_min_iff.mp (le_min_iff.mp hu).2).2
  have hj := (costaCarrierTimeJet_scaled_bound H ε hε α u p p hpball).trans hsource
  let j := costaCarrierTimeJet H ε hε α u p
  have ht : |j.1/r| ≤ s := by
    have hh := norm_fst_le (costaSaddleJet r j)
    change ‖j.1/r‖ ≤ ‖costaSaddleJet r j‖ at hh
    exact (by simpa [Real.norm_eq_abs,abs_div] using hh.trans hj)
  have hbound := hg r hr (lt_min_iff.mp (lt_min_iff.mp hp).2).1.le y hy (j.1/r) ht
  have heg := costaSaddleSection_germ D ha hr (y,j.1/r) hreg hx hi
  have hk : ContDiffAt ℝ 2 (costaArticleSectionKernel D) ((omega,0) + r • (y,j.1/r)) := by
    change ContDiffAt ℝ 2 _ (omega + r • y,0+r*(j.1/r))
    exact (costaArticleSectionKernel_smooth D ha hreg hx _).of_le (by simp)
  have hd := (costaDilation_derivatives (costaArticleSectionKernel D) (omega,0) (y,j.1/r) hr hk).2
  have hp' : ((omega,0) + r • (y,j.1/r) : ℂ × ℝ) = (omega + r • y,j.1) := by
    refine Prod.ext rfl ?_
    change 0 + r * (j.1/r) = j.1
    rw [zero_add,mul_div_cancel₀ _ hr.ne']
  rw [(heg.fderiv (𝕜 := ℝ)).fderiv_eq,hd,hp'] at hbound
  rw [costaArticleSectionKernel_secondDifferential_period D (hz.trans he.symm)]
  exact hbound


end SteklovLean.Costa
