module

public import SteklovLean.Costa.CatenoidExteriorGraph
public import SteklovLean.Costa.GaussNormalPlanarExtension
public import SteklovLean.Costa.MeridianFlowEquivariance
public import SteklovLean.Costa.PlanarExteriorGraph

@[expose] public section

/-! Actual Gauss-normal limits and the article's positive vertical speed on
the three Costa graph ends. -/
noncomputable section
namespace SteklovLean.Costa

open Filter Bornology
open scoped Topology

lemma costaGaussNormal_half :
    costaGaussNormal (1 / 2 : ℂ) = costaVerticalUnitDirection := by
  change stereographicNormal costaA.re (wpPrime (1 / 2 : ℂ)) = _
  rw [wpPrime_half]
  ext j
  fin_cases j <;> simp [stereographicNormal, costaVerticalUnitDirection,
    costaAmbientCoordinates,
    ne_of_gt costaA_re_pos]

lemma costaGaussNormal_I_half :
    costaGaussNormal (Complex.I / 2) = costaVerticalUnitDirection := by
  change stereographicNormal costaA.re (wpPrime (Complex.I / 2)) = _
  rw [wpPrime_I_half]
  ext j
  fin_cases j <;> simp [stereographicNormal, costaVerticalUnitDirection,
    costaAmbientCoordinates,
    ne_of_gt costaA_re_pos]

/-- At the planar puncture, the actual oriented normal extends smoothly to the
downward vertical unit vector. -/
theorem tendsto_costaGaussNormal_planarEnd :
    Tendsto costaGaussNormal (𝓝[≠] (0 : ℂ))
      (𝓝 (-costaVerticalUnitDirection)) := by
  have hlim := contDiffAt_costaPlanarGaussNormalExtension.continuousAt.tendsto
    |>.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0)
  rw [costaPlanarGaussNormalExtension_zero] at hlim
  have hvec : WithLp.toLp 2 ![0, 0, -1] = -costaVerticalUnitDirection := by
    ext j
    fin_cases j <;> simp [costaVerticalUnitDirection, costaAmbientCoordinates]
  rw [hvec] at hlim
  exact hlim.congr' costaPlanarGaussNormalExtension_germ

/-- The actual normal converges to the upward normal along the lower
catenoidal graph parametrization. -/
theorem tendsto_costaGaussNormal_lowerEndGraph :
    Tendsto (fun u : ℂ => costaGaussNormal (1 / 2 + costaHalfGraphDisplacement u))
      (cobounded ℂ) (𝓝 costaVerticalUnitDirection) := by
  have hparam : Tendsto (fun u : ℂ => (1 / 2 : ℂ) + costaHalfGraphDisplacement u)
      (cobounded ℂ) (𝓝 (1 / 2 : ℂ)) := by
    have hdisp : Tendsto costaHalfGraphDisplacement (cobounded ℂ) (𝓝 (0 : ℂ)) :=
      tendsto_costaHalfGraphDisplacement.mono_right nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.add hdisp
  have hlim :=
    (contDiffAt_costaGaussNormal_of_nonlattice half_not_mem_squareLattice).continuousAt.tendsto
      |>.comp hparam
  rw [costaGaussNormal_half] at hlim
  exact hlim

/-- The actual normal converges to the upward normal along the upper
catenoidal graph parametrization. -/
theorem tendsto_costaGaussNormal_upperEndGraph :
    Tendsto (fun u : ℂ => costaGaussNormal (costaUpperGraphParameter u))
      (cobounded ℂ) (𝓝 costaVerticalUnitDirection) := by
  have hlim :=
    (contDiffAt_costaGaussNormal_of_nonlattice I_half_not_mem_squareLattice).continuousAt.tendsto
      |>.comp tendsto_costaUpperGraphParameter
  rw [costaGaussNormal_I_half] at hlim
  exact hlim

/-- The exact article-theta readings along the three actual graph
parametrizations. -/
def costaArticlePlanarEndTheta (u : ℂ) : ℝ :=
  inner ℝ (-costaVerticalUnitDirection)
    (costaGaussNormal (costaPlanarGraphParameter u))

def costaArticleLowerEndTheta (u : ℂ) : ℝ :=
  inner ℝ costaVerticalUnitDirection
    (costaGaussNormal (1 / 2 + costaHalfGraphDisplacement u))

def costaArticleUpperEndTheta (u : ℂ) : ℝ :=
  inner ℝ costaVerticalUnitDirection
    (costaGaussNormal (costaUpperGraphParameter u))


theorem tendsto_costaArticlePlanarEndTheta :
    Tendsto costaArticlePlanarEndTheta (cobounded ℂ) (𝓝 1) := by
  change Tendsto (fun u : ℂ => inner ℝ (-costaVerticalUnitDirection)
    (costaGaussNormal (costaPlanarGraphParameter u))) (cobounded ℂ) (𝓝 1)
  have hunit : inner ℝ costaVerticalUnitDirection costaVerticalUnitDirection = 1 := by
    have hcoord : costaVerticalUnitDirection 2 = 1 := by
      simp [costaVerticalUnitDirection, costaAmbientCoordinates]
    rw [costaVerticalUnitDirection_inner, hcoord]
  have hval : inner ℝ (-costaVerticalUnitDirection) (-costaVerticalUnitDirection) = 1 := by
    rw [inner_neg_left, inner_neg_right, hunit]
    norm_num
  have hc : ContinuousAt (fun x : CostaAmbient =>
      inner ℝ (-costaVerticalUnitDirection) x) (-costaVerticalUnitDirection) := by
    fun_prop
  have h := hc.tendsto.comp
    (tendsto_costaGaussNormal_planarEnd.comp tendsto_costaPlanarGraphParameter)
  rw [hval] at h
  change Tendsto (fun u : ℂ => inner ℝ (-costaVerticalUnitDirection)
    (costaGaussNormal (costaPlanarGraphParameter u))) (cobounded ℂ) (𝓝 1) at h
  exact h

theorem tendsto_costaArticleLowerEndTheta :
    Tendsto costaArticleLowerEndTheta (cobounded ℂ) (𝓝 1) := by
  change Tendsto (fun u : ℂ => inner ℝ costaVerticalUnitDirection
    (costaGaussNormal (1 / 2 + costaHalfGraphDisplacement u)))
    (cobounded ℂ) (𝓝 1)
  have hunit : inner ℝ costaVerticalUnitDirection costaVerticalUnitDirection = 1 := by
    have hcoord : costaVerticalUnitDirection 2 = 1 := by
      simp [costaVerticalUnitDirection, costaAmbientCoordinates]
    rw [costaVerticalUnitDirection_inner, hcoord]
  have hc : ContinuousAt (fun x : CostaAmbient =>
      inner ℝ costaVerticalUnitDirection x) costaVerticalUnitDirection := by
    fun_prop
  have h := hc.tendsto.comp tendsto_costaGaussNormal_lowerEndGraph
  rw [hunit] at h
  change Tendsto (fun u : ℂ => inner ℝ costaVerticalUnitDirection
    (costaGaussNormal (1 / 2 + costaHalfGraphDisplacement u)))
    (cobounded ℂ) (𝓝 1) at h
  exact h

theorem tendsto_costaArticleUpperEndTheta :
    Tendsto costaArticleUpperEndTheta (cobounded ℂ) (𝓝 1) := by
  change Tendsto (fun u : ℂ => inner ℝ costaVerticalUnitDirection
    (costaGaussNormal (costaUpperGraphParameter u))) (cobounded ℂ) (𝓝 1)
  have hunit : inner ℝ costaVerticalUnitDirection costaVerticalUnitDirection = 1 := by
    have hcoord : costaVerticalUnitDirection 2 = 1 := by
      simp [costaVerticalUnitDirection, costaAmbientCoordinates]
    rw [costaVerticalUnitDirection_inner, hcoord]
  have hc : ContinuousAt (fun x : CostaAmbient =>
      inner ℝ costaVerticalUnitDirection x) costaVerticalUnitDirection := by
    fun_prop
  have h := hc.tendsto.comp tendsto_costaGaussNormal_upperEndGraph
  rw [hunit] at h
  change Tendsto (fun u : ℂ => inner ℝ costaVerticalUnitDirection
    (costaGaussNormal (costaUpperGraphParameter u))) (cobounded ℂ) (𝓝 1) at h
  exact h

/-- Uniformly beyond one radius, all three actual Costa graph ends have
article normal speed strictly greater than `3/4`; each witness retains its
regular Weierstrass parameter and exact Euclidean graph position. -/
theorem exists_costaArticleEndGraph_theta_gt_three_quarters :
    ∃ R : ℝ, 0 < R ∧ ∀ u : ℂ, R ≤ ‖u‖ →
      costaPlanarGraphParameter u ∈ costaRegularParameters ∧
        costaEuclideanCover (costaPlanarGraphParameter u) =
          WithLp.toLp 2 ![u.re, u.im, costaPlanarGraphHeight u] ∧
        3 / 4 < costaArticlePlanarEndTheta u ∧
      1 / 2 + costaHalfGraphDisplacement u ∈ costaRegularParameters ∧
        costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u) =
          WithLp.toLp 2 ![u.re, u.im, costaHalfGraphHeight u] ∧
        3 / 4 < costaArticleLowerEndTheta u ∧
      costaUpperGraphParameter u ∈ costaRegularParameters ∧
        costaEuclideanCover (costaUpperGraphParameter u) =
          WithLp.toLp 2 ![u.re, u.im, costaUpperGraphHeight u] ∧
        3 / 4 < costaArticleUpperEndTheta u := by
  have hp := costaPlanarGraphParameter_eventually_regular
  have hppos := costaPlanarGraph_eventually_position
  have hptheta := (tendsto_order.mp tendsto_costaArticlePlanarEndTheta).1
    (3 / 4 : ℝ) (by norm_num)
  have hl := costaHalfGraphDisplacement_eventually_regular
  have hlpos := costaHalfGraph_eventually_position
  have hltheta := (tendsto_order.mp tendsto_costaArticleLowerEndTheta).1
    (3 / 4 : ℝ) (by norm_num)
  have hu := costaUpperGraphParameter_eventually_regular
  have hupos := costaUpperGraph_eventually_position
  have hutheta := (tendsto_order.mp tendsto_costaArticleUpperEndTheta).1
    (3 / 4 : ℝ) (by norm_num)
  have hall := hp.and (hppos.and (hptheta.and
    (hl.and (hlpos.and (hltheta.and (hu.and (hupos.and hutheta)))))))
  obtain ⟨r, _, hr⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).mem_iff.mp hall
  refine ⟨max r 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro u huR
  have huv : r ≤ ‖u‖ := (le_max_left _ _).trans huR
  have h0 := hr huv
  have hp := h0.1
  have h1 := h0.2
  have hppos := h1.1
  have h2 := h1.2
  have hptheta := h2.1
  have h3 := h2.2
  have hl := h3.1
  have h4 := h3.2
  have hlpos := h4.1
  have h5 := h4.2
  have hltheta := h5.1
  have h6 := h5.2
  have hu := h6.1
  have h7 := h6.2
  have hupos := h7.1
  have hutheta := h7.2
  exact ⟨hp, hppos, hptheta, hl, hlpos, hltheta, hu, hupos, hutheta⟩

end SteklovLean.Costa
