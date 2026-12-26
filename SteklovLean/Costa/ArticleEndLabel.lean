module

public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import SteklovLean.Costa.ArticleRadialCutoffs
public import SteklovLean.Costa.EndExhaustion

@[expose] public section

/-! A smooth invariant ambient label is constant on neighborhoods of all three
actual Costa end graphs, with the planar and catenoidal signs required by the
article's vertical velocity. -/
noncomputable section
namespace SteklovLean.Costa

open Filter Bornology
open scoped ContDiff

/-- A global ambient realization of the article's end sign: the bounded planar
end is labelled `-1`, and points sufficiently far up or down are labelled
`+1`. -/
def costaArticleEndLabel (x : CostaAmbient) : ℝ :=
  2 * Real.smoothTransition (((x 2) ^ 2 - 1) / (5 / 4 : ℝ)) - 1

theorem costaArticleEndLabel_contDiff :
    ContDiff ℝ ∞ costaArticleEndLabel := by
  unfold costaArticleEndLabel
  fun_prop

/-- The article field with the actual Costa end label is smooth on the
punctured ambient space whenever its normal extension is. -/
theorem costaArticleCutoffField_actualLabel_contDiffOn
    (ρ R : ℝ) (normalExtension : CostaAmbient → CostaAmbient)
    (hnormal : ContDiffOn ℝ ∞ normalExtension {x : CostaAmbient | x ≠ 0}) :
    ContDiffOn ℝ ∞
      (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel)
      {x : CostaAmbient | x ≠ 0} :=
  costaArticleCutoffField_contDiffOn ρ R normalExtension costaArticleEndLabel
    hnormal costaArticleEndLabel_contDiff

theorem costaArticleEndLabel_eq_neg_one_of_abs_le_one
    (x : CostaAmbient) (hx : |x 2| ≤ 1) : costaArticleEndLabel x = -1 := by
  have hsquare : (x 2) ^ 2 ≤ 1 := by
    have hprod := mul_nonneg (show 0 ≤ 1 - |x 2| by linarith)
      (show 0 ≤ 1 + |x 2| by positivity)
    nlinarith [hprod, sq_abs (x 2)]
  have harg : ((x 2) ^ 2 - 1) / (5 / 4 : ℝ) ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
  simp [costaArticleEndLabel, Real.smoothTransition.zero_of_nonpos harg]

theorem costaArticleEndLabel_eq_one_of_three_halves_le_abs
    (x : CostaAmbient) (hx : (3 / 2 : ℝ) ≤ |x 2|) : costaArticleEndLabel x = 1 := by
  have hsquare : (9 / 4 : ℝ) ≤ (x 2) ^ 2 := by
    nlinarith [sq_nonneg (|x 2| - 3 / 2), sq_abs (x 2)]
  have harg : 1 ≤ ((x 2) ^ 2 - 1) / (5 / 4 : ℝ) := by
    rw [one_le_div₀ (by norm_num : (0 : ℝ) < 5 / 4)]
    norm_num
    linarith
  norm_num [costaArticleEndLabel, Real.smoothTransition.one_of_one_le harg]

/-- The article group preserves the end label because it acts on the vertical
coordinate by a sign. -/
theorem costaArticleEndLabel_invariant (e : costaArticleSymmetryGroup)
    (x : CostaAmbient) : costaArticleEndLabel (e.val x) = costaArticleEndLabel x := by
  have hvertical := costaArticleSymmetryGroup_verticalCoordinate e x
  have hχsq := costaArticleCharacter_sq e
  unfold costaArticleEndLabel
  rw [hvertical]
  have hsq : (costaArticleCharacter e * x 2) ^ 2 = (x 2) ^ 2 := by
    rw [mul_pow, hχsq]
    ring
  rw [hsq]

/-- A vertical `δ`-slab around the graph of an end over its exterior base. -/
def costaArticleEndVerticalSlab (R δ : ℝ) (f : CostaEndPlane → ℝ) : Set CostaAmbient :=
  {y | ∃ x : CostaEndPlane, R ≤ ‖x‖ ∧ y 0 = x 0 ∧ y 1 = x 1 ∧
    |y 2 - f x| < δ}

theorem exists_costaArticleEndHeightBounds :
    ∃ R : ℝ, 0 < R ∧ ∀ x : CostaEndPlane, R ≤ ‖x‖ →
      |costaPlanarEndHeight x| < (1 / 2 : ℝ) ∧
      costaLowerEndHeight x < -2 ∧ 2 < costaUpperEndHeight x := by
  have hp : ∀ᶠ u in cobounded ℂ, ‖costaPlanarGraphHeight u‖ < (1 / 2 : ℝ) :=
    tendsto_costaPlanarGraphHeight.norm.eventually
      (gt_mem_nhds (by norm_num : ‖(0 : ℝ)‖ < (1 / 2 : ℝ)))
  have hl := tendsto_atBot.1 tendsto_costaHalfGraphHeight (-3 : ℝ)
  have hu := tendsto_atTop.1 tendsto_costaUpperGraphHeight (3 : ℝ)
  obtain ⟨r, _, hr⟩ :=
    (Filter.hasBasis_cobounded_norm (E := ℂ)).mem_iff.mp (hp.and (hl.and hu))
  refine ⟨max r 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x hx
  have hxr : r ≤ ‖costaEndPlaneCoordinate x‖ := by
    rw [costaEndPlaneCoordinate.norm_map]
    exact (le_max_left _ _).trans hx
  have hv := hr hxr
  change ‖costaPlanarGraphHeight (costaEndPlaneCoordinate x)‖ < (1 / 2 : ℝ) ∧
    costaHalfGraphHeight (costaEndPlaneCoordinate x) ≤ -3 ∧
    3 ≤ costaUpperGraphHeight (costaEndPlaneCoordinate x) at hv
  have hv' : |costaPlanarGraphHeight (costaEndPlaneCoordinate x)| < (1 / 2 : ℝ) ∧
      costaHalfGraphHeight (costaEndPlaneCoordinate x) < -2 ∧
      2 < costaUpperGraphHeight (costaEndPlaneCoordinate x) := by
    rw [← Real.norm_eq_abs]
    exact ⟨hv.1, by linarith, by linarith⟩
  simpa only [costaPlanarEndHeight, costaLowerEndHeight, costaUpperEndHeight,
    costaEndPlaneCoordinate.norm_map, Real.norm_eq_abs] using hv'

/-- The three actual Costa end slabs are pairwise disjoint beyond one common
radius. This is the separation needed for the article's cutoff field; it is
derived from the actual planar and catenoidal height limits. -/
theorem exists_costaArticleEndVerticalSlabs_pairwise_disjoint :
    ∃ R : ℝ, 0 < R ∧
      Disjoint (costaArticleEndVerticalSlab R (1 / 2) costaPlanarEndHeight)
        (costaArticleEndVerticalSlab R (1 / 2) costaLowerEndHeight) ∧
      Disjoint (costaArticleEndVerticalSlab R (1 / 2) costaPlanarEndHeight)
        (costaArticleEndVerticalSlab R (1 / 2) costaUpperEndHeight) ∧
      Disjoint (costaArticleEndVerticalSlab R (1 / 2) costaLowerEndHeight)
        (costaArticleEndVerticalSlab R (1 / 2) costaUpperEndHeight) := by
  obtain ⟨R, hR, hheight⟩ := exists_costaArticleEndHeightBounds
  have hPlanarLower :
      Disjoint (costaArticleEndVerticalSlab R (1 / 2) costaPlanarEndHeight)
        (costaArticleEndVerticalSlab R (1 / 2) costaLowerEndHeight) := by
    apply Set.disjoint_left.mpr
    intro z hp hl
    rcases hp with ⟨xp, hxp, _, _, hdp⟩
    rcases hl with ⟨xl, hxl, _, _, hdl⟩
    have hplanar := abs_lt.mp (hheight xp hxp).1
    have hdp' := abs_lt.mp hdp
    have hdl' := abs_lt.mp hdl
    have hzLower : -1 < z 2 := by
      have heq : z 2 = (z 2 - costaPlanarEndHeight xp) + costaPlanarEndHeight xp := by ring
      rw [heq]
      linarith
    have hzUpper : z 2 < -(3 / 2 : ℝ) := by
      linarith [(hheight xl hxl).2.1, hdl'.2]
    linarith
  have hPlanarUpper :
      Disjoint (costaArticleEndVerticalSlab R (1 / 2) costaPlanarEndHeight)
        (costaArticleEndVerticalSlab R (1 / 2) costaUpperEndHeight) := by
    apply Set.disjoint_left.mpr
    intro z hp hu
    rcases hp with ⟨xp, hxp, _, _, hdp⟩
    rcases hu with ⟨xu, hxu, _, _, hdu⟩
    have hplanar := abs_lt.mp (hheight xp hxp).1
    have hdp' := abs_lt.mp hdp
    have hdu' := abs_lt.mp hdu
    have hzUpper : z 2 < 1 := by
      have heq : z 2 = (z 2 - costaPlanarEndHeight xp) + costaPlanarEndHeight xp := by ring
      rw [heq]
      linarith
    have hzLower : (3 / 2 : ℝ) < z 2 := by
      linarith [(hheight xu hxu).2.2, hdu'.1]
    linarith
  have hLowerUpper :
      Disjoint (costaArticleEndVerticalSlab R (1 / 2) costaLowerEndHeight)
        (costaArticleEndVerticalSlab R (1 / 2) costaUpperEndHeight) := by
    apply Set.disjoint_left.mpr
    intro z hl hu
    rcases hl with ⟨xl, hxl, _, _, hdl⟩
    rcases hu with ⟨xu, hxu, _, _, hdu⟩
    have hdl' := abs_lt.mp hdl
    have hdu' := abs_lt.mp hdu
    have hzUpper : z 2 < -(3 / 2 : ℝ) := by
      linarith [(hheight xl hxl).2.1, hdl'.2]
    have hzLower : (3 / 2 : ℝ) < z 2 := by
      linarith [(hheight xu hxu).2.2, hdu'.1]
    linarith
  exact ⟨R, hR, hPlanarLower, hPlanarUpper, hLowerUpper⟩

/-- On the full half-unit vertical slab about the actual planar graph tail, the
ambient end label has the article value `-1`. -/
theorem costaArticleEndLabel_eq_neg_one_on_planarEndSlab
    {R : ℝ} (hR : ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ ≤ R ∧
      ∀ x : CostaEndPlane, R₀ ≤ ‖x‖ → |costaPlanarEndHeight x| < (1 / 2 : ℝ))
    {y : CostaAmbient}
    (hy : y ∈ costaArticleEndVerticalSlab R (1 / 2) costaPlanarEndHeight) :
    costaArticleEndLabel y = -1 := by
  rcases hR with ⟨R₀, hR₀, hR₀R, hheight⟩
  rcases hy with ⟨x, hx, _, _, hslab⟩
  have hbase := hheight x (hR₀R.trans hx)
  have hbelow : |y 2| < 1 := by
    calc
      |y 2| = |(y 2 - costaPlanarEndHeight x) + costaPlanarEndHeight x| := by
        congr 1; ring
      _ ≤ |y 2 - costaPlanarEndHeight x| + |costaPlanarEndHeight x| := abs_add_le _ _
      _ < 1 := by linarith
  exact costaArticleEndLabel_eq_neg_one_of_abs_le_one y hbelow.le

/-- On the full half-unit vertical slab about the lower catenoidal graph tail,
the ambient end label has the article value `+1`. -/
theorem costaArticleEndLabel_eq_one_on_lowerEndSlab
    {R : ℝ} (hR : ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ ≤ R ∧
      ∀ x : CostaEndPlane, R₀ ≤ ‖x‖ → costaLowerEndHeight x < -2)
    {y : CostaAmbient}
    (hy : y ∈ costaArticleEndVerticalSlab R (1 / 2) costaLowerEndHeight) :
    costaArticleEndLabel y = 1 := by
  rcases hR with ⟨R₀, hR₀, hR₀R, hheight⟩
  rcases hy with ⟨x, hx, _, _, hslab⟩
  have hbase := hheight x (hR₀R.trans hx)
  have hbelow : y 2 < -(3 / 2 : ℝ) := by
    have hd := (abs_lt.mp hslab).2
    linarith
  have habs : (3 / 2 : ℝ) ≤ |y 2| := by
    rw [abs_of_neg (by linarith : y 2 < 0)]
    linarith
  exact costaArticleEndLabel_eq_one_of_three_halves_le_abs y habs

/-- On the full half-unit vertical slab about the upper catenoidal graph tail,
the ambient end label has the article value `+1`. -/
theorem costaArticleEndLabel_eq_one_on_upperEndSlab
    {R : ℝ} (hR : ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ ≤ R ∧
      ∀ x : CostaEndPlane, R₀ ≤ ‖x‖ → 2 < costaUpperEndHeight x)
    {y : CostaAmbient}
    (hy : y ∈ costaArticleEndVerticalSlab R (1 / 2) costaUpperEndHeight) :
    costaArticleEndLabel y = 1 := by
  rcases hR with ⟨R₀, hR₀, hR₀R, hheight⟩
  rcases hy with ⟨x, hx, _, _, hslab⟩
  have hbase := hheight x (hR₀R.trans hx)
  have habove : (3 / 2 : ℝ) < y 2 := by
    have hd := (abs_lt.mp hslab).1
    linarith
  have habs : (3 / 2 : ℝ) ≤ |y 2| := by
    rw [abs_of_pos (by linarith : 0 < y 2)]
    linarith
  exact costaArticleEndLabel_eq_one_of_three_halves_le_abs y habs

/-- A common exterior radius on which the actual Costa end graphs are all in
the Euclidean immersion image and the invariant ambient label agrees with the
article's planar/catenoidal sign assignment. -/
theorem exists_costaArticleEndLabel_actual_tails :
    ∃ R : ℝ, 0 < R ∧ ∀ x : CostaEndPlane, R ≤ ‖x‖ →
      costaEndGraphPoint costaPlanarEndHeight x ∈ Set.range costaEuclideanTorusMap ∧
        costaArticleEndLabel (costaEndGraphPoint costaPlanarEndHeight x) = -1 ∧
      costaEndGraphPoint costaLowerEndHeight x ∈ Set.range costaEuclideanTorusMap ∧
        costaArticleEndLabel (costaEndGraphPoint costaLowerEndHeight x) = 1 ∧
      costaEndGraphPoint costaUpperEndHeight x ∈ Set.range costaEuclideanTorusMap ∧
        costaArticleEndLabel (costaEndGraphPoint costaUpperEndHeight x) = 1 := by
  obtain ⟨Rh, hRh, hh⟩ := exists_costaArticleEndHeightBounds
  obtain ⟨Ri, hRi, hi⟩ := exists_costaEndGraphs_in_actual_image
  have hRmax : 0 < max Rh Ri := lt_of_lt_of_le hRh (le_max_left _ _)
  refine ⟨max Rh Ri, hRmax, ?_⟩
  intro x hx
  have hxH : Rh ≤ ‖x‖ := (le_max_left _ _).trans hx
  have hxI : Ri ≤ ‖x‖ := (le_max_right _ _).trans hx
  have himage := hi x hxI
  have hslab (f : CostaEndPlane → ℝ) :
      costaEndGraphPoint f x ∈ costaArticleEndVerticalSlab (max Rh Ri) (1 / 2) f := by
    refine ⟨x, hx, ?_, ?_, ?_⟩
    · simp [costaEndGraphPoint]
    · simp [costaEndGraphPoint]
    · simp [costaEndGraphPoint]
  refine ⟨himage.1, ?_, himage.2.1, ?_, himage.2.2, ?_⟩
  · exact costaArticleEndLabel_eq_neg_one_on_planarEndSlab
      ⟨Rh, hRh, le_max_left _ _, fun y hy => (hh y hy).1⟩ (hslab costaPlanarEndHeight)
  · exact costaArticleEndLabel_eq_one_on_lowerEndSlab
      ⟨Rh, hRh, le_max_left _ _, fun y hy => (hh y hy).2.1⟩ (hslab costaLowerEndHeight)
  · exact costaArticleEndLabel_eq_one_on_upperEndSlab
      ⟨Rh, hRh, le_max_left _ _, fun y hy => (hh y hy).2.2⟩ (hslab costaUpperEndHeight)

/-- Outside a sufficiently large ambient ball, every point of the actual Costa
immersion belongs to one of the three correctly labelled graph tails. This
locates the article's radial end cutoff on the actual ends, rather than merely
checking the signs on separately chosen graph pieces. -/
theorem exists_costaArticleEndLabel_ambient_exterior :
    ∃ Rambient Rtail : ℝ, 0 < Rambient ∧ 0 < Rtail ∧
      ∀ p : CostaAmbient, p ∈ Set.range costaEuclideanTorusMap →
        Rambient ≤ ‖p‖ →
          (∃ x : CostaEndPlane, Rtail ≤ ‖x‖ ∧
              p = costaEndGraphPoint costaPlanarEndHeight x ∧
              costaArticleEndLabel p = -1) ∨
          (∃ x : CostaEndPlane, Rtail ≤ ‖x‖ ∧
              p = costaEndGraphPoint costaLowerEndHeight x ∧
              costaArticleEndLabel p = 1) ∨
          (∃ x : CostaEndPlane, Rtail ≤ ‖x‖ ∧
              p = costaEndGraphPoint costaUpperEndHeight x ∧
              costaArticleEndLabel p = 1) := by
  obtain ⟨Rtail, hRtail, hlabels⟩ := exists_costaArticleEndLabel_actual_tails
  obtain ⟨K, hK, hcover⟩ := exists_costa_compact_image_end_cover Rtail
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  have hRambient : 0 < max B 1 + 1 := by
    have hmax : 1 ≤ max B 1 := le_max_right _ _
    linarith
  have hBlt : B < max B 1 + 1 := by
    linarith [le_max_left B 1]
  refine ⟨max B 1 + 1, Rtail, hRambient, hRtail, ?_⟩
  intro p hp hnorm
  have hpcover := hcover hp
  rcases hpcover with hpK | hpends
  · have hbound := hB p hpK
    linarith
  · rcases hpends with ((hplanar | hlower) | hupper)
    · obtain ⟨x, hx, hpeq⟩ := hplanar
      refine Or.inl ⟨x, hx, hpeq.symm, ?_⟩
      rw [← hpeq]
      exact (hlabels x hx).2.1
    · obtain ⟨x, hx, hpeq⟩ := hlower
      refine Or.inr (Or.inl ⟨x, hx, hpeq.symm, ?_⟩)
      rw [← hpeq]
      exact (hlabels x hx).2.2.2.1
    · obtain ⟨x, hx, hpeq⟩ := hupper
      refine Or.inr (Or.inr ⟨x, hx, hpeq.symm, ?_⟩)
      rw [← hpeq]
      exact (hlabels x hx).2.2.2.2.2

/-- With the actual Costa end label, covariance of the constructed article
cutoff field requires only the geometric covariance of the normal extension. -/
theorem costaArticleCutoffField_endLabel_equivariant
    (e : costaArticleSymmetryGroup) (ρ R : ℝ)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hnormal : ∀ x, normalExtension (e.val x) =
      costaArticleCharacter e • e.val (normalExtension x))
    (x : CostaAmbient) :
    costaArticleCutoffField ρ R normalExtension costaArticleEndLabel (e.val x) =
      costaArticleCharacter e • e.val
        (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel x) := by
  exact costaArticleCutoffField_equivariant e ρ R normalExtension costaArticleEndLabel
    (costaArticleEndLabel_invariant e) hnormal x

end SteklovLean.Costa
