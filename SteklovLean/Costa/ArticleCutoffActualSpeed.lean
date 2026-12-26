module

public import SteklovLean.Costa.ArticleEndCutoffTheta
public import SteklovLean.Costa.PhysicalBoundaryMeridianFlow
public import SteklovLean.Costa.PhysicalBoundarySphereField

@[expose] public section

/-! Pointwise normal-speed control for the article cutoff blend on the actual
Costa immersion. This proof uses a set-theoretic normal trace; the smooth
equivariant specialization of the same article formula is proved in
`ArticleSmoothEquivariantField`. -/
noncomputable section
namespace SteklovLean.Costa

open Set
open scoped RealInnerProductSpace

/-- A set-theoretic ambient field whose restriction to the actual Costa image
is its Gauss normal. This is the exact normal trace needed for pointwise
speed estimates; it does not assert smoothness away from the image. -/
def costaImageNormalField (x : CostaAmbient) : CostaAmbient := by
  classical
  exact if hx : ∃ q : costaRegularTorusOpen, costaEuclideanTorusMap q = x then
    costaUnitNormal (Classical.choose hx)
  else 0

theorem costaImageNormalField_eq (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (q : costaRegularTorusOpen) :
    costaImageNormalField (costaEuclideanTorusMap q) = costaUnitNormal q := by
  classical
  let hx : ∃ r : costaRegularTorusOpen, costaEuclideanTorusMap r = costaEuclideanTorusMap q :=
    ⟨q, rfl⟩
  rw [costaImageNormalField, dif_pos hx]
  have hchoose : Classical.choose hx = q := hHM (Classical.choose_spec hx)
  rw [hchoose]

theorem costaUnitNormal_eq_costaGaussNormal_of_cover
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (q : costaRegularTorusOpen)
    (z : ℂ) (hzreg : z ∈ costaRegularParameters)
    (hcover : costaEuclideanCover z = costaEuclideanTorusMap q) :
    costaUnitNormal q = costaGaussNormal z := by
  let qz : costaRegularTorusOpen :=
    ⟨costaTorusProjection z, (mem_costaRegularTorusDomain z).mpr hzreg⟩
  have hmap : costaEuclideanTorusMap qz = costaEuclideanTorusMap q := by
    change costaEuclideanTorusMap
      ⟨(z : CostaParameterTorus), (mem_costaRegularTorusDomain z).mpr hzreg⟩ = _
    rw [costaEuclideanTorusMap_lift hzreg]
    exact hcover
  have hq : qz = q := hHM hmap
  rw [← hq]
  change costaTorusGaussNormal (costaTorusProjection z) = costaGaussNormal z
  exact costaTorusGaussNormal_lift z

theorem costaArticleMeridian_speed_ge_half_near_saddle
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ r : ℝ, 0 < r ∧ ∀ q : costaRegularTorusOpen,
      ‖costaEuclideanTorusMap q‖ < r →
        (1 / 2 : ℝ) ≤ inner ℝ
          (costaSphericalMeridianField (costaEuclideanTorusMap q))
          (costaUnitNormal q) := by
  obtain ⟨ε₀, hε₀, _, _, hboundary⟩ :=
    costaPhysicalHoleBoundary_has_half_sphere_field_speed hHM
  have hfrontier : 0 < costaPhysicalHoleFrontierRadius hHM :=
    costaPhysicalHoleFrontierRadius_pos hHM
  let r := min ε₀ (costaPhysicalHoleFrontierRadius hHM)
  have hr : 0 < r := by dsimp [r]; exact lt_min hε₀ hfrontier
  refine ⟨r, hr, ?_⟩
  intro q hqsmall
  by_cases hzero : costaEuclideanTorusMap q = 0
  · have hqmap : costaEuclideanTorusMap q = costaEuclideanTorusMap costaSaddleParameter := by
      rw [hzero, costaSaddleParameter_position]
    have hqeq : q = costaSaddleParameter := hHM hqmap
    have hnormal : costaUnitNormal costaSaddleParameter = costaVerticalUnitDirection := by
      rw [costaSaddleParameter_normal]
      ext i
      fin_cases i <;> simp [costaVerticalUnitDirection, costaAmbientCoordinates]
    rw [hqeq, costaSaddleParameter_position, hnormal]
    have hvertical : costaSphericalMeridianField 0 = costaVerticalUnitDirection := by
      simp [costaSphericalMeridianField]
    rw [hvertical]
    have hnorm : ‖costaVerticalUnitDirection‖ = 1 := by
      rw [← hnormal]
      exact costaUnitNormal_norm _
    rw [real_inner_self_eq_norm_sq, hnorm]
    norm_num
  · let ε := ‖costaEuclideanTorusMap q‖
    have hε : 0 < ε := by dsimp [ε]; exact norm_pos_iff.mpr hzero
    have hεsmall : ε < ε₀ := by
      dsimp [ε, r] at hqsmall ⊢
      exact lt_of_lt_of_le hqsmall (min_le_left _ _)
    have hεradius : ε < costaPhysicalHoleFrontierRadius hHM := by
      dsimp [ε, r] at hqsmall ⊢
      exact lt_of_lt_of_le hqsmall (min_le_right _ _)
    have hfront : q.val ∈ frontier (costaPhysicalHoleDomain ε) := by
      rw [costaPhysicalHoleDomain_frontier_eq_sphere hHM ε hε hεradius]
      refine ⟨q.property, ?_⟩
      change ‖costaEuclideanTorusMap q‖ = ‖costaEuclideanTorusMap q‖
      rfl
    obtain ⟨z, _, hproj, hzreg, hzchart, _, hnormal, _, _, hgraphPosition,
      hspeed⟩ := hboundary ε hε hεsmall q.val hfront
    let w := saddleHorizontalCoordinate z
    have hqz : q =
        ⟨costaTorusProjection z, (mem_costaRegularTorusDomain z).mpr hzreg⟩ := by
      apply Subtype.ext
      exact hproj.symm
    have hmap : costaEuclideanTorusMap q = costaEuclideanCover z := by
      rw [hqz]
      exact costaEuclideanTorusMap_lift hzreg
    have hposition : costaEuclideanTorusMap q = saddleGraphEuclideanPosition w :=
      hmap.trans hgraphPosition
    have hfield : costaSphericalMeridianField (costaEuclideanTorusMap q) =
        saddleGraphSphereGradientField w := by
      rw [hposition, costaSphericalMeridianField_saddleGraphPosition]
    have hspeed' : (1 / 2 : ℝ) < inner ℝ
        (costaUnitNormal q) (saddleGraphSphereGradientField w) := by
      simpa [costaUnitNormal] using hspeed
    rw [hfield, real_inner_comm]
    exact le_of_lt hspeed'

/-- On the actual Costa image, the cutoff blend has normal speed at least
one half for suitable separated scales. The meridian estimate is used only
on the inner cutoff support, the signed end estimate only on the outer cutoff
support, and the middle field agrees pointwise with the actual unit normal.
The chosen image-normal field is set-theoretic, so this theorem isolates the
geometric speed estimate from the smooth ambient construction. The smooth
equivariant article field is constructed in `ArticleSmoothEquivariantField`. -/
theorem exists_costaArticleCutoffField_half_speed_on_actual_surface
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ R : ℝ, 0 < ρ ∧ 3 * ρ < R ∧
      (∀ q : costaRegularTorusOpen,
        (1 / 2 : ℝ) ≤ inner ℝ
          (costaArticleCutoffField ρ R costaImageNormalField costaArticleEndLabel
            (costaEuclideanTorusMap q)) (costaUnitNormal q)) := by
  obtain ⟨rInner, hrInner, hinner⟩ :=
    costaArticleMeridian_speed_ge_half_near_saddle hHM
  have hρ : 0 < rInner / 4 := by positivity
  let ρ := rInner / 4
  have hρinner : 3 * ρ < rInner := by dsimp [ρ]; linarith
  obtain ⟨B, hB, houter⟩ :=
    exists_costaArticleCutoffField_theta_on_actual_exterior
      (1 / 8) 1 (by norm_num) (by norm_num) costaImageNormalField
  let R := max (3 * ρ + 1) (B + 1)
  have hR : 0 < R := by dsimp [R]; positivity
  have hgap : 3 * ρ < R := by
    dsimp [R]
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hBR : B < R := by
    dsimp [R]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  refine ⟨ρ, R, hρ, hgap, ?_⟩
  intro q
  let x := costaEuclideanTorusMap q
  have hxnormal : (1 / 2 : ℝ) ≤ inner ℝ (costaImageNormalField x)
      (costaUnitNormal q) := by
    rw [costaImageNormalField_eq hHM q]
    have hunit : inner ℝ (costaUnitNormal q) (costaUnitNormal q) = 1 := by
      rw [real_inner_self_eq_norm_sq, costaUnitNormal_norm]
      norm_num
    rw [real_inner_comm]
    linarith
  have hmeridian : costaArticleInnerCutoff ρ x = 0 ∨
      (1 / 2 : ℝ) ≤ inner ℝ (costaSphericalMeridianField x)
        (costaUnitNormal q) := by
    by_cases hη : costaArticleInnerCutoff ρ x = 0
    · exact Or.inl hη
    · right
      have hxsmall : ‖x‖ < rInner := by
        by_contra hnot
        have hscale : 3 * ρ ≤ ‖x‖ := le_trans (le_of_lt hρinner) (le_of_not_gt hnot)
        exact hη (costaArticleInnerCutoff_eq_zero_of_three_mul_le_norm
          ρ hρ x hscale)
      exact hinner q (by simpa [x] using hxsmall)
  have hmiddle :
      1 - costaArticleInnerCutoff ρ x - costaArticleOuterCutoff R x = 0 ∨
        (1 / 2 : ℝ) ≤ inner ℝ (costaImageNormalField x) (costaUnitNormal q) :=
    Or.inr hxnormal
  have hend : costaArticleOuterCutoff R x = 0 ∨
      (1 / 2 : ℝ) ≤ inner ℝ (costaArticleEndVelocity costaArticleEndLabel x)
        (costaUnitNormal q) := by
    by_cases hηInf : costaArticleOuterCutoff R x = 0
    · exact Or.inl hηInf
    · right
      have hlarge : R < ‖x‖ := by
        by_contra hnot
        exact hηInf (costaArticleOuterCutoff_eq_zero_of_norm_le R hR x
          (le_of_not_gt hnot))
      have hBlarge : B ≤ ‖x‖ := le_trans hBR.le hlarge.le
      obtain ⟨z, hzreg, hcover, hfield, htheta⟩ :=
        houter x ⟨q, rfl⟩ hBlarge
      have hnormalEq := costaUnitNormal_eq_costaGaussNormal_of_cover
        hHM q z hzreg (by simpa [x] using hcover)
      rw [hfield] at htheta
      rw [hnormalEq]
      linarith
  exact costaArticleCutoffField_inner_ge_half_of_active_component_bounds
    ρ R hρ hgap costaImageNormalField costaArticleEndLabel x (costaUnitNormal q)
    hmeridian hmiddle hend

end SteklovLean.Costa
