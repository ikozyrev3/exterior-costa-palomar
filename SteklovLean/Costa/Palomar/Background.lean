module

public import SteklovLean.Costa.Palomar.EndSign
public import SteklovLean.Costa.Statement.ChallengeBackground

@[expose] public section

/-! # The background of Theorem A with the sign convention at the ends -/

noncomputable section
namespace SteklovLean.Costa
open Complex
open scoped ContDiff RealInnerProductSpace

/-- On the part of the surface outside the ball of radius `outerRadius` the function `endSign` is the sign
of the third coordinate of the normal: `+1` on the catenoidal ends and `-1` on the planar end. -/
def CostaBackgroundEndSign (D : CostaChallenge.CostaBackground) : Prop :=
  ∀ p ∈ CostaChallenge.costaRegular, D.outerRadius ≤ ‖D.position p‖ →
    D.endSign (D.position p) = Real.sign (D.normal p 2)

/-- The background of Theorem A with the sign convention at the ends: outside the ball of radius
`outerRadius` the end label is the sign of the third coordinate of the normal. -/
theorem costaChallenge_exists_signed_background (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ D : CostaChallenge.CostaBackground, costaChallengeIsArticleBackground D ∧
      costaChallengeEquivariantExtension D ∧ CostaBackgroundEndSign D := by
  obtain ⟨ρ, R, F, hρ, hgap, hFd, htrace, hequiv, hfield, hspeed, hsign⟩ :=
    exists_costa_signed_cutoff_field hHM
  let W := costaArticleCutoffField ρ R F costaArticleEndLabel
  let Φ := costaArticleCutoffFlowAmbientMap ρ R hρ hgap F hFd
  let pos := costaChallengePosition
  let n := costaTorusGaussNormal
  have hpos (p : CostaParameterTorus) (hp : p ∈ costaRegularTorusDomain) :
      pos p = costaEuclideanTorusMap ⟨p, hp⟩ := rfl
  have htheta (p : CostaParameterTorus) (hp : p ∈ costaRegularTorusDomain) :
      (1/2 : ℝ) ≤ inner ℝ (W (pos p)) (n p) := by
    rw [hpos p hp]
    exact hspeed ⟨p, hp⟩
  let D : CostaChallenge.CostaBackground := {
    position := pos
    normal := n
    field := W
    flow := Φ
    theta := fun p ↦ inner ℝ (W (pos p)) (n p)
    radius := ρ
    outerRadius := R
    radius_pos := hρ
    radius_gap := hgap
    innerCutoff := costaArticleInnerCutoffProfile ρ
    outerCutoff := costaArticleOuterCutoffProfile R
    normalExtension := F
    endSign := costaArticleEndLabel
    innerCutoff_smooth := costaArticleInnerCutoffProfile_contDiff ρ
    outerCutoff_smooth := costaArticleOuterCutoffProfile_contDiff R
    innerCutoff_one := by
      intro r hr0 hr
      have hn : ‖(WithLp.toLp 2 ![r,0,0] : CostaAmbient)‖ = r := by
        rw [EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_three, Real.sqrt_sq hr0, Real.norm_eq_abs]
      simpa only [costaArticleInnerCutoff, hn] using
        costaArticleInnerCutoff_eq_one_of_norm_le ρ hρ
          (WithLp.toLp 2 ![r,0,0]) (by rw [hn]; exact hr)
    innerCutoff_zero := by
      intro r hr
      have hn : ‖(WithLp.toLp 2 ![r,0,0] : CostaAmbient)‖ = r := by
        rw [EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_three, Real.sqrt_sq (by linarith : 0 ≤ r), Real.norm_eq_abs]
      simpa only [costaArticleInnerCutoff, hn] using
        costaArticleInnerCutoff_eq_zero_of_three_mul_le_norm ρ hρ
          (WithLp.toLp 2 ![r,0,0]) (by rw [hn]; exact hr)
    outerCutoff_zero := by
      intro r hr0 hr
      have hn : ‖(WithLp.toLp 2 ![r,0,0] : CostaAmbient)‖ = r := by
        rw [EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_three, Real.sqrt_sq hr0, Real.norm_eq_abs]
      simpa only [costaArticleOuterCutoff, hn] using
        costaArticleOuterCutoff_eq_zero_of_norm_le R (by linarith)
          (WithLp.toLp 2 ![r,0,0]) (by rw [hn]; exact hr)
    outerCutoff_one := by
      intro r hr
      have hn : ‖(WithLp.toLp 2 ![r,0,0] : CostaAmbient)‖ = r := by
        rw [EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_three, Real.sqrt_sq (by linarith : 0 ≤ r), Real.norm_eq_abs]
      simpa only [costaArticleOuterCutoff, hn] using
        costaArticleOuterCutoff_eq_one_of_two_mul_le_norm R (by linarith)
          (WithLp.toLp 2 ![r,0,0]) (by rw [hn]; exact hr)
    innerCutoff_range := by
      intro r
      unfold costaArticleInnerCutoffProfile
      have h1 := Real.smoothTransition.le_one
        ((r^2 - (2*ρ)^2) / ((3*ρ)^2 - (2*ρ)^2))
      have h0 := Real.smoothTransition.nonneg
        ((r^2 - (2*ρ)^2) / ((3*ρ)^2 - (2*ρ)^2))
      exact ⟨by linarith, by linarith⟩
    outerCutoff_range := fun r ↦
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    position_zero := costaChallenge_position_zero
    normal_saddle := costaChallenge_normal_saddle
    normal_unit := fun p _ ↦ costaChallenge_normal_unit p
    normal_formula := by intro z hz; rfl
    normalExtension_eq := by
      intro p hp
      rw [hpos p (by change p ∈ CostaChallenge.costaRegular at hp; rw [costaChallenge_regular] at hp; exact hp)]
      exact htrace ⟨p, by change p ∈ CostaChallenge.costaRegular at hp; rw [costaChallenge_regular] at hp; exact hp⟩
    normalExtension_smooth := hFd
    position_smooth := costaChallenge_position_smooth
    position_derivative := by
      intro z hz hd v
      exact costaChallenge_position_derivative
        ((mem_costaRegularTorusDomain z).mp (by
          rw [← costaChallenge_regular]; exact hz)) hd v
    theta_eq := fun _ _ ↦ rfl
    theta_bound := fun p hp ↦ htheta p (by change p ∈ CostaChallenge.costaRegular at hp; rw [costaChallenge_regular] at hp; exact hp)
    endSign_eq := by
      intro p hp hr
      have hp' : p ∈ costaRegularTorusDomain := by
        change p ∈ CostaChallenge.costaRegular at hp; rwa [costaChallenge_regular] at hp
      exact hsign ⟨p, hp'⟩ hr
    field_smooth := hfield
    field_formula := by
      intro x hx
      change costaArticleCutoffField ρ R F costaArticleEndLabel x = _
      unfold costaArticleCutoffField costaArticleCutoffBlend costaSphericalMeridianField
        costaArticleEndVelocity costaArticleInnerCutoff costaArticleOuterCutoff
      have he : costaVerticalUnitDirection = CostaChallenge.costaE3 := rfl
      rw [he, smul_smul]
    field_inner := by
      intro x hx hxr
      have he : costaVerticalUnitDirection = CostaChallenge.costaE3 := rfl
      simpa only [costaSphericalMeridianField, he] using
        costaArticleCutoffField_eq_meridian ρ R hρ hgap F _ x hxr
    flow_zero := costaChallenge_flow_zero ρ R hρ hgap F hFd
    flow_ode := costaChallenge_flow_ode ρ R hρ hgap F hFd
    flow_nonzero := by
      intro x hx t
      simpa only [Φ, costaArticleCutoffFlowAmbientMap, dif_pos hx] using
        costaArticleCutoffFlow_ne_zero ρ R hρ hgap F hFd x hx t
  }
  have hs : CostaBackgroundEndSign D := by
    intro p hp hr
    have hp' : p ∈ costaRegularTorusDomain := by rwa [costaChallenge_regular] at hp
    exact hsign ⟨p, hp'⟩ hr
  refine ⟨D, ?_, hequiv, hs⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rfl

end SteklovLean.Costa
