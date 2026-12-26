module

public import SteklovLean.Costa.ArticleEndLabel

@[expose] public section

/-! A global bound for the concrete article cutoff field. Its normal extension
is used only on the compact annulus between the inner and outer plateaus. -/
noncomputable section
namespace SteklovLean.Costa

open Set
open scoped ContDiff
open scoped RealInnerProductSpace

lemma costaSphericalMeridianField_norm_le_two (x : CostaAmbient) :
    ‖costaSphericalMeridianField x‖ ≤ 2 := by
  have hvertical : ‖costaVerticalUnitDirection‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [costaVerticalUnitDirection, costaAmbientCoordinates, Fin.sum_univ_three]
  by_cases hx : x = 0
  · subst x
    simp [costaSphericalMeridianField, hvertical]
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hcoord := costaVerticalCoordinate_abs_le_norm x
    have hratio : |x 2 / ‖x‖ ^ 2| * ‖x‖ ≤ 1 := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hr)]
      have hcancel : |x 2| / ‖x‖ ^ 2 * ‖x‖ = |x 2| / ‖x‖ := by
        field_simp [ne_of_gt hr]
      rw [hcancel]
      exact (div_le_one hr).2 hcoord
    calc
      ‖costaSphericalMeridianField x‖ ≤
          ‖costaVerticalUnitDirection‖ +
            ‖(x 2 / ‖x‖ ^ 2) • x‖ := by
        rw [costaSphericalMeridianField]
        exact norm_sub_le _ _
      _ = 1 + |x 2 / ‖x‖ ^ 2| * ‖x‖ := by
        rw [hvertical, norm_smul, Real.norm_eq_abs]
      _ ≤ 2 := by linarith

lemma costaArticleEndLabel_abs_le_one (x : CostaAmbient) :
    |costaArticleEndLabel x| ≤ 1 := by
  let t := ((x 2) ^ 2 - 1) / (5 / 4 : ℝ)
  have ht0 := Real.smoothTransition.nonneg t
  have ht1 := Real.smoothTransition.le_one t
  change |2 * Real.smoothTransition t - 1| ≤ 1
  rw [abs_le]
  constructor <;> linarith

lemma costaArticleEndVelocity_norm_le_one (x : CostaAmbient) :
    ‖costaArticleEndVelocity costaArticleEndLabel x‖ ≤ 1 := by
  have hvertical : ‖costaVerticalUnitDirection‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [costaVerticalUnitDirection, costaAmbientCoordinates, Fin.sum_univ_three]
  rw [costaArticleEndVelocity, norm_smul, Real.norm_eq_abs, hvertical]
  simpa using costaArticleEndLabel_abs_le_one x

/-- The article cutoff field is globally bounded whenever its middle normal
extension is smooth. The middle coefficient can be nonzero only in the compact
annulus `2ρ ≤ ‖x‖ ≤ 2R`; the meridian and end velocities are bounded directly. -/
theorem costaArticleCutoffField_exists_global_bound
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (F : CostaAmbient → CostaAmbient) (hF : ContDiff ℝ ∞ F) :
    ∃ C : ℝ, ∀ x : CostaAmbient,
      ‖costaArticleCutoffField ρ R F costaArticleEndLabel x‖ ≤ C := by
  have hR : 0 < R := by linarith
  let K : Set CostaAmbient := {x | 2 * ρ ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * R}
  have hKclosed : IsClosed K := by
    dsimp [K]
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hKsubset : K ⊆ Metric.closedBall (0 : CostaAmbient) (2 * R) := by
    intro x hx
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx.2
  have hKcompact : IsCompact K :=
    (isCompact_closedBall (0 : CostaAmbient) (2 * R)).of_isClosed_subset
      hKclosed hKsubset
  obtain ⟨CF, hCF⟩ := hKcompact.exists_bound_of_continuousOn
    hF.continuous.continuousOn
  let C := max 2 CF
  have hC2 : 2 ≤ C := le_max_left _ _
  have hCCF : CF ≤ C := le_max_right _ _
  refine ⟨C, ?_⟩
  intro x
  let η := costaArticleInnerCutoff ρ x
  let ν := costaArticleOuterCutoff R x
  let μ := 1 - η - ν
  have hη0 : 0 ≤ η := costaArticleInnerCutoff_nonneg ρ x
  have hη1 : η ≤ 1 := costaArticleInnerCutoff_le_one ρ x
  have hν0 : 0 ≤ ν := costaArticleOuterCutoff_nonneg R x
  have hν1 : ν ≤ 1 := costaArticleOuterCutoff_le_one R x
  have hdisjoint := costaArticleRadialCutoffs_support_disjoint ρ R hρ hgap
  have hsum : η + ν ≤ 1 := by
    by_cases hν : ν = 0
    · rw [hν]
      linarith
    · have hη : η = 0 := by
        by_contra hη
        have hηmem : x ∈ Function.support (costaArticleInnerCutoff ρ) := by
          simpa [Function.mem_support] using hη
        have hνmem : x ∈ Function.support (costaArticleOuterCutoff R) := by
          simpa [Function.mem_support] using hν
        exact (Set.disjoint_left.mp hdisjoint) hηmem hνmem
      rw [hη]
      simpa using hν1
  have hμ0 : 0 ≤ μ := by dsimp [μ]; linarith
  have hweights : η + μ + ν = 1 := by dsimp [μ]; ring
  have hμle : μ ≤ 1 := by dsimp [μ]; linarith [hη0, hν0]
  have hFweighted : μ * ‖F x‖ ≤ μ * C := by
    by_cases hμzero : μ = 0
    · simp [hμzero]
    · have hμpos : 0 < μ := by
        rcases eq_or_lt_of_le hμ0 with hzero | hpos
        · exact (hμzero hzero.symm).elim
        · exact hpos
      have hxlower : 2 * ρ < ‖x‖ := by
        by_contra hnot
        have hxle : ‖x‖ ≤ 2 * ρ := le_of_not_gt hnot
        have hleR : ‖x‖ ≤ R := by linarith [hgap, hρ]
        have hμzero' : μ = 0 := by
          dsimp [μ, η, ν]
          rw [costaArticleInnerCutoff_eq_one_of_norm_le ρ hρ x hxle,
            costaArticleOuterCutoff_eq_zero_of_norm_le R hR x hleR]
          ring
        exact (ne_of_gt hμpos) hμzero'
      have hxupper : ‖x‖ < 2 * R := by
        by_contra hnot
        have hxle : 2 * R ≤ ‖x‖ := le_of_not_gt hnot
        have hinner : 3 * ρ ≤ ‖x‖ := by linarith [hgap]
        have hμzero' : μ = 0 := by
          dsimp [μ, η, ν]
          rw [costaArticleInnerCutoff_eq_zero_of_three_mul_le_norm ρ hρ x hinner,
            costaArticleOuterCutoff_eq_one_of_two_mul_le_norm R hR x hxle]
          ring
        exact (ne_of_gt hμpos) hμzero'
      have hxK : x ∈ K := ⟨le_of_lt hxlower, le_of_lt hxupper⟩
      have hFx : ‖F x‖ ≤ C := (hCF x hxK).trans hCCF
      exact mul_le_mul_of_nonneg_left hFx hμ0
  have hV : ‖costaSphericalMeridianField x‖ ≤ C :=
    (costaSphericalMeridianField_norm_le_two x).trans hC2
  have hE : ‖costaArticleEndVelocity costaArticleEndLabel x‖ ≤ C :=
    (costaArticleEndVelocity_norm_le_one x).trans (by linarith)
  have hVweighted : η * ‖costaSphericalMeridianField x‖ ≤ η * C :=
    mul_le_mul_of_nonneg_left hV hη0
  have hEweighted : ν * ‖costaArticleEndVelocity costaArticleEndLabel x‖ ≤ ν * C :=
    mul_le_mul_of_nonneg_left hE hν0
  change ‖η • costaSphericalMeridianField x + μ • F x +
      ν • costaArticleEndVelocity costaArticleEndLabel x‖ ≤ C
  have hfirst :
      ‖η • costaSphericalMeridianField x + μ • F x‖ ≤
        η * ‖costaSphericalMeridianField x‖ + μ * ‖F x‖ := by
    calc
      ‖η • costaSphericalMeridianField x + μ • F x‖ ≤
          ‖η • costaSphericalMeridianField x‖ + ‖μ • F x‖ := norm_add_le _ _
      _ = η * ‖costaSphericalMeridianField x‖ + μ * ‖F x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη0,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ0]
  have hlast :
      ‖ν • costaArticleEndVelocity costaArticleEndLabel x‖ =
        ν * ‖costaArticleEndVelocity costaArticleEndLabel x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hν0]
  calc
    ‖η • costaSphericalMeridianField x + μ • F x +
        ν • costaArticleEndVelocity costaArticleEndLabel x‖ ≤
        ‖η • costaSphericalMeridianField x + μ • F x‖ +
          ‖ν • costaArticleEndVelocity costaArticleEndLabel x‖ := norm_add_le _ _
    _ ≤ η * C + μ * C + ν * C := by
      rw [hlast]
      linarith [hfirst, hVweighted, hFweighted, hEweighted]
    _ = C := by rw [← add_mul, ← add_mul, hweights, one_mul]

end SteklovLean.Costa
