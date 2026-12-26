module

public import Mathlib.Basic.Real.Sign
public import SteklovLean.Costa.ArticleSmoothEquivariantField

@[expose] public section

/-!
# The end label is the sign of the third coordinate of the normal

For a sufficiently large outer radius the end label of the cutoff field agrees, on the whole part of the
Costa surface outside the ball of this radius, with the sign of the third coordinate of the unit normal.
-/

noncomputable section
namespace SteklovLean.Costa
open Manifold
open scoped ContDiff Topology RealInnerProductSpace

theorem costaArticleEndVelocity_inner (x n : CostaAmbient) :
    inner ℝ (costaArticleEndVelocity costaArticleEndLabel x) n = costaArticleEndLabel x * n 2 := by
  have h : inner ℝ costaVerticalUnitDirection n = n 2 := by
    simp [costaVerticalUnitDirection, costaAmbientCoordinates, PiLp.inner_apply, Fin.sum_univ_three]
  rw [costaArticleEndVelocity, real_inner_smul_left, h]

/-- Outside a large ball the end label is `±1`, it is the sign of the third coordinate of the normal, and
the end velocity has normal component greater than `3/4`. -/
theorem exists_costaArticleEndLabel_sign (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ B : ℝ, ∀ q : costaRegularTorusOpen, B ≤ ‖costaEuclideanTorusMap q‖ →
      3 / 4 < inner ℝ (costaArticleEndVelocity costaArticleEndLabel (costaEuclideanTorusMap q))
        (costaUnitNormal q) ∧
      costaArticleEndLabel (costaEuclideanTorusMap q) = Real.sign (costaUnitNormal q 2) := by
  obtain ⟨B₁, -, h₁⟩ := exists_costaArticleCutoffField_theta_on_actual_exterior
    (1 / 8) 1 (by norm_num) (by norm_num) costaImageNormalField
  obtain ⟨B₂, T, -, -, h₂⟩ := exists_costaArticleEndLabel_ambient_exterior
  refine ⟨max B₁ B₂, fun q hq => ?_⟩
  obtain ⟨z, hz, hc, hf, ht⟩ := h₁ _ ⟨q, rfl⟩ ((le_max_left _ _).trans hq)
  rw [hf, ← costaUnitNormal_eq_costaGaussNormal_of_cover H q z hz hc] at ht
  refine ⟨ht, ?_⟩
  rw [costaArticleEndVelocity_inner] at ht
  have hl : costaArticleEndLabel (costaEuclideanTorusMap q) = -1 ∨
      costaArticleEndLabel (costaEuclideanTorusMap q) = 1 := by
    rcases h₂ _ ⟨q, rfl⟩ ((le_max_right _ _).trans hq) with ⟨x, -, -, h⟩ | ⟨x, -, -, h⟩ | ⟨x, -, -, h⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr h
  rcases hl with h | h <;> rw [h] at ht ⊢
  · rw [Real.sign_of_neg (by linarith)]
  · rw [Real.sign_of_pos (by linarith)]

/-- The cutoff field of the article with the additional property that the end label is the sign of the
third coordinate of the normal on the part of the surface outside the ball of radius `R`. -/
theorem exists_costa_signed_cutoff_field (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ R : ℝ, ∃ F : CostaAmbient → CostaAmbient,
      0 < ρ ∧ 3 * ρ < R ∧ ContDiff ℝ ∞ F ∧
      (∀ q : costaRegularTorusOpen, F (costaEuclideanTorusMap q) = costaUnitNormal q) ∧
      (∀ e : costaArticleSymmetryGroup, ∀ x : CostaAmbient,
        F (e.val x) = costaArticleCharacter e • e.val (F x)) ∧
      ContDiffOn ℝ ∞ (costaArticleCutoffField ρ R F costaArticleEndLabel)
        {x : CostaAmbient | x ≠ 0} ∧
      (∀ q : costaRegularTorusOpen, (1 / 2 : ℝ) ≤ inner ℝ
        (costaArticleCutoffField ρ R F costaArticleEndLabel (costaEuclideanTorusMap q))
        (costaUnitNormal q)) ∧
      ∀ q : costaRegularTorusOpen, R ≤ ‖costaEuclideanTorusMap q‖ →
        costaArticleEndLabel (costaEuclideanTorusMap q) = Real.sign (costaUnitNormal q 2) := by
  obtain ⟨ρ, R, F, hρ, hgap, hF, htrace, hequiv, -, -, hspeed, -⟩ :=
    exists_costa_smooth_equivariant_cutoff_field H
  obtain ⟨B, hB⟩ := exists_costaArticleEndLabel_sign H
  have hFd : ContDiff ℝ ∞ F := contMDiff_iff_contDiff.mp hF
  let S := max R B
  have hRS : R ≤ S := le_max_left _ _
  have hR : 0 < R := by linarith
  have hgap' : 3 * ρ < S := hgap.trans_le hRS
  refine ⟨ρ, S, F, hρ, hgap', hFd, htrace, hequiv,
    costaArticleCutoffField_actualLabel_contDiffOn ρ S F hFd.contDiffOn, fun q => ?_,
    fun q hq => (hB q ((le_max_right _ _).trans hq)).2⟩
  let x := costaEuclideanTorusMap q
  rcases le_total ‖x‖ R with hx | hx
  · have he : costaArticleCutoffField ρ S F costaArticleEndLabel x =
        costaArticleCutoffField ρ R F costaArticleEndLabel x := by
      simp only [costaArticleCutoffField, costaArticleCutoffBlend,
        costaArticleOuterCutoff_eq_zero_of_norm_le R hR x hx,
        costaArticleOuterCutoff_eq_zero_of_norm_le S (hR.trans_le hRS) x (hx.trans hRS)]
    change _ ≤ inner ℝ (costaArticleCutoffField ρ S F costaArticleEndLabel x) _
    rw [he]
    exact hspeed q
  · apply costaArticleCutoffField_inner_ge_half_of_active_component_bounds ρ S hρ hgap'
    · exact Or.inl (costaArticleInnerCutoff_eq_zero_of_three_mul_le_norm ρ hρ x (hgap.le.trans hx))
    · right
      rw [htrace q, real_inner_self_eq_norm_sq, costaUnitNormal_norm]
      norm_num
    · rcases le_total ‖x‖ S with hS | hS
      · exact Or.inl (costaArticleOuterCutoff_eq_zero_of_norm_le S (hR.trans_le hRS) x hS)
      · right
        linarith [(hB q ((le_max_right _ _).trans hS)).1]

end SteklovLean.Costa
