module

public import SteklovLean.Costa.ArticleCutoffBoundedness
public import SteklovLean.Costa.EquivariantNormalExtension

@[expose] public section

/-! The actual article cutoff field, now using a smooth equivariant ambient
extension of the Costa normal. -/
noncomputable section
namespace SteklovLean.Costa

open Manifold
open scoped ContDiff Topology
open scoped RealInnerProductSpace

/-- Under the premise that the Costa surface is embedded, the article's
three-term radial cutoff formula has a C∞ ambient normal extension, is smooth
away from the saddle, obeys the exact Costa covariance law, and has normal
speed at least one half on the entire actual Costa image. The smooth field
is the actual cutoff formula, not a field assumed to have these properties. -/
theorem exists_costa_smooth_equivariant_cutoff_field
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ R : ℝ, ∃ F : CostaAmbient → CostaAmbient,
      0 < ρ ∧ 3 * ρ < R ∧
      (ContMDiff 𝓘(ℝ, CostaAmbient) 𝓘(ℝ, CostaAmbient) ∞ F) ∧
      (∀ q : costaRegularTorusOpen,
        F (costaEuclideanTorusMap q) = costaUnitNormal q) ∧
      (∀ e : costaArticleSymmetryGroup, ∀ x : CostaAmbient,
        F (e.val x) = costaArticleCharacter e • e.val (F x)) ∧
      (ContDiffOn ℝ ∞ (costaArticleCutoffField ρ R F costaArticleEndLabel)
        {x : CostaAmbient | x ≠ 0}) ∧
      (∀ e : costaArticleSymmetryGroup, ∀ x : CostaAmbient,
        costaArticleCutoffField ρ R F costaArticleEndLabel (e.val x) =
          costaArticleCharacter e • e.val
            (costaArticleCutoffField ρ R F costaArticleEndLabel x)) ∧
      (∀ q : costaRegularTorusOpen,
        (1 / 2 : ℝ) ≤ inner ℝ
          (costaArticleCutoffField ρ R F costaArticleEndLabel
            (costaEuclideanTorusMap q)) (costaUnitNormal q)) ∧
      (∃ C : ℝ, ∀ x : CostaAmbient,
        ‖costaArticleCutoffField ρ R F costaArticleEndLabel x‖ ≤ C) := by
  obtain ⟨ρ, R, hρ, hgap, hspeed⟩ :=
    exists_costaArticleCutoffField_half_speed_on_actual_surface hHM
  obtain ⟨F, hF, hFtrace, hFequiv⟩ :=
    exists_costa_equivariantCinf_ambient_normal_extension hHM
  have hFdiff : ContDiff ℝ ∞ F := contMDiff_iff_contDiff.mp hF
  have hFdiffOn : ContDiffOn ℝ ∞ F {x : CostaAmbient | x ≠ 0} := by
    intro x hx
    exact hFdiff.contDiffAt.contDiffWithinAt
  have hfieldSmooth :=
    costaArticleCutoffField_actualLabel_contDiffOn ρ R F hFdiffOn
  have hfieldEquivariant : ∀ e : costaArticleSymmetryGroup, ∀ x : CostaAmbient,
      costaArticleCutoffField ρ R F costaArticleEndLabel (e.val x) =
        costaArticleCharacter e • e.val
          (costaArticleCutoffField ρ R F costaArticleEndLabel x) := by
    intro e x
    exact costaArticleCutoffField_equivariant e ρ R F costaArticleEndLabel
      (costaArticleEndLabel_invariant e) (hFequiv e) x
  have hfieldTrace : ∀ q : costaRegularTorusOpen,
      costaArticleCutoffField ρ R F costaArticleEndLabel
          (costaEuclideanTorusMap q) =
        costaArticleCutoffField ρ R costaImageNormalField costaArticleEndLabel
          (costaEuclideanTorusMap q) := by
    intro q
    change costaArticleCutoffBlend (costaArticleInnerCutoff ρ)
        (costaArticleOuterCutoff R) F (costaArticleEndVelocity costaArticleEndLabel)
        (costaEuclideanTorusMap q) =
      costaArticleCutoffBlend (costaArticleInnerCutoff ρ)
        (costaArticleOuterCutoff R) costaImageNormalField
        (costaArticleEndVelocity costaArticleEndLabel) (costaEuclideanTorusMap q)
    simp only [costaArticleCutoffBlend]
    rw [hFtrace q, costaImageNormalField_eq hHM q]
  have hbound := costaArticleCutoffField_exists_global_bound
    ρ R hρ hgap F hFdiff
  refine ⟨ρ, R, F, hρ, hgap, hF, hFtrace, hFequiv, hfieldSmooth,
    hfieldEquivariant, ?_, hbound⟩
  intro q
  rw [hfieldTrace q]
  exact hspeed q

end SteklovLean.Costa
