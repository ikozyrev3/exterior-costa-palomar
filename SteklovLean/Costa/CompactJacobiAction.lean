module

public import SteklovLean.Costa.CompactJacobiGenerators

@[expose] public section

/-! Genuine C2 pullbacks and Jacobi commutation for the full article group. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Manifold Laplacian
open scoped Topology
open scoped ContDiff

def costaCompactSmoothPullback (s : CostaParameterTorus → CostaParameterTorus)
    (hs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ s) :
    costaCompactC2ScalarDomain →ₗ[ℝ] costaCompactC2ScalarDomain where
  toFun u := ⟨u.val ∘ s, u.property.comp (hs.of_le (by simp))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma costaCompactJacobiOperator_pullback_comp
    (s t : CostaParameterTorus → CostaParameterTorus)
    (hs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ s)
    (ht : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ t)
    (hS : ∀ u q, costaCompactJacobiOperator (costaCompactSmoothPullback s hs u) q =
      costaCompactJacobiOperator u (s q))
    (hT : ∀ u q, costaCompactJacobiOperator (costaCompactSmoothPullback t ht u) q =
      costaCompactJacobiOperator u (t q))
    (u : costaCompactC2ScalarDomain) (q : CostaParameterTorus) :
    costaCompactJacobiOperator (costaCompactSmoothPullback (s ∘ t) (hs.comp ht) u) q =
      costaCompactJacobiOperator u (s (t q)) := by
  have he : costaCompactSmoothPullback (s ∘ t) (hs.comp ht) u =
      costaCompactSmoothPullback t ht (costaCompactSmoothPullback s hs u) := rfl
  rw [he, hT, hS]

lemma contMDiff_costaTorusQuarterTurnIsometry_pow_real (n : ℕ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun q ↦ (costaTorusQuarterTurnIsometry ^ n) q) := by
  induction n with
  | zero => exact contMDiff_id
  | succ n ih =>
    rw [pow_succ]
    exact ih.comp contMDiff_costaTorusQuarterTurn_real

lemma costaCompactJacobiOperator_quarterTurn_pow (n : ℕ)
    (u : costaCompactC2ScalarDomain) (q : CostaParameterTorus) :
    costaCompactJacobiOperator (costaCompactSmoothPullback
      (fun p ↦ (costaTorusQuarterTurnIsometry ^ n) p)
      (contMDiff_costaTorusQuarterTurnIsometry_pow_real n) u) q =
      costaCompactJacobiOperator u ((costaTorusQuarterTurnIsometry ^ n) q) := by
  induction n generalizing u q with
  | zero => rfl
  | succ n ih =>
    have h := costaCompactJacobiOperator_pullback_comp
      (fun p ↦ (costaTorusQuarterTurnIsometry ^ n) p) costaTorusQuarterTurn
      (contMDiff_costaTorusQuarterTurnIsometry_pow_real n) contMDiff_costaTorusQuarterTurn_real
      ih costaCompactJacobiOperator_quarterTurn u q
    simpa only [pow_succ] using! h

lemma contMDiff_costaFullTorusDihedralMap_real (g : DihedralGroup 4) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (costaFullTorusDihedralMap g) := by
  cases g with
  | r i => exact contMDiff_costaTorusQuarterTurnIsometry_pow_real i.val
  | sr i =>
    exact contMDiff_costaTorusConj_real.comp
      (contMDiff_costaTorusQuarterTurnIsometry_pow_real i.val)

lemma costaCompactJacobiOperator_dihedral (g : DihedralGroup 4)
    (u : costaCompactC2ScalarDomain) (q : CostaParameterTorus) :
    costaCompactJacobiOperator (costaCompactSmoothPullback (costaFullTorusDihedralMap g)
      (contMDiff_costaFullTorusDihedralMap_real g) u) q =
      costaCompactJacobiOperator u (costaFullTorusDihedralMap g q) := by
  cases g with
  | r i => exact costaCompactJacobiOperator_quarterTurn_pow i.val u q
  | sr i =>
    exact costaCompactJacobiOperator_pullback_comp
      costaTorusConj (fun p ↦ (costaTorusQuarterTurnIsometry ^ i.val) p)
      contMDiff_costaTorusConj_real (contMDiff_costaTorusQuarterTurnIsometry_pow_real i.val)
      costaCompactJacobiOperator_conj (costaCompactJacobiOperator_quarterTurn_pow i.val) u q

lemma contMDiff_costaArticleFullTorusAction_real (e : costaArticleSymmetryGroup) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (costaArticleFullTorusAction e) :=
  contMDiff_costaFullTorusDihedralMap_real (costaArticleDihedralEquiv.symm e)

def costaCompactArticlePullback (e : costaArticleSymmetryGroup) :
    costaCompactC2ScalarDomain →ₗ[ℝ] costaCompactC2ScalarDomain :=
  costaCompactSmoothPullback (costaArticleFullTorusAction e)
    (contMDiff_costaArticleFullTorusAction_real e)

lemma costaCompactJacobiOperator_article_pullback (e : costaArticleSymmetryGroup)
    (u : costaCompactC2ScalarDomain) (q : CostaParameterTorus) :
    costaCompactJacobiOperator (costaCompactArticlePullback e u) q =
      costaCompactJacobiOperator u (costaArticleFullTorusAction e q) :=
  costaCompactJacobiOperator_dihedral (costaArticleDihedralEquiv.symm e) u q

/-- The article acts with the inverse source map and its actual sign character. -/
def costaCompactArticleSignedAction (e : costaArticleSymmetryGroup) :
    costaCompactC2ScalarDomain →ₗ[ℝ] costaCompactC2ScalarDomain :=
  costaArticleCharacter e • costaCompactArticlePullback e⁻¹

lemma costaCompactArticleSignedAction_apply (e : costaArticleSymmetryGroup)
    (u : costaCompactC2ScalarDomain) (q : CostaParameterTorus) :
    (costaCompactArticleSignedAction e u).val q =
      costaArticleCharacter e * u.val (costaArticleFullTorusAction e⁻¹ q) := rfl

lemma costaCompactJacobiOperator_article_signed_action (e : costaArticleSymmetryGroup)
    (u : costaCompactC2ScalarDomain) (q : CostaParameterTorus) :
    costaCompactJacobiOperator (costaCompactArticleSignedAction e u) q =
      costaArticleCharacter e * costaCompactJacobiOperator u (costaArticleFullTorusAction e⁻¹ q) := by
  change costaCompactJacobiOperator (costaArticleCharacter e • costaCompactArticlePullback e⁻¹ u) q = _
  rw [map_smul]
  change costaArticleCharacter e * costaCompactJacobiOperator (costaCompactArticlePullback e⁻¹ u) q = _
  rw [costaCompactJacobiOperator_article_pullback]

lemma costaCompactArticleSignedAction_one :
    costaCompactArticleSignedAction 1 = LinearMap.id := by
  ext u q
  have hc := costaArticleCharacterHom.map_one
  change costaArticleCharacter 1 = 1 at hc
  change costaArticleCharacter 1 * u.val (costaArticleFullTorusAction (1 : costaArticleSymmetryGroup)⁻¹ q) = u.val q
  rw [inv_one, map_one]
  change costaArticleCharacter 1 * u.val q = u.val q
  rw [hc, one_mul]

lemma costaCompactArticleSignedAction_mul (e f : costaArticleSymmetryGroup) :
    costaCompactArticleSignedAction (e * f) =
      (costaCompactArticleSignedAction e).comp (costaCompactArticleSignedAction f) := by
  ext u q
  have hc := costaArticleCharacterHom.map_mul e f
  change costaArticleCharacter (e * f) = costaArticleCharacter e * costaArticleCharacter f at hc
  change costaArticleCharacter (e * f) * u.val (costaArticleFullTorusAction (e * f)⁻¹ q) =
    costaArticleCharacter e * (costaArticleCharacter f *
      u.val (costaArticleFullTorusAction f⁻¹ (costaArticleFullTorusAction e⁻¹ q)))
  rw [hc, mul_inv_rev, map_mul]
  change (costaArticleCharacter e * costaArticleCharacter f) *
    u.val (costaArticleFullTorusAction f⁻¹ (costaArticleFullTorusAction e⁻¹ q)) = _
  ring

def costaCompactArticleSignedRepresentation :
    costaArticleSymmetryGroup →* Module.End ℝ costaCompactC2ScalarDomain where
  toFun := costaCompactArticleSignedAction
  map_one' := costaCompactArticleSignedAction_one
  map_mul' := costaCompactArticleSignedAction_mul

def costaCompactArticleSignedContinuousAction (e : costaArticleSymmetryGroup) :
    C(CostaParameterTorus, ℝ) →ₗ[ℝ] C(CostaParameterTorus, ℝ) where
  toFun u := ⟨fun q ↦ costaArticleCharacter e * u (costaArticleFullTorusAction e⁻¹ q),
    continuous_const.mul (u.continuous.comp (costaArticleFullTorusAction e⁻¹).continuous)⟩
  map_add' u v := by
    ext q
    exact mul_add _ _ _
  map_smul' c u := by
    ext q
    change costaArticleCharacter e * (c * u (costaArticleFullTorusAction e⁻¹ q)) =
      c * (costaArticleCharacter e * u (costaArticleFullTorusAction e⁻¹ q))
    ring

lemma costaCompactJacobiContinuousOperator_intertwines (e : costaArticleSymmetryGroup) :
    costaCompactJacobiContinuousOperator.comp (costaCompactArticleSignedAction e) =
      (costaCompactArticleSignedContinuousAction e).comp costaCompactJacobiContinuousOperator := by
  ext u q
  exact costaCompactJacobiOperator_article_signed_action e u q


end SteklovLean.Costa


