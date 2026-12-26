module

public import SteklovLean.Costa.LocalNormalExtension

@[expose] public section

/-! Symmetry-average the global smooth extension of the actual Costa Gauss
normal. The trace is preserved on the genuine embedded image. The resulting
smooth article cutoff field is specialized in `ArticleSmoothEquivariantField`;
the global existence of its flow is proved in other files. -/
noncomputable section
namespace SteklovLean.Costa

open Manifold
open scoped BigOperators ContDiff Topology

/-- The signed pullback action of a Costa symmetry on ambient vector fields.
Its fixed fields obey the article's normal-vector equivariance law. -/
def costaAmbientFieldSignedAction : costaArticleSymmetryGroup →*
    Module.End ℝ (CostaAmbient → CostaAmbient) where
  toFun e :=
    { toFun := fun F x => costaArticleCharacter e •
        e.val (F ((e⁻¹).val x))
      map_add' := by
        intro F G
        funext x
        change costaArticleCharacter e • e.val
          (F ((e⁻¹).val x) + G ((e⁻¹).val x)) =
          costaArticleCharacter e • e.val (F ((e⁻¹).val x)) +
            costaArticleCharacter e • e.val (G ((e⁻¹).val x))
        rw [map_add, smul_add]
      map_smul' := by
        intro c F
        funext x
        change costaArticleCharacter e • e.val
          (c • F ((e⁻¹).val x)) = c • _
        rw [map_smul, smul_comm] }
  map_one' := by
    ext F x j
    have hc : costaArticleCharacter 1 = 1 := costaArticleCharacterHom.map_one
    change (costaArticleCharacter 1 • (1 : costaArticleSymmetryGroup).val
      (F (((1 : costaArticleSymmetryGroup)⁻¹).val x))).ofLp j = (F x).ofLp j
    rw [hc]
    simp
  map_mul' e f := by
    ext F x j
    have hc := costaArticleCharacterHom.map_mul e f
    change costaArticleCharacter (e * f) =
      costaArticleCharacter e * costaArticleCharacter f at hc
    change (costaArticleCharacter (e * f) • (e * f).val
        (F (((e * f)⁻¹).val x))).ofLp j =
      (costaArticleCharacter e • e.val
        (costaArticleCharacter f • f.val (F ((f⁻¹).val ((e⁻¹).val x))))).ofLp j
    rw [hc, mul_inv_rev]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, LinearIsometryEquiv.coe_mul,
      LinearIsometryEquiv.coe_inv, Function.comp_apply, map_smul, smul_smul]

/-- Average an ambient vector field over the actual order-eight Costa group,
with the vertical character matching the transformation law of the unit
normal. -/
def costaAmbientFieldSignedAverage : (CostaAmbient → CostaAmbient) →ₗ[ℝ]
    (CostaAmbient → CostaAmbient) :=
  finiteRepresentationAverage costaAmbientFieldSignedAction

lemma costaAmbientFieldSignedAverage_formula (F : CostaAmbient → CostaAmbient) :
    costaAmbientFieldSignedAverage F =
      (Fintype.card costaArticleSymmetryGroup : ℝ)⁻¹ •
        ∑ e : costaArticleSymmetryGroup,
        (fun x : CostaAmbient => costaArticleCharacter e •
          e.val (F ((e⁻¹).val x))) := by
  rfl

lemma costaAmbientFieldSignedAverage_apply (F : CostaAmbient → CostaAmbient)
    (x : CostaAmbient) :
    costaAmbientFieldSignedAverage F x =
      (Fintype.card costaArticleSymmetryGroup : ℝ)⁻¹ •
        ∑ e : costaArticleSymmetryGroup,
          costaArticleCharacter e • e.val (F ((e⁻¹).val x)) := by
  rw [costaAmbientFieldSignedAverage_formula]
  simp only [Pi.smul_apply, Finset.sum_apply]


theorem costaAmbientFieldSignedAverage_contMDiff_infty
    (F : CostaAmbient → CostaAmbient)
    (hF : ContMDiff 𝓘(ℝ, CostaAmbient) 𝓘(ℝ, CostaAmbient) ∞ F) :
    ContMDiff 𝓘(ℝ, CostaAmbient) 𝓘(ℝ, CostaAmbient) ∞
      (costaAmbientFieldSignedAverage F) := by
  rw [costaAmbientFieldSignedAverage_formula]
  have hsum : ContMDiff 𝓘(ℝ, CostaAmbient) 𝓘(ℝ, CostaAmbient) ∞
      (∑ e : costaArticleSymmetryGroup,
        fun x : CostaAmbient => costaArticleCharacter e •
          e.val (F ((e⁻¹).val x))) := by
    change ContMDiff 𝓘(ℝ, CostaAmbient) 𝓘(ℝ, CostaAmbient) ∞
      (fun x : CostaAmbient => ∑ e : costaArticleSymmetryGroup,
        costaArticleCharacter e • e.val (F ((e⁻¹).val x)))
    apply ContMDiff.sum
    intro e he
    have hleft : ContMDiff 𝓘(ℝ, CostaAmbient) 𝓘(ℝ, CostaAmbient) ∞
        (fun x : CostaAmbient => (e.val) x) :=
      e.val.toContinuousLinearMap.contDiff.contMDiff
    have hright : ContMDiff 𝓘(ℝ, CostaAmbient) 𝓘(ℝ, CostaAmbient) ∞
        (fun x : CostaAmbient => (e⁻¹).val x) :=
      (e⁻¹).val.toContinuousLinearMap.contDiff.contMDiff
    have hpre : ContMDiff 𝓘(ℝ, CostaAmbient) 𝓘(ℝ, CostaAmbient) ∞
        (fun x => F ((e⁻¹).val x)) := hF.comp hright
    have hpost : ContMDiff 𝓘(ℝ, CostaAmbient) 𝓘(ℝ, CostaAmbient) ∞
        (fun x => e.val (F ((e⁻¹).val x))) := hleft.comp hpre
    have hchar : ContMDiff 𝓘(ℝ, CostaAmbient) 𝓘(ℝ, ℝ) ∞
        (fun _ : CostaAmbient => costaArticleCharacter e) := contMDiff_const
    exact hchar.smul hpost
  exact (contMDiff_const : ContMDiff 𝓘(ℝ, CostaAmbient) 𝓘(ℝ, ℝ) ∞
    (fun _ : CostaAmbient => (Fintype.card costaArticleSymmetryGroup : ℝ)⁻¹)).smul hsum

theorem costaAmbientFieldSignedAverage_equivariant
    (F : CostaAmbient → CostaAmbient) (e : costaArticleSymmetryGroup)
    (x : CostaAmbient) :
    costaAmbientFieldSignedAverage F (e.val x) =
      costaArticleCharacter e • e.val (costaAmbientFieldSignedAverage F x) := by
  have hfixed := finiteRepresentationAverage_invariant costaAmbientFieldSignedAction F e
  have hpoint := congrArg (fun H : CostaAmbient → CostaAmbient => H (e.val x)) hfixed
  change costaArticleCharacter e • e.val
      (costaAmbientFieldSignedAverage F ((e⁻¹).val (e.val x))) =
    costaAmbientFieldSignedAverage F (e.val x) at hpoint
  have hinv : (e⁻¹).val (e.val x) = x := (e.val).symm_apply_apply x
  rw [hinv] at hpoint
  exact hpoint.symm

theorem exists_costa_equivariantCinf_ambient_normal_extension
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ F : CostaAmbient → CostaAmbient,
      ContMDiff 𝓘(ℝ, CostaAmbient) 𝓘(ℝ, CostaAmbient) ∞ F ∧
      (∀ q : costaRegularTorusOpen, F (costaEuclideanTorusMap q) = costaUnitNormal q) ∧
      ∀ e : costaArticleSymmetryGroup, ∀ x : CostaAmbient,
        F (e.val x) = costaArticleCharacter e • e.val (F x) := by
  obtain ⟨F, hF, htrace⟩ := exists_costaCinf_ambient_normal_extension hHM
  refine ⟨costaAmbientFieldSignedAverage F,
    costaAmbientFieldSignedAverage_contMDiff_infty F hF, ?_, ?_⟩
  · intro q
    have hterm : ∀ e : costaArticleSymmetryGroup,
        costaArticleCharacter e • e.val
          (F ((e⁻¹).val (costaEuclideanTorusMap q))) = costaUnitNormal q := by
      intro e
      let q' := costaArticleSourceAction e⁻¹ q
      have hpos : costaEuclideanTorusMap q' =
          (e⁻¹).val (costaEuclideanTorusMap q) := by
        exact costaArticleSourceAction_position e⁻¹ q
      have hnormal := costaArticleSourceAction_normal e⁻¹ q
      have hchar : costaArticleCharacter e * costaArticleCharacter e⁻¹ = 1 := by
        change costaArticleCharacterHom e * costaArticleCharacterHom e⁻¹ = 1
        rw [← costaArticleCharacterHom.map_mul, mul_inv_cancel,
          costaArticleCharacterHom.map_one]
      rw [← hpos, htrace q', hnormal]
      rw [map_smul]
      rw [smul_smul, hchar]
      simp [LinearIsometryEquiv.apply_symm_apply]
    have hsum : (∑ e : costaArticleSymmetryGroup,
        costaArticleCharacter e • e.val
          (F ((e⁻¹).val (costaEuclideanTorusMap q)))) =
        (Fintype.card costaArticleSymmetryGroup : ℝ) • costaUnitNormal q := by
      simp only [hterm, Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul ℝ]
    rw [costaAmbientFieldSignedAverage_apply, hsum,
      fintype_card_costaArticleSymmetryGroup]
    simp [smul_smul]
  · intro e x
    exact costaAmbientFieldSignedAverage_equivariant F e x


end SteklovLean.Costa
