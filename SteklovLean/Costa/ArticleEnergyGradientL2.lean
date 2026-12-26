module

public import SteklovLean.Costa.ArticleEnergyL2

@[expose] public section

/-! The first jet of the actual weighted value has an L² reading controlled
by the article's shifted energy. The reading therefore extends to the energy
completion, giving a concrete weak-gradient component there. -/

noncomputable section
set_option linter.style.haveILetI false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000
namespace SteklovLean.Costa

open MeasureTheory
open Filter
open scoped NNReal Topology

/-- Evaluation of a continuous real-linear covector on a fixed unit direction. -/
def costaPhysicalHoleJetDirection
    (ε : ℝ) (z : ℂ)
    (g : C(CostaPhysicalHoleCarrier ε, ℂ →L[ℝ] ℝ)) :
    C(CostaPhysicalHoleCarrier ε, ℝ) :=
  ⟨fun q => g q z,
    (ContinuousLinearMap.apply ℝ ℝ z).continuous.comp g.continuous⟩

@[simp] theorem costaPhysicalHoleJetDirection_apply
    (ε : ℝ) (z : ℂ)
    (g : C(CostaPhysicalHoleCarrier ε, ℂ →L[ℝ] ℝ))
    (q : CostaPhysicalHoleCarrier ε) :
    costaPhysicalHoleJetDirection ε z g q = g q z := rfl

theorem costaArticlePhysicalHoleEnergySource_toSource_add_gradient
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (u v : costaArticlePhysicalHoleEnergySource hHM ε hε ha hn α) :
    (u + v).toSource = u.toSource + v.toSource := rfl

theorem costaArticlePhysicalHoleEnergySource_toSource_smul_gradient
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (c : ℝ) (u : costaArticlePhysicalHoleEnergySource hHM ε hε ha hn α) :
    (c • u).toSource = c • u.toSource := rfl

/-- The directional derivative of the actual geometric value as an L² map
on the article's shifted-energy source. Its bound uses the physical flat-area
measure and requires `z` to be a unit vector in the flat conformal coordinate. -/
noncomputable def costaArticlePhysicalHoleEnergyGradientDirectionL2
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (z : ℂ) (hz : ‖z‖ = 1) :
    costaArticlePhysicalHoleEnergySource hHM ε hε ha hn α →L[ℝ]
      Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure ε) := by
  let L : costaArticlePhysicalHoleEnergySource hHM ε hε ha hn α →ₗ[ℝ]
      Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure ε) := {
    toFun := fun u => costaPhysicalHoleValueL2 ε
      (costaPhysicalHoleJetDirection ε z u.toSource.val.2.1)
    map_add' := by
      intro u v
      have hj : (u + v).toSource.val.2.1 =
          u.toSource.val.2.1 + v.toSource.val.2.1 := by
        rw [costaArticlePhysicalHoleEnergySource_toSource_add_gradient]
        rfl
      have hf : costaPhysicalHoleJetDirection ε z (u.toSource.val.2.1 +
          v.toSource.val.2.1) =
          costaPhysicalHoleJetDirection ε z u.toSource.val.2.1 +
            costaPhysicalHoleJetDirection ε z v.toSource.val.2.1 := by
        ext q
        rfl
      rw [hj, hf, map_add]
    map_smul' := by
      intro c u
      have hj : (c • u).toSource.val.2.1 = c • u.toSource.val.2.1 := by
        rw [costaArticlePhysicalHoleEnergySource_toSource_smul_gradient]
        rfl
      have hf : costaPhysicalHoleJetDirection ε z (c • u.toSource.val.2.1) =
          c • costaPhysicalHoleJetDirection ε z u.toSource.val.2.1 := by
        ext q
        change (c • u.toSource.val.2.1 q) z = c • (u.toSource.val.2.1 q z)
        simp [smul_eq_mul]
      rw [hj, hf]
      simp
  }
  refine L.mkContinuous 1 ?_
  intro u
  rw [one_mul]
  let grad := u.toSource.val.2.1
  let val := costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource
  let density := costaArticlePhysicalHoleH1Density hHM ε hε α u.toSource
  have hgrad : Continuous grad := grad.continuous
  have hval : Continuous val :=
    costaPhysicalHoleWeightedSourceValue_continuous hHM ε hε α u.toSource
  have hcoord : Continuous (costaPhysicalHoleJetDirection ε z grad) :=
    (ContinuousLinearMap.apply ℝ ℝ z).continuous.comp hgrad
  let μ := costaPhysicalHoleFlatAreaMeasure ε
  letI : IsFiniteMeasure μ := costaPhysicalHoleFlatAreaMeasure_isFinite ε
  have hcoordInt : Integrable
      (fun q : CostaPhysicalHoleCarrier ε =>
        (costaPhysicalHoleJetDirection ε z grad q) ^ 2) μ :=
    (hcoord.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hden : Continuous density := by
    change Continuous (fun q => ‖grad q‖ ^ 2 + (val q) ^ 2)
    exact ((hgrad.norm.pow 2).add (hval.pow 2))
  have hdenInt : Integrable density μ :=
    hden.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpoint : ∀ q : CostaPhysicalHoleCarrier ε,
      (costaPhysicalHoleJetDirection ε z grad q) ^ 2 ≤ density q := by
    intro q
    have heval : ‖grad q z‖ ≤ ‖grad q‖ := by
      calc
        ‖grad q z‖ ≤ ‖grad q‖ * ‖z‖ := (grad q).le_opNorm z
        _ = ‖grad q‖ := by rw [hz]; ring
    change (grad q z) ^ 2 ≤ ‖grad q‖ ^ 2 + (val q) ^ 2
    have hsqcoord : (grad q z) ^ 2 ≤ ‖grad q‖ ^ 2 := by
      calc
        (grad q z) ^ 2 = ‖grad q z‖ ^ 2 := by
          rw [Real.norm_eq_abs, sq_abs]
        _ ≤ ‖grad q‖ ^ 2 := by
          nlinarith [sq_nonneg (‖grad q‖ - ‖grad q z‖),
            norm_nonneg (grad q), norm_nonneg (grad q z)]
    have hval : 0 ≤ (val q) ^ 2 := sq_nonneg (val q)
    linarith
  have hcoordH1 :
      (∫ q, (costaPhysicalHoleJetDirection ε z grad q) ^ 2 ∂μ) ≤
        costaArticlePhysicalHoleH1Energy hHM ε hε α u.toSource := by
    change (∫ q, (costaPhysicalHoleJetDirection ε z grad q) ^ 2 ∂μ) ≤
      ∫ q, density q ∂μ
    exact integral_mono hcoordInt hdenInt hpoint
  have henergy : costaArticlePhysicalHoleH1Energy hHM ε hε α u.toSource ≤
      costaArticlePhysicalHoleShiftedBilinForm hHM ε hε ha α
        u.toSource u.toSource :=
    costaArticlePhysicalHoleShiftedBilinForm_controls_h1
      hHM ε hε ha α u.toSource
  have hnorm : costaArticlePhysicalHoleShiftedBilinForm hHM ε hε ha α
      u.toSource u.toSource = ‖u‖ ^ 2 := by
    change costaArticlePhysicalHoleEnergyInner hHM ε hε ha hn α u u = _
    exact real_inner_self_eq_norm_sq u
  have hsq : ‖L u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ (costaPhysicalHoleValueL2 ε
      (costaPhysicalHoleJetDirection ε z grad))
      (costaPhysicalHoleValueL2 ε (costaPhysicalHoleJetDirection ε z grad)) ≤ _
    rw [costaPhysicalHoleValueL2_inner]
    calc
      _ ≤ costaArticlePhysicalHoleH1Energy hHM ε hε α u.toSource := by
        simpa only [pow_two] using hcoordH1
      _ ≤ costaArticlePhysicalHoleShiftedBilinForm hHM ε hε ha α
          u.toSource u.toSource := henergy
      _ = ‖u‖ ^ 2 := hnorm
  nlinarith [norm_nonneg (L u), norm_nonneg u]

/-- Unique continuous extension of the unit-direction derivative reading to
the completion of the article's shifted-energy source. -/
noncomputable def costaArticlePhysicalHoleCompletedGradientDirectionL2
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (z : ℂ) (hz : ‖z‖ = 1) :
    costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α →L[ℝ]
      Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure ε) :=
  (costaArticlePhysicalHoleEnergyGradientDirectionL2
    hHM ε hε ha hn α z hz).fromCompletion

theorem costaArticlePhysicalHoleCompletedGradientDirectionL2_apply
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (z : ℂ) (hz : ‖z‖ = 1)
    (u : costaArticlePhysicalHoleEnergySource hHM ε hε ha hn α) :
    costaArticlePhysicalHoleCompletedGradientDirectionL2
      hHM ε hε ha hn α z hz
        (costaArticlePhysicalHoleEnergyCompletionEmbedding hHM ε hε ha hn α u) =
      costaPhysicalHoleValueL2 ε
        (costaPhysicalHoleJetDirection ε z u.toSource.val.2.1) := by
  change (costaArticlePhysicalHoleEnergyGradientDirectionL2
    hHM ε hε ha hn α z hz).fromCompletion (u : UniformSpace.Completion _) = _
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  rfl


end SteklovLean.Costa
