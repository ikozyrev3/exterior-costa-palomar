module

public import SteklovLean.Costa.HaarL2Action

@[expose] public section

/-! Genuine continuous/C2-to-Haar-L2 bridges and projection commutation on
actual Jacobi-domain functions. Flat-area comparison remains separate. -/
noncomputable section
namespace SteklovLean.Costa
open Manifold MeasureTheory
open scoped ENNReal Topology

def costaContinuousToHaarL2 : C(CostaParameterTorus, ℝ) →L[ℝ] CostaTorusHaarL2 :=
  ContinuousMap.toLp 2 costaTorusHaarProbability ℝ

lemma costaContinuousToHaarL2_coeFn (f : C(CostaParameterTorus, ℝ)) :
    (costaContinuousToHaarL2 f : CostaParameterTorus → ℝ) =ᵐ[costaTorusHaarProbability] f :=
  ContinuousMap.coeFn_toLp _ f

lemma costaContinuousToHaarL2_injective : Function.Injective costaContinuousToHaarL2 :=
  ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) costaTorusHaarProbability

lemma costaContinuousToHaarL2_signed_action (e : costaArticleSymmetryGroup)
    (f : C(CostaParameterTorus, ℝ)) :
    costaContinuousToHaarL2 (costaCompactArticleSignedContinuousAction e f) =
      costaHaarL2SignedAction e (costaContinuousToHaarL2 f) := by
  have hc := (measurePreserving_costaArticleFullTorusAction e⁻¹).quasiMeasurePreserving.ae_eq_comp
    (costaContinuousToHaarL2_coeFn f)
  apply Lp.ext
  filter_upwards [costaContinuousToHaarL2_coeFn (costaCompactArticleSignedContinuousAction e f),
    costaHaarL2SignedAction_coeFn e (costaContinuousToHaarL2 f), hc] with q hL hR hC
  rw [hL, hR]
  change costaArticleCharacter e * f (costaArticleFullTorusAction e⁻¹ q) = _
  change (costaContinuousToHaarL2 f) (costaArticleFullTorusAction e⁻¹ q) =
    f (costaArticleFullTorusAction e⁻¹ q) at hC
  rw [hC]

lemma costaContinuousToHaarL2_intertwines (e : costaArticleSymmetryGroup) :
    costaContinuousToHaarL2.toLinearMap.comp (costaCompactArticleSignedContinuousAction e) =
      (costaHaarL2SignedAction e).comp costaContinuousToHaarL2.toLinearMap := by
  apply LinearMap.ext
  intro f
  exact costaContinuousToHaarL2_signed_action e f

lemma costaContinuousToHaarL2_averages :
    costaContinuousToHaarL2.toLinearMap.comp costaCompactC0ArticleAverage =
      costaHaarL2Average.comp costaContinuousToHaarL2.toLinearMap :=
  finiteRepresentationAverage_intertwines costaCompactArticleSignedContinuousRepresentation
    costaHaarL2SignedRepresentation costaContinuousToHaarL2.toLinearMap costaContinuousToHaarL2_intertwines

def costaCompactC2ContinuousInclusion : costaCompactC2ScalarDomain →ₗ[ℝ] C(CostaParameterTorus, ℝ) where
  toFun u := ⟨u.val, u.property.continuous⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma costaCompactC2ContinuousInclusion_intertwines (e : costaArticleSymmetryGroup) :
    costaCompactC2ContinuousInclusion.comp (costaCompactArticleSignedAction e) =
      (costaCompactArticleSignedContinuousAction e).comp costaCompactC2ContinuousInclusion := by
  apply LinearMap.ext
  intro u
  apply ContinuousMap.ext
  intro q
  rfl

lemma costaCompactC2ContinuousInclusion_averages :
    costaCompactC2ContinuousInclusion.comp costaCompactC2ArticleAverage =
      costaCompactC0ArticleAverage.comp costaCompactC2ContinuousInclusion :=
  finiteRepresentationAverage_intertwines costaCompactArticleSignedRepresentation
    costaCompactArticleSignedContinuousRepresentation costaCompactC2ContinuousInclusion
    costaCompactC2ContinuousInclusion_intertwines

def costaCompactC2ToHaarL2 : costaCompactC2ScalarDomain →ₗ[ℝ] CostaTorusHaarL2 :=
  costaContinuousToHaarL2.toLinearMap.comp costaCompactC2ContinuousInclusion

lemma costaCompactC2ToHaarL2_injective : Function.Injective costaCompactC2ToHaarL2 := by
  intro u v huv
  have h := costaContinuousToHaarL2_injective huv
  apply Subtype.ext
  exact congrArg (fun f : C(CostaParameterTorus, ℝ) ↦ (f : CostaParameterTorus → ℝ)) h

lemma costaCompactC2ToHaarL2_average (u : costaCompactC2ScalarDomain) :
    costaCompactC2ToHaarL2 (costaCompactC2ArticleAverage u) =
      costaHaarL2OrthogonalProjection (costaCompactC2ToHaarL2 u) := by
  have h1 := congrArg (fun L ↦ L u) costaCompactC2ContinuousInclusion_averages
  have h2 := congrArg (fun L ↦ L (costaCompactC2ContinuousInclusion u)) costaContinuousToHaarL2_averages
  change costaCompactC2ContinuousInclusion (costaCompactC2ArticleAverage u) =
    costaCompactC0ArticleAverage (costaCompactC2ContinuousInclusion u) at h1
  change costaContinuousToHaarL2 (costaCompactC0ArticleAverage (costaCompactC2ContinuousInclusion u)) =
    costaHaarL2Average (costaContinuousToHaarL2 (costaCompactC2ContinuousInclusion u)) at h2
  change costaContinuousToHaarL2 (costaCompactC2ContinuousInclusion (costaCompactC2ArticleAverage u)) = _
  rw [h1]
  exact h2

def costaCompactJacobiHaarL2Operator : costaCompactC2ScalarDomain →ₗ[ℝ] CostaTorusHaarL2 :=
  costaContinuousToHaarL2.toLinearMap.comp costaCompactJacobiContinuousOperator

lemma costaCompactJacobiHaarL2Operator_average (u : costaCompactC2ScalarDomain) :
    costaCompactJacobiHaarL2Operator (costaCompactC2ArticleAverage u) =
      costaHaarL2OrthogonalProjection (costaCompactJacobiHaarL2Operator u) := by
  have h1 := congrArg (fun L ↦ L u) costaCompactJacobiContinuousOperator_averages
  have h2 := congrArg (fun L ↦ L (costaCompactJacobiContinuousOperator u)) costaContinuousToHaarL2_averages
  change costaCompactJacobiContinuousOperator (costaCompactC2ArticleAverage u) =
    costaCompactC0ArticleAverage (costaCompactJacobiContinuousOperator u) at h1
  change costaContinuousToHaarL2 (costaCompactC0ArticleAverage (costaCompactJacobiContinuousOperator u)) =
    costaHaarL2Average (costaContinuousToHaarL2 (costaCompactJacobiContinuousOperator u)) at h2
  change costaContinuousToHaarL2 (costaCompactJacobiContinuousOperator (costaCompactC2ArticleAverage u)) = _
  rw [h1]
  exact h2

lemma costaCompactJacobiHaarL2Operator_equivariant_kernel_zero (hN : CostaNoEquivariantKernel)
    (u : costaCompactC2ScalarDomain)
    (he : ∀ e : costaArticleSymmetryGroup, ∀ q,
      u.val (costaArticleFullTorusAction e q) = costaArticleCharacter e * u.val q)
    (hJ : costaCompactJacobiHaarL2Operator u = 0) : u.val = 0 := by
  have h0 : costaCompactJacobiContinuousOperator u = 0 :=
    costaContinuousToHaarL2_injective (by
      change costaContinuousToHaarL2 (costaCompactJacobiContinuousOperator u) = 0 at hJ
      simpa only [map_zero] using! hJ)
  apply costaCompactJacobiOperator_equivariant_kernel_zero hN u he
  exact congrArg (fun f : C(CostaParameterTorus, ℝ) ↦ (f : CostaParameterTorus → ℝ)) h0

lemma costaContinuousToHaarL2_denseRange : DenseRange costaContinuousToHaarL2 := by
  exact ContinuousMap.toLp_denseRange ℝ costaTorusHaarProbability ℝ (by norm_num)

end SteklovLean.Costa
