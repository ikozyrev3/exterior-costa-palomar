module

public import SteklovLean.Costa.ArticleWeightedSourceProperness
public import SteklovLean.Costa.EquivariantWeightedHoleSpaces

@[expose] public section

/-! The signed symmetry of an article-equivariant source cancels the signed
normal-speed character in the variable flow time, so the deformed Costa
exterior is invariant under the article's full order-eight group. -/
noncomputable section
namespace SteklovLean.Costa

open Set
open scoped RealInnerProductSpace ContDiff NNReal

/-- The article symmetry action restricted to the actual punctured exterior
at scale `ε`. -/
def costaArticleExteriorAction (ε : ℝ) (e : costaArticleSymmetryGroup)
    (q : CostaArticleExteriorDomain ε) : CostaArticleExteriorDomain ε :=
  ⟨costaArticleSourceAction e q.val, by
    rw [costaArticleSourceAction_position]
    simpa only [e.val.norm_map] using q.property⟩

lemma costaArticleExteriorAction_position (ε : ℝ)
    (e : costaArticleSymmetryGroup) (q : CostaArticleExteriorDomain ε) :
    costaEuclideanTorusMap (costaArticleExteriorAction ε e q).val =
      e.val (costaEuclideanTorusMap q.val) :=
  costaArticleSourceAction_position e q.val

lemma costaArticleExteriorSourceCarrierPoint_action
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hεscale : ε < costaArticleScaleRadius hHM)
    (e : costaArticleSymmetryGroup) (q : CostaArticleExteriorDomain ε) :
    costaArticleExteriorSourceCarrierPoint hHM ε hεscale
        (costaArticleExteriorAction ε e q) =
      costaPhysicalHoleAction ε e
        (costaArticleExteriorSourceCarrierPoint hHM ε hεscale q) := by
  apply Subtype.ext
  change ((costaArticleSourceAction e q.val : costaRegularTorusOpen) :
      CostaParameterTorus) =
    costaArticleFullTorusAction e (q.val.val : CostaParameterTorus)
  rw [costaArticleFullTorusAction_restrict]

lemma costaArticleWeightedSourceTime_action
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (hu : u ∈ costaPhysicalHoleArticleWeightedSource hHM ε hε α)
    (ρ R : ℝ) (normalExtension : CostaAmbient → CostaAmbient)
    (hFequiv : ∀ e : costaArticleSymmetryGroup, ∀ x : CostaAmbient,
      normalExtension (e.val x) =
        costaArticleCharacter e • e.val (normalExtension x))
    (e : costaArticleSymmetryGroup) (q : CostaArticleExteriorDomain ε) :
    costaArticleWeightedSourceTime hHM ε hε hεscale α u
        ρ R normalExtension (costaArticleExteriorAction ε e q) =
      costaArticleCharacter e *
        costaArticleWeightedSourceTime hHM ε hε hεscale α u
          ρ R normalExtension q := by
  let χ := costaArticleCharacter e
  have hsourceValue :
      costaPhysicalHoleWeightedSourceValue hHM ε hε α u
          (costaArticleExteriorSourceCarrierPoint hHM ε hεscale
            (costaArticleExteriorAction ε e q)) =
        χ * costaPhysicalHoleWeightedSourceValue hHM ε hε α u
          (costaArticleExteriorSourceCarrierPoint hHM ε hεscale q) := by
    rw [costaArticleExteriorSourceCarrierPoint_action]
    have hsource :=
      (costaPhysicalHoleArticleWeightedSource_mem hHM ε hε α u).mp hu e
        (costaArticleExteriorSourceCarrierPoint hHM ε hεscale q)
    simpa [costaPhysicalHoleWeightedSourceValue,
      costaWeightedSourceValueContinuousOperator_apply, χ] using hsource
  have hfield := costaArticleCutoffField_equivariant e ρ R normalExtension
    costaArticleEndLabel (costaArticleEndLabel_invariant e) (hFequiv e)
    (costaEuclideanTorusMap q.val)
  have hnormal :
      costaUnitNormal (costaArticleExteriorAction ε e q).val =
        χ • e.val (costaUnitNormal q.val) := by
    change costaUnitNormal (costaArticleSourceAction e q.val) = _
    exact costaArticleSourceAction_normal e q.val
  have hspeed :
      inner ℝ
        (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
          (costaEuclideanTorusMap (costaArticleExteriorAction ε e q).val))
        (costaUnitNormal (costaArticleExteriorAction ε e q).val) =
      inner ℝ
        (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
          (costaEuclideanTorusMap q.val)) (costaUnitNormal q.val) := by
    rw [costaArticleExteriorAction_position, hfield, hnormal]
    simp only [real_inner_smul_left, real_inner_smul_right,
      e.val.inner_map_map]
    have hχ : χ * χ = 1 := by
      dsimp [χ]
      nlinarith [costaArticleCharacter_sq e]
    change χ * (χ * inner ℝ
      (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
        (costaEuclideanTorusMap q.val)) (costaUnitNormal q.val)) = _
    calc
      χ * (χ * inner ℝ
          (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
            (costaEuclideanTorusMap q.val)) (costaUnitNormal q.val)) =
        (χ * χ) * inner ℝ
          (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
            (costaEuclideanTorusMap q.val)) (costaUnitNormal q.val) := by ring
      _ = _ := by rw [hχ, one_mul]
  simp only [costaArticleWeightedSourceTime, hsourceValue, hspeed]
  ring

theorem costaArticleWeightedSourceFlowMap_action
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (hu : u ∈ costaPhysicalHoleArticleWeightedSource hHM ε hε α)
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension)
    (hFequiv : ∀ e : costaArticleSymmetryGroup, ∀ x : CostaAmbient,
      normalExtension (e.val x) =
        costaArticleCharacter e • e.val (normalExtension x))
    (e : costaArticleSymmetryGroup) (q : CostaArticleExteriorDomain ε) :
    costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
      (costaArticleWeightedSourceTime hHM ε hε hεscale α u
        ρ R normalExtension (costaArticleExteriorAction ε e q))
      (costaEuclideanTorusMap (costaArticleExteriorAction ε e q).val) =
    e.val (costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
      (costaArticleWeightedSourceTime hHM ε hε hεscale α u
        ρ R normalExtension q) (costaEuclideanTorusMap q.val)) := by
  let χ := costaArticleCharacter e
  have hχ : χ * χ = 1 := by
    dsimp [χ]
    nlinarith [costaArticleCharacter_sq e]
  have hx : costaEuclideanTorusMap q.val ≠ 0 := by
    intro hz
    have hz' : ‖costaEuclideanTorusMap q.val‖ = 0 := by rw [hz, norm_zero]
    have : ε ≤ 0 := by simpa [hz'] using q.property
    exact (not_le_of_gt hε) this
  have hxe : e.val (costaEuclideanTorusMap q.val) ≠ 0 := by
    intro hz
    apply hx
    have hzero : ‖costaEuclideanTorusMap q.val‖ = 0 := by
      rw [← e.val.norm_map, hz]
      simp
    exact norm_eq_zero.mp hzero
  have htime := costaArticleWeightedSourceTime_action hHM ε hε hεscale α u hu
    ρ R normalExtension hFequiv e q
  have hflow := costaArticleCutoffFlow_equivariant e ρ R hρ hgap
    normalExtension hF (hFequiv e) (costaEuclideanTorusMap q.val) hx
    (χ * costaArticleWeightedSourceTime hHM ε hε hεscale α u
      ρ R normalExtension q)
  have hχtime : χ * (χ * costaArticleWeightedSourceTime hHM ε hε hεscale α u
      ρ R normalExtension q) =
      costaArticleWeightedSourceTime hHM ε hε hεscale α u
        ρ R normalExtension q := by rw [← mul_assoc, hχ, one_mul]
  rw [costaArticleExteriorAction_position, htime]
  simpa [costaArticleCutoffFlowAmbientMap, hx, hxe, χ, hχtime] using hflow

/-- The full variable-time image is invariant under each Costa article
symmetry whenever its source lies in the exact signed-equivariant source
space. The assertion is pointwise on the actual punctured exterior. -/
theorem costaArticleWeightedSourceFlowImage_mapsTo
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (hu : u ∈ costaPhysicalHoleArticleWeightedSource hHM ε hε α)
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension)
    (hFequiv : ∀ e : costaArticleSymmetryGroup, ∀ x : CostaAmbient,
      normalExtension (e.val x) =
        costaArticleCharacter e • e.val (normalExtension x))
    (e : costaArticleSymmetryGroup) :
    Set.MapsTo (e.val : CostaAmbient → CostaAmbient)
      (Set.range fun q : CostaArticleExteriorDomain ε =>
        costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
          (costaArticleWeightedSourceTime hHM ε hε hεscale α u
            ρ R normalExtension q)
          (costaEuclideanTorusMap q.val))
      (Set.range fun q : CostaArticleExteriorDomain ε =>
        costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
          (costaArticleWeightedSourceTime hHM ε hε hεscale α u
            ρ R normalExtension q)
          (costaEuclideanTorusMap q.val)) := by
  rintro x ⟨q, rfl⟩
  exact ⟨costaArticleExteriorAction ε e q,
    costaArticleWeightedSourceFlowMap_action hHM ε hε hεscale α u hu
      ρ R hρ hgap normalExtension hF hFequiv e q⟩

/-- Set-level Costa symmetry of the complete variable-time image. The inverse
group element gives the reverse inclusion, so this is equality rather than
only forward invariance. -/
theorem costaArticleWeightedSourceFlowImage_invariant
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (hu : u ∈ costaPhysicalHoleArticleWeightedSource hHM ε hε α)
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension)
    (hFequiv : ∀ e : costaArticleSymmetryGroup, ∀ x : CostaAmbient,
      normalExtension (e.val x) =
        costaArticleCharacter e • e.val (normalExtension x))
    (e : costaArticleSymmetryGroup) :
    (e.val : CostaAmbient → CostaAmbient) ''
        Set.range (fun q : CostaArticleExteriorDomain ε =>
          costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
            (costaArticleWeightedSourceTime hHM ε hε hεscale α u
              ρ R normalExtension q)
            (costaEuclideanTorusMap q.val)) =
      Set.range (fun q : CostaArticleExteriorDomain ε =>
        costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
          (costaArticleWeightedSourceTime hHM ε hε hεscale α u
            ρ R normalExtension q)
          (costaEuclideanTorusMap q.val)) := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact costaArticleWeightedSourceFlowImage_mapsTo hHM ε hε hεscale α u hu
      ρ R hρ hgap normalExtension hF hFequiv e hx
  · intro y hy
    have hyinv := costaArticleWeightedSourceFlowImage_mapsTo hHM ε hε hεscale α u hu
      ρ R hρ hgap normalExtension hF hFequiv e⁻¹ hy
    refine ⟨(e⁻¹).val y, hyinv, ?_⟩
    simp


end SteklovLean.Costa
