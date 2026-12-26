module

public import SteklovLean.Costa.ArticleCompactCutoffFlowInjectivity

@[expose] public section

/-! The actual article flow is a closed embedding once its global
injectivity and properness estimates are combined. -/
noncomputable section
namespace SteklovLean.Costa

open scoped Topology ContDiff NNReal

set_option maxHeartbeats 5000000

/-- The variable-time article flow hits the physical sphere exactly at the
original physical boundary. This follows from exact radial preservation on
the inner meridian plateau and the no-entry barrier for the outer flow. -/
theorem costaArticleWeightedSourceActualFlowMap_sphere_preimage
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) (hερ : ε ≤ 2 * ρ)
    (q : CostaArticleExteriorDomain ε) :
    ε ≤ ‖costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
      ρ R hρ hgap normalExtension hF q‖ ∧
    (‖costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
      ρ R hρ hgap normalExtension hF q‖ = ε ↔
      ‖costaEuclideanTorusMap q.val‖ = ε) := by
  let x := costaEuclideanTorusMap q.val
  have hx : x ≠ 0 := by
    intro hz
    have hle : ε ≤ 0 := by simpa [x, hz] using q.property
    exact (not_le_of_gt hε) hle
  have hbehavior := costaArticleCutoffFlowAmbientMap_norm_behavior
    ρ R hρ hgap normalExtension hF x hx
    (costaArticleWeightedSourceTime hHM ε hε hεscale α u
      ρ R normalExtension q)
  change ε ≤ ‖costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
      (costaArticleWeightedSourceTime hHM ε hε hεscale α u
        ρ R normalExtension q) x‖ ∧
    (‖costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
      (costaArticleWeightedSourceTime hHM ε hε hεscale α u
        ρ R normalExtension q) x‖ = ε ↔ ‖x‖ = ε)
  by_cases hinner : ‖x‖ ≤ 2 * ρ
  · have hpreserve := hbehavior.1 hinner
    constructor
    · rw [hpreserve]
      simpa [x] using q.property
    · rw [hpreserve]
  · have houter : 2 * ρ < ‖costaArticleCutoffFlowAmbientMap
        ρ R hρ hgap normalExtension hF
        (costaArticleWeightedSourceTime hHM ε hε hεscale α u
          ρ R normalExtension q) x‖ :=
      hbehavior.2 (lt_of_not_ge hinner)
    constructor
    · linarith
    · constructor
      · intro himage
        rw [himage] at houter
        linarith
      · intro hsource
        have hsourceOuter : 2 * ρ < ‖x‖ := lt_of_not_ge hinner
        rw [hsource] at hsourceOuter
        linarith

/-- After rescaling the flow image by the article's factor `1/ε`, it lies
outside the unit ball and its unit-sphere preimage is exactly the original
physical boundary. -/
theorem costaArticleWeightedSourceActualFlowMap_rescaled_exterior
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) (hερ : ε ≤ 2 * ρ)
    (q : CostaArticleExteriorDomain ε) :
    1 ≤ ‖(ε⁻¹ : ℝ) • costaArticleWeightedSourceActualFlowMap
        hHM ε hε hεscale α u ρ R hρ hgap normalExtension hF q‖ ∧
      (‖(ε⁻¹ : ℝ) • costaArticleWeightedSourceActualFlowMap
          hHM ε hε hεscale α u ρ R hρ hgap normalExtension hF q‖ = 1 ↔
        ‖costaEuclideanTorusMap q.val‖ = ε) := by
  have hsource := costaArticleWeightedSourceActualFlowMap_sphere_preimage
    hHM ε hε hεscale α u ρ R hρ hgap normalExtension hF hερ q
  let y := costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
    ρ R hρ hgap normalExtension hF q
  have hscale : ‖(ε⁻¹ : ℝ) • y‖ = ‖y‖ / ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
    simp [div_eq_mul_inv, mul_comm]
  constructor
  · rw [hscale]
    apply (le_div_iff₀ hε).2
    simpa [y] using hsource.1
  · rw [hscale]
    constructor
    · intro hunit
      have hy : ‖y‖ = ε := by
        have hmul := (div_eq_iff (ne_of_gt hε)).mp hunit
        simpa using hmul
      exact hsource.2.mp hy
    · intro hboundary
      have hy : ‖y‖ = ε := hsource.2.mpr hboundary
      rw [hy]
      exact div_self hε.ne'


end SteklovLean.Costa
