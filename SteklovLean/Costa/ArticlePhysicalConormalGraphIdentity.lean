module

public import SteklovLean.Costa.ArticleBoundaryNormalIdentification
public import SteklovLean.Costa.ArticleConormalChartCoordinates

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Manifold
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- At every article radial-root boundary point, the normalized inverse GT
chart sends the genuine physical conormal to the exact graph conormal. -/
theorem costaArticleBoundary_physicalConormal_graph_identity
    (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ e > 0, ∀ s (hs : 0 < s), s < e → ∀ hn : s < costaBoundaryNormalRadius H,
      let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
      letI := costaPhysicalBoundaryChartedSpace H s hs hat
      ∀ y : ℂ, ‖y‖ = 1 → ∀ radius : ℝ → ℝ,
        (∀ t : ℝ, radius t ∈ Ioo (1/2) (3/2) ∧
          s • (radius t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
          ‖s • (radius t • saddleUnitCircleDirection y t)‖^2 +
            saddleGraphHeight (s • (radius t • saddleUnitCircleDirection y t))^2 = s^2) →
      ∀ hfront : ∀ t : ℝ, costaTorusProjection
        (omega + ((s/Real.pi:ℝ):ℂ)*saddleRescaledBoundaryArticleCoordinate s radius y t) ∈
          frontier (costaPhysicalHoleDomain s),
      let γ := saddleRescaledBoundaryArticleCoordinate s radius y
      let z : ℝ → ℂ := fun t => omega + ((s/Real.pi:ℝ):ℂ)*γ t
      let q := costaPhysicalHoleFrontierCurve s z hfront
      ∀ (hγ : ContDiff ℝ ∞ γ) (t₀ : ℝ)
        (c : CostaBoundaryProjectionFlatteningChart γ t₀)
        (hspeed : (1/2:ℝ) ≤ ‖deriv γ t₀‖)
        (hsecond : ∀ t, ‖deriv (deriv γ) t‖ ≤ 2)
        (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1/8)
        (x : ℝ) (hx : x ∈ costaGTBoundaryInterval),
      let p : CostaGTPlane := (x,0)
      let hp : p ∈ costaGTOuterHalfSquare := ⟨hx,by norm_num⟩
      let E := costaGTPhysicalArticleMap_fderivEquiv s hs ρ hρ hρle γ hγ t₀ c hspeed hsecond p hp
      let t := c.parameterChart.symm (ρ*x)
      let k := ‖deriv γ t‖⁻¹ * deriv (c.parameterChart : ℝ → ℝ) t
      (s*ρ) • E.symm (show ℂ from costaBoundaryMUnitConormal H s hat (q t)) =
        (Real.pi * costaBoundaryConormalScale H s hat (q t) * k) •
          (-deriv c.graphFunction (ρ*x),1+(deriv c.graphFunction (ρ*x))^2) := by
  obtain ⟨e,he,hnormal⟩ := costaArticleBoundary_radialRoot_flatNormal H
  refine ⟨e,he,?_⟩
  intro s hs hse hn hat
  letI := costaPhysicalBoundaryChartedSpace H s hs hat
  intro y hy radius hspec hfront γ z q hγ t₀ c hspeed hsecond ρ hρ hρle x hx p hp E t k
  have hflat := hnormal s hs hse y hy radius hspec hfront t
  change (‖deriv γ t‖⁻¹ : ℝ) • (Complex.I * deriv γ t) = costaBoundaryFlatOutwardNormal s (q t) at hflat
  have hh := costaGTPhysicalArticleMap_normalizedInverse_unitNormal_direct s ρ hs hρ hρle γ hγ t₀ c hspeed hsecond x
    (costaBoundaryConormalScale H s hat (q t)) hx
  change (s*ρ) • E.symm
    (costaBoundaryConormalScale H s hat (q t) •
      ((‖deriv γ t‖⁻¹ : ℝ) • (Complex.I * deriv γ t))) = _ at hh
  change (s*ρ) • E.symm
    (costaBoundaryConormalScale H s hat (q t) • costaBoundaryFlatOutwardNormal s (q t)) = _
  rw [← hflat]
  exact hh

end SteklovLean.Costa
