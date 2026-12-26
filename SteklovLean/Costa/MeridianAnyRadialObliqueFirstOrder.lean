module

public import SteklovLean.Costa.MeridianActualBoundaryObliqueFirstOrder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- The actual oblique coefficient controls apply to every radial-root
witness and every propositionally equal article boundary curve. -/
theorem costaMeridian_anyRadial_oblique_first_order
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∃ δ > 0, ∀ ε (hε : 0 < ε), ε < δ → ∀ hr : ε < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H ε hε hr
      letI := costaExteriorChartedSpace_isManifold H ε hε hr
      ∀ y : ℂ, ‖y‖ = 1 → ∀ radius : ℝ → ℝ,
        (∀ t : ℝ, radius t ∈ Ioo (1/2) (3/2) ∧
          ε • (radius t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
          ‖ε • (radius t • saddleUnitCircleDirection y t)‖^2 +
            saddleGraphHeight (ε • (radius t • saddleUnitCircleDirection y t))^2 = ε^2) →
      ∀ γ : ℝ → ℂ, γ = saddleRescaledBoundaryArticleCoordinate ε radius y →
      ∃ hn : ε < costaBoundaryNormalRadius H,
      let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
      letI := costaPhysicalBoundaryChartedSpace H ε hε hat
      letI := costaPhysicalBoundary_isManifold H ε hε hat
      ∀ (t₀ : ℝ) (c : CostaBoundaryProjectionFlatteningChart γ t₀)
        (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1/8),
      ∃ β₁ β₂ d₁ d₂ : ℝ → ℝ,
      (∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ β₁ x ∧ ContDiffAt ℝ ∞ β₂ x) ∧
      (∀ x ∈ costaGTBoundaryInterval,
        HasDerivAt β₁ (d₁ x) x ∧ HasDerivAt β₂ (d₂ x) x ∧
        |d₁ x| ≤ ρ*C ∧ |d₂ x| ≤ ρ*C) ∧
      (∀ x ∈ costaGTBoundaryInterval, ∀ w ∈ costaGTBoundaryInterval,
        |d₁ x-d₁ w| ≤ (C*ρ*ρ^(α:ℝ))*|x-w|^(α:ℝ) ∧
        |d₂ x-d₂ w| ≤ (C*ρ*ρ^(α:ℝ))*|x-w|^(α:ℝ)) ∧
      ∀ (hγ' : ContDiff ℝ ∞ γ) (hspeed : (1/2:ℝ) ≤ ‖deriv γ t₀‖)
        (hsecond : ∀ t, ‖deriv (deriv γ) t‖ ≤ 2)
        (x : ℝ) (hx : x ∈ costaGTBoundaryInterval)
        (p : costaRegularExteriorSet ε) (hp : p.val ∈ frontier (costaPhysicalHoleDomain ε)),
        p.val = costaTorusProjection (costaGTPhysicalArticleMap γ t₀ ε ρ c (x,0)) →
        ∀ v : Plane, mvfderiv SurfaceModel (fun p : costaRegularExteriorSet ε => D.position p.val) p v =
          D.position p.val - (inner ℝ (D.normal p.val) (D.position p.val) / D.theta p.val) •
            D.field (D.position p.val) →
        let E := costaGTPhysicalArticleMap_fderivEquiv ε hε ρ hρ hρle γ hγ' t₀ c
          hspeed hsecond (x,0) ⟨hx,by norm_num⟩
        let V : ℂ := mfderiv SurfaceModel 𝓘(ℝ, ℂ)
          (Subtype.val : costaRegularExteriorSet ε → CostaParameterTorus) p v
        ((- (ρ • E.symm V)) : CostaGTPlane) = (β₁ x,β₂ x) := by
  obtain ⟨C,hC,δ,hδ,hactual⟩ := costaMeridian_actualBoundary_oblique_first_order H D ha α hα hα1
  refine ⟨C,hC,δ,hδ,?_⟩
  intro ε hε he hr
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro y hy radius hspec γ hγeq
  obtain ⟨hn,r,hradius,hrspec,hrγ,hfront,hunique,hcharts⟩ := hactual ε hε he hr y hy
  have heq : r = radius := (hunique radius hspec).symm
  subst r
  subst γ
  exact ⟨hn,hcharts⟩

end SteklovLean.Costa
