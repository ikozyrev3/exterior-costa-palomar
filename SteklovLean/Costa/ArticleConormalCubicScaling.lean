module

public import SteklovLean.Costa.ArticleConormalChartCoordinates
public import SteklovLean.Costa.MeridianDirectionProfile

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Manifold
open scoped ContDiff RealInnerProductSpace Manifold Topology
set_option maxHeartbeats 4000000

/-- An actual cubic meridian-direction error becomes a quadratic correction
in the normalized physical graph chart. The formula retains both the frame
coordinates and the graph shear. -/
theorem costaGTPhysicalArticleMap_normalizedInverse_cubic
    (ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) (hρle : ρ ≤ 1/8)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hspeed : (1/2 : ℝ) ≤ ‖deriv γ t₀‖)
    (hsecond : ∀ t, ‖deriv (deriv γ) t‖ ≤ 2)
    (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare) (w : ℂ) :
    let E := costaGTPhysicalArticleMap_fderivEquiv ε hε ρ hρ hρle γ hγ t₀ c hspeed hsecond p hp
    let q := costaBoundaryProjectionVectorCoordinates γ t₀ w
    ρ • E.symm (ε^3 • w) = (ε^2*Real.pi) •
      (q.1,q.2 - deriv c.graphFunction (ρ*p.1)*q.1) := by
  intro E q
  have hh := costaGTPhysicalArticleMap_normalizedInverse_formula_direct
    ε ρ hε hρ hρle γ hγ t₀ c hspeed hsecond p hp w
  change (ε*ρ) • E.symm w = Real.pi •
    (q.1,q.2 - deriv c.graphFunction (ρ*p.1)*q.1) at hh
  calc
    ρ • E.symm (ε^3 • w) = ε^2 • ((ε*ρ) • E.symm w) := by
      simp only [map_smul,smul_smul]
      congr 1
      ring
    _ = (ε^2*Real.pi) • (q.1,q.2 - deriv c.graphFunction (ρ*p.1)*q.1) := by
      rw [hh,smul_smul]

/-- The genuine meridian direction correction has the exact quadratic
profile in any physical GT chart at the same boundary point. -/
theorem costaMeridian_actualDirection_normalizedInverse_profile
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) :
    ∃ P : ℝ × ℂ → ℂ, ContDiff ℝ ∞ P ∧ ∃ δ > 0,
    ∀ ε (hε : 0 < ε), ε < δ →
    ∀ (hr : ε < costaExteriorAtlasRadius H) (hn : ε < costaBoundaryNormalRadius H),
    letI := costaExteriorChartedSpace H ε hε hr
    letI := costaExteriorChartedSpace_isManifold H ε hε hr
    let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
    ∀ (a : costaRegularExteriorSet ε) (hfront : a.val ∈ frontier (costaPhysicalHoleDomain ε))
      (y : ℂ), ‖ε • y‖ < δ → a.val = costaTorusProjection (omega + ε • y) →
      ∀ v : Plane, mvfderiv SurfaceModel (fun p : costaRegularExteriorSet ε => D.position p.val) a v =
        D.position a.val - (inner ℝ (D.normal a.val) (D.position a.val) / D.theta a.val) •
          D.field (D.position a.val) →
      ∀ (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1/8)
        (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (t₀ : ℝ)
        (c : CostaBoundaryProjectionFlatteningChart γ t₀)
        (hspeed : (1/2 : ℝ) ≤ ‖deriv γ t₀‖)
        (hsecond : ∀ t, ‖deriv (deriv γ) t‖ ≤ 2)
        (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare),
        a.val = costaTorusProjection (costaGTPhysicalArticleMap γ t₀ ε ρ c p) →
      let E := costaGTPhysicalArticleMap_fderivEquiv ε hε ρ hρ hρle γ hγ t₀ c hspeed hsecond p hp
      let V : ℂ := mfderiv SurfaceModel 𝓘(ℝ, ℂ)
        (Subtype.val : costaRegularExteriorSet ε → CostaParameterTorus) a v
      let q := costaBoundaryProjectionVectorCoordinates γ t₀ (P (ε,y))
      ρ • E.symm (V + ε • (show ℂ from costaBoundaryMUnitConormal H ε hat ⟨a.val,hfront⟩)) =
        (ε^2*Real.pi) • (q.1,q.2 - deriv c.graphFunction (ρ*p.1)*q.1) := by
  obtain ⟨P,hP,δ,hδ,hprofile⟩ := costa_meridian_direction_profile H D ha
  refine ⟨P,hP,δ,hδ,?_⟩
  intro ε hε hεsmall hr hn
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro hat a hfront y hy hpoint v hv ρ hρ hρle γ hγ t₀ c hspeed hsecond p hp hchart E V q
  have hh := hprofile ε hε hεsmall hr hn a hfront y hy hpoint v hv
  change V + ε • (show ℂ from costaBoundaryMUnitConormal H ε hat ⟨a.val,hfront⟩) = ε^3 • P (ε,y) at hh
  rw [hh]
  exact costaGTPhysicalArticleMap_normalizedInverse_cubic ε ρ hε hρ hρle γ hγ t₀ c hspeed hsecond p hp (P (ε,y))

end SteklovLean.Costa
