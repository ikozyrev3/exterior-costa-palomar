module

public import SteklovLean.Costa.ArticleBoundaryChartPoint
public import SteklovLean.Costa.ArticleBoundaryProfileShear
public import SteklovLean.Costa.ArticleConormalCubicScaling

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- On the actual article boundary, the exact meridian-direction correction
has graph-coordinate components with uniformly controlled first derivatives.
The pointwise identity refers to the same physical boundary point. -/
theorem costaMeridian_actualBoundary_correction_first_order
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : α ≤ 1) :
    ∃ P : ℝ × ℂ → ℂ, ContDiff ℝ ∞ P ∧ ∃ C > 0, ∃ e > 0,
    ∀ ε (hε : 0 < ε), ε < e →
    ∀ (hr : ε < costaExteriorAtlasRadius H) (hn : ε < costaBoundaryNormalRadius H),
    letI := costaExteriorChartedSpace H ε hε hr
    letI := costaExteriorChartedSpace_isManifold H ε hε hr
    let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
    ∀ y : ℂ, ‖y‖ = 1 → ∀ radius : ℝ → ℝ,
      (∀ t : ℝ, radius t ∈ Ioo (1/2) (3/2) ∧
        ε • (radius t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
        ‖ε • (radius t • saddleUnitCircleDirection y t)‖^2 +
          saddleGraphHeight (ε • (radius t • saddleUnitCircleDirection y t))^2 = ε^2) →
    let γ := saddleRescaledBoundaryArticleCoordinate ε radius y
    ∀ (hγ : ContDiff ℝ ∞ γ) (t₀ : ℝ)
      (c : CostaBoundaryProjectionFlatteningChart γ t₀)
      (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1/8),
    let f : ℝ → ℂ := fun x => P (ε,Real.pi⁻¹ • γ (c.parameterChart.symm (ρ*x)))
    let q : ℝ → ℝ × ℝ := fun x => costaBoundaryProjectionVectorCoordinates γ t₀ (f x)
    let G₁ : ℝ → ℝ := fun x => (ε^2*Real.pi)*(q x).1
    let G₂ : ℝ → ℝ := fun x => (ε^2*Real.pi)*((q x).2-deriv c.graphFunction (ρ*x)*(q x).1)
    ∃ d₁ d₂ : ℝ → ℝ,
      (∀ x ∈ costaGTBoundaryInterval,
        HasDerivAt G₁ (d₁ x) x ∧ HasDerivAt G₂ (d₂ x) x ∧
          |d₁ x| ≤ ε^2*ρ*C ∧ |d₂ x| ≤ ε^2*ρ*C) ∧
      (∀ x ∈ costaGTBoundaryInterval, ∀ w ∈ costaGTBoundaryInterval,
        |d₁ x-d₁ w| ≤ (ε^2*C*ρ*ρ^(α:ℝ))*|x-w|^(α:ℝ) ∧
        |d₂ x-d₂ w| ≤ (ε^2*C*ρ*ρ^(α:ℝ))*|x-w|^(α:ℝ)) ∧
      ∀ (x : ℝ) (hx : x ∈ costaGTBoundaryInterval)
        (hspeed : (1/2:ℝ) ≤ ‖deriv γ t₀‖)
        (hsecond : ∀ t, ‖deriv (deriv γ) t‖ ≤ 2)
        (a : costaRegularExteriorSet ε) (hfront : a.val ∈ frontier (costaPhysicalHoleDomain ε)),
        a.val = costaTorusProjection (costaGTPhysicalArticleMap γ t₀ ε ρ c (x,0)) →
        ∀ v : Plane, mvfderiv SurfaceModel (fun p : costaRegularExteriorSet ε => D.position p.val) a v =
          D.position a.val - (inner ℝ (D.normal a.val) (D.position a.val) / D.theta a.val) •
            D.field (D.position a.val) →
        let E := costaGTPhysicalArticleMap_fderivEquiv ε hε ρ hρ hρle γ hγ t₀ c hspeed hsecond
          (x,0) ⟨hx,by norm_num⟩
        let V : ℂ := mfderiv SurfaceModel 𝓘(ℝ, ℂ)
          (Subtype.val : costaRegularExteriorSet ε → CostaParameterTorus) a v
        ρ • E.symm (V + ε • (show ℂ from costaBoundaryMUnitConormal H ε hat ⟨a.val,hfront⟩)) =
          (G₁ x,G₂ x) := by
  obtain ⟨P,hP,δ,hδ,hidentity⟩ := costaMeridian_actualDirection_normalizedInverse_profile H D ha
  obtain ⟨A,hA,a,ha',hshear⟩ := costaArticleBoundary_scaledProfile_shear_first_order P hP α hα
  obtain ⟨b,hb,hvalue⟩ := costaArticleBoundary_radialRoot_value_upper_uniform
  let C : ℝ := Real.pi*A
  let e : ℝ := min δ (min a (min b (δ/4)))
  have hC : 0 < C := by dsimp [C]; positivity
  have he : 0 < e := by dsimp [e]; positivity
  refine ⟨P,hP,C,hC,e,he,?_⟩
  intro ε hε hεsmall hr hn
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro hat y hy radius hspec γ hγ t₀ c ρ hρ hρle f q G₁ G₂
  have hs : ε < δ ∧ ε < a ∧ ε < b ∧ ε < δ/4 := by simpa [e,lt_min_iff] using hεsmall
  obtain ⟨d₁,d₂,hder,hholder⟩ := hshear ε hε hs.2.1 y hy radius hspec hγ t₀ c ρ hρ hρle
  let D₁ : ℝ → ℝ := fun x => (ε^2*Real.pi)*d₁ x
  let D₂ : ℝ → ℝ := fun x => (ε^2*Real.pi)*d₂ x
  have hscale : 0 ≤ ε^2*Real.pi := by positivity
  refine ⟨D₁,D₂,?_,?_,?_⟩
  · intro x hx
    obtain ⟨hd1,hd2,hb1,hb2⟩ := hder x hx
    have hG₁ : HasDerivAt G₁ (D₁ x) x := by
      change HasDerivAt (fun t => (ε^2*Real.pi)*(q t).1) ((ε^2*Real.pi)*d₁ x) x
      exact hd1.const_mul (ε^2*Real.pi)
    have hG₂ : HasDerivAt G₂ (D₂ x) x := by
      change HasDerivAt (fun t => (ε^2*Real.pi)*((q t).2-deriv c.graphFunction (ρ*t)*(q t).1)) ((ε^2*Real.pi)*d₂ x) x
      exact hd2.const_mul (ε^2*Real.pi)
    refine ⟨hG₁,hG₂,?_,?_⟩
    · change |(ε^2*Real.pi)*d₁ x| ≤ _
      rw [abs_mul,abs_of_nonneg hscale]
      have hh := mul_le_mul_of_nonneg_left hb1 hscale
      dsimp [C]
      nlinarith
    · change |(ε^2*Real.pi)*d₂ x| ≤ _
      rw [abs_mul,abs_of_nonneg hscale]
      have hh := mul_le_mul_of_nonneg_left hb2 hscale
      dsimp [C]
      nlinarith
  · intro x hx w hw
    obtain ⟨hh1,hh2⟩ := hholder x hx w hw
    constructor
    · change |(ε^2*Real.pi)*d₁ x-(ε^2*Real.pi)*d₁ w| ≤ _
      rw [← mul_sub,abs_mul,abs_of_nonneg hscale]
      have hh := mul_le_mul_of_nonneg_left hh1 hscale
      dsimp [C]
      nlinarith
    · change |(ε^2*Real.pi)*d₂ x-(ε^2*Real.pi)*d₂ w| ≤ _
      rw [← mul_sub,abs_mul,abs_of_nonneg hscale]
      have hh := mul_le_mul_of_nonneg_left hh2 hscale
      dsimp [C]
      nlinarith
  · intro x hx hspeed hsecond p hfront hpoint v hv E V
    let z : ℂ := Real.pi⁻¹ • γ (c.parameterChart.symm (ρ*x))
    have hpi : 0 ≤ Real.pi⁻¹ ∧ Real.pi⁻¹ ≤ 1 := by
      constructor
      · positivity
      · have hh := Real.pi_gt_three
        exact (inv_le_one₀ (by linarith : 0 < Real.pi)).2 (by linarith)
    have hz : ‖z‖ ≤ 2 := by
      have hh := hvalue ε hε hs.2.2.1 y hy radius hspec (c.parameterChart.symm (ρ*x))
      change ‖(Real.pi⁻¹:ℝ) • γ (c.parameterChart.symm (ρ*x))‖ ≤ 2
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hpi.1]
      nlinarith [mul_nonneg (sub_nonneg.mpr hpi.2) (norm_nonneg (γ (c.parameterChart.symm (ρ*x))))]
    have hsmall : ‖ε • z‖ < δ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hε]
      nlinarith
    have hmap := costaGTPhysicalArticleMap_boundary_graph_point γ t₀ c (by linarith : 0 < ‖deriv γ t₀‖) ε ρ hρ hρle x hx
    have hpz : p.val = costaTorusProjection (omega+ε • z) := by
      have hh := hpoint.trans (congrArg costaTorusProjection hmap)
      simpa [z,div_eq_mul_inv,smul_smul,mul_assoc] using hh
    have hh := hidentity ε hε hs.1 hr hn p hfront z hsmall hpz v hv ρ hρ hρle γ hγ t₀ c hspeed hsecond (x,0) ⟨hx,by norm_num⟩ hpoint
    change ρ • E.symm (V + ε • (show ℂ from costaBoundaryMUnitConormal H ε hat ⟨p.val,hfront⟩)) = _ at hh
    rw [hh]
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    rfl

end SteklovLean.Costa
