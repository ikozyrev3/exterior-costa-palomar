module

public import SteklovLean.Costa.ActualGTUniformProblemFamily
public import SteklovLean.Costa.MeridianAnyRadialObliqueFirstOrder
public import SteklovLean.Costa.ObliqueFirstOrderControlsAdapter

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- Every assembled article chart has uniformly controlled first-order
coefficients for its actual meridian direction. Any GT problem whose boundary
coefficients agree with these functions gets the corrected Schauder controls. -/
theorem costaMeridian_assembledChart_oblique_first_order
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1)
    (K : CostaGTFlatObliqueControls) :
    ∃ C > 0, ∃ δ > 0, ∀ ε (hε : 0 < ε), ε < δ → ∀ hr : ε < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H ε hε hr
      letI := costaExteriorChartedSpace_isManifold H ε hε hr
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε α) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H ε hε α u t₀ K),
      ∃ hn : ε < costaBoundaryNormalRadius H,
      let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
      letI := costaPhysicalBoundaryChartedSpace H ε hε hat
      letI := costaPhysicalBoundary_isManifold H ε hε hat
      ∃ β₁ β₂ d₁ d₂ : ℝ → ℝ,
        (∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ β₁ x ∧ ContDiffAt ℝ ∞ β₂ x) ∧
        (∀ x ∈ costaGTBoundaryInterval,
          HasDerivAt β₁ (d₁ x) x ∧ HasDerivAt β₂ (d₂ x) x ∧
          |d₁ x| ≤ W.rho*C ∧ |d₂ x| ≤ W.rho*C) ∧
        (∀ x ∈ costaGTBoundaryInterval, ∀ w ∈ costaGTBoundaryInterval,
          |d₁ x-d₁ w| ≤ (C*W.rho*W.rho^(α:ℝ))*|x-w|^(α:ℝ) ∧
          |d₂ x-d₂ w| ≤ (C*W.rho*W.rho^(α:ℝ))*|x-w|^(α:ℝ)) ∧
        (∀ (x : ℝ) (hx : x ∈ costaGTBoundaryInterval)
          (p : costaRegularExteriorSet ε) (hp : p.val ∈ frontier (costaPhysicalHoleDomain ε)),
          p.val = costaTorusProjection (costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart (x,0)) →
          ∀ v : Plane, mvfderiv SurfaceModel (fun p : costaRegularExteriorSet ε => D.position p.val) p v =
            D.position p.val - (inner ℝ (D.normal p.val) (D.position p.val) / D.theta p.val) •
              D.field (D.position p.val) →
          let E := costaGTPhysicalArticleMap_fderivEquiv ε hε W.rho W.rho_pos W.rho_le
            W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound (x,0) ⟨hx,by norm_num⟩
          let V : ℂ := mfderiv SurfaceModel 𝓘(ℝ, ℂ)
            (Subtype.val : costaRegularExteriorSet ε → CostaParameterTorus) p v
          ((- (W.rho • E.symm V)) : CostaGTPlane) = (β₁ x,β₂ x)) ∧
        ∀ Q : CostaGTFlatObliqueProblem K,
          Set.EqOn Q.beta1 β₁ costaGTBoundaryInterval →
          Set.EqOn Q.beta2 β₂ costaGTBoundaryInterval →
          CostaGTBoundaryVectorFirstOrderControls K Q (Real.toNNReal C) (Real.toNNReal C) := by
  obtain ⟨C,hC,δ,hδ,hactual⟩ := costaMeridian_anyRadial_oblique_first_order H D ha α hα hα1
  refine ⟨C,hC,δ,hδ,?_⟩
  intro ε hε he hr
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u t₀ W
  obtain ⟨hn,hcharts⟩ := hactual ε hε he hr W.direction W.direction_norm W.boundaryRadius
    W.boundaryRadius_spec W.gamma W.gamma_eq
  let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
  letI := costaPhysicalBoundaryChartedSpace H ε hε hat
  letI := costaPhysicalBoundary_isManifold H ε hε hat
  obtain ⟨β₁,β₂,d₁,d₂,hsmooth,hder,hholder,hidentity⟩ := hcharts t₀ W.chart W.rho W.rho_pos W.rho_le
  refine ⟨hn,β₁,β₂,d₁,d₂,hsmooth,hder,hholder,?_,?_⟩
  · intro x hx p hp hpoint v hv E V
    exact hidentity W.gamma_smooth W.speed_lower W.acceleration_bound x hx p hp hpoint v hv
  · intro Q heq₁ heq₂
    have hρ1 : W.rho ≤ 1 := W.rho_le.trans (by norm_num)
    have hpow : W.rho^(α:ℝ) ≤ 1 := Real.rpow_le_one W.rho_pos.le hρ1 (NNReal.coe_nonneg α)
    have hscale : W.rho*W.rho^(α:ℝ) ≤ 1 := by
      have hh := mul_le_mul hρ1 hpow (Real.rpow_nonneg W.rho_pos.le _) (by norm_num : (0:ℝ) ≤ 1)
      nlinarith
    have hder' : ∀ x ∈ costaGTBoundaryInterval,
        HasDerivAt β₁ (d₁ x) x ∧ HasDerivAt β₂ (d₂ x) x ∧ |d₁ x| ≤ C ∧ |d₂ x| ≤ C := by
      intro x hx
      obtain ⟨h1,h2,hb1,hb2⟩ := hder x hx
      have hh : W.rho*C ≤ C := by nlinarith
      exact ⟨h1,h2,hb1.trans hh,hb2.trans hh⟩
    have hholder' : ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
        |d₁ x-d₁ y| ≤ C*|x-y|^(K.alpha:ℝ) ∧ |d₂ x-d₂ y| ≤ C*|x-y|^(K.alpha:ℝ) := by
      intro x hx y hy
      have hh := hholder x hx y hy
      have hdist : 0 ≤ |x-y|^(α:ℝ) := by positivity
      have hb : (C*W.rho*W.rho^(α:ℝ))*|x-y|^(α:ℝ) ≤ C*|x-y|^(α:ℝ) := by
        have ht := mul_le_mul_of_nonneg_left hscale hC.le
        nlinarith [mul_le_mul_of_nonneg_right ht hdist]
      rw [W.alpha_eq]
      exact ⟨hh.1.trans hb,hh.2.trans hb⟩
    exact costaGTBoundaryVectorFirstOrderControls_of_components K Q C hC.le β₁ β₂ d₁ d₂ heq₁ heq₂ hder' hholder'

end SteklovLean.Costa
