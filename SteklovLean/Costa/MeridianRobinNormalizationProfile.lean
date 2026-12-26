module

public import SteklovLean.Costa.ArticleBoundaryChartPoint
public import SteklovLean.Costa.ArticleBoundaryRadiusBound
public import SteklovLean.Costa.MeridianActualThetaBoundaryChain
public import SteklovLean.Costa.MeridianRadialFactor

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- The actual Robin normalization has the exact smooth quadratic profile
ρ(1+ε²P) on the physical article boundary. -/
theorem costaMeridian_assembledChart_robin_normalization_profile
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (K : CostaGTFlatObliqueControls) :
    ∃ P : ℝ × ℂ → ℝ, ContDiff ℝ ∞ P ∧ ∃ δ > 0,
    ∀ ε (hε : 0 < ε), ε < δ → ∀ hr : ε < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H ε hε hr
      letI := costaExteriorChartedSpace_isManifold H ε hε hr
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε α) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H ε hε α u t₀ K)
        (x : ℝ) (hx : x ∈ costaGTBoundaryInterval)
        (p : costaRegularExteriorSet ε) (hp : p.val ∈ frontier (costaPhysicalHoleDomain ε)),
        p.val = costaTorusProjection (costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart (x,0)) →
        ∀ v : Plane, mvfderiv SurfaceModel (fun p : costaRegularExteriorSet ε => D.position p.val) p v =
          D.position p.val - (inner ℝ (D.normal p.val) (D.position p.val) / D.theta p.val) •
            D.field (D.position p.val) →
        let E := costaGTPhysicalArticleMap_fderivEquiv ε hε W.rho W.rho_pos W.rho_le
          W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound (x,0) ⟨hx,by norm_num⟩
        let V : ℂ := mfderiv SurfaceModel 𝓘(ℝ, ℂ)
          (Subtype.val : costaRegularExteriorSet ε → CostaParameterTorus) p v
        let Θ := fun a : CostaGTPlane => D.theta (costaTorusProjection (costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart a))
        let β : CostaGTPlane := -(W.rho • E.symm V)
        W.rho - fderiv ℝ Θ (x,0) β / D.theta p.val =
          W.rho*(1+ε^2*P (ε,Real.pi⁻¹ • W.gamma (W.chart.parameterChart.symm (W.rho*x)))) := by
  obtain ⟨P,hP,a,ha',hprofile⟩ := costa_meridian_log_theta_profile H D ha
  obtain ⟨b,hb,hvalue⟩ := costaArticleBoundary_radialRoot_value_upper_uniform
  let δ := min D.radius (min b (min (a/4) (costaPhysicalHoleFrontierRadius H)))
  have hδ : 0 < δ := by dsimp [δ]; have := D.radius_pos; have := costaPhysicalHoleFrontierRadius_pos H; positivity
  refine ⟨P,hP,δ,hδ,?_⟩
  intro ε hε he hr
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u t₀ W x hx p hp hpoint v hv E V Θ β
  have hs : ε < D.radius ∧ ε < b ∧ ε < a/4 ∧ ε < costaPhysicalHoleFrontierRadius H := by
    simpa [δ,lt_min_iff] using he
  let z : ℂ := Real.pi⁻¹ • W.gamma (W.chart.parameterChart.symm (W.rho*x))
  have hpi : 0 ≤ Real.pi⁻¹ ∧ Real.pi⁻¹ ≤ 1 := by
    constructor
    · positivity
    · have hh := Real.pi_gt_three
      exact (inv_le_one₀ (by linarith : 0 < Real.pi)).2 (by linarith)
  have hz : ‖z‖ ≤ 2 := by
    have hh := hvalue ε hε hs.2.1 W.direction W.direction_norm W.boundaryRadius W.boundaryRadius_spec
      (W.chart.parameterChart.symm (W.rho*x))
    rw [← W.gamma_eq] at hh
    change ‖(Real.pi⁻¹:ℝ) • W.gamma (W.chart.parameterChart.symm (W.rho*x))‖ ≤ 2
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hpi.1]
    nlinarith [mul_nonneg (sub_nonneg.mpr hpi.2) (norm_nonneg (W.gamma (W.chart.parameterChart.symm (W.rho*x))))]
  have hsmall : ‖ε • z‖ < a := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hε]
    nlinarith
  have hmap := costaGTPhysicalArticleMap_boundary_graph_point W.gamma t₀ W.chart
    (by linarith [W.speed_lower] : 0 < ‖deriv W.gamma t₀‖) ε W.rho W.rho_pos W.rho_le x hx
  have hpz : p.val = costaTorusProjection (omega+ε • z) := by
    have hh := hpoint.trans (congrArg costaTorusProjection hmap)
    simpa [z,div_eq_mul_inv,smul_smul,mul_assoc] using hh
  have hnorm : ‖D.position p.val‖ = ε := by
    have hh := (Set.ext_iff.mp (costaPhysicalHoleDomain_frontier_eq_sphere H ε hε hs.2.2.2) p.val).mp hp
    rw [ha.1]
    exact hh.2
  let t := mvfderiv SurfaceModel (fun q : costaRegularExteriorSet ε => D.theta q.val) p v
  have ht : t / D.theta p.val = ε^2*P (ε,z) := hprofile ε hε hs.1 hr p z hsmall hpz hnorm v hv
  have hsq : (x,0) ∈ costaGTOuterHalfSquare := ⟨hx,by norm_num⟩
  have hchain := costaActualGTChartAssembly_theta_boundary_chain H D ha ε hε hr α u t₀ K W (x,0) hsq p hpoint v
  change t = fderiv ℝ Θ (x,0) (E.symm V) at hchain
  have hβ : fderiv ℝ Θ (x,0) β = -W.rho*t := by
    change fderiv ℝ Θ (x,0) (-(W.rho • E.symm V)) = _
    rw [map_neg,map_smul,← hchain]
    simp [smul_eq_mul]
  rw [hβ]
  change W.rho - (-W.rho*t)/D.theta p.val = W.rho*(1+ε^2*P (ε,z))
  rw [← ht]
  ring

end SteklovLean.Costa
