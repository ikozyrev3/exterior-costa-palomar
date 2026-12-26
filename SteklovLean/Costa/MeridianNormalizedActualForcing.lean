module

public import SteklovLean.Costa.MeridianNormalizedProfileForcing
public import SteklovLean.Costa.MeridianRobinNormalizationPositive
public import SteklovLean.Costa.MeridianRobinNormalizationProfile
public import SteklovLean.Costa.MeridianSmoothProfileForcing

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- The genuine unit-Robin forcing has a uniformly controlled C¹,α boundary
trace and agrees pointwise with the normalized physical meridian equation. -/
theorem costaMeridian_assembledChart_normalized_actual_forcing
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1)
    (K : CostaGTFlatObliqueControls) :
    ∃ C > 0, ∃ δ > 0, ∀ ε (hε : 0 < ε), ε < δ → ∀ hr : ε < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H ε hε hr
      letI := costaExteriorChartedSpace_isManifold H ε hε hr
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε α) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H ε hε α u t₀ K),
      ∃ F dF : ℝ → ℝ,
        ContDiffOn ℝ 1 F costaGTBoundaryIntervalInterior ∧
        ContinuousOn F costaGTBoundaryInterval ∧ ContinuousOn dF costaGTBoundaryInterval ∧
        (∀ x ∈ costaGTBoundaryInterval, HasDerivAt F (dF x) x ∧
          |F x| ≤ ε*C ∧ |dF x| ≤ ε*W.rho*C) ∧
        HolderOnWith (Real.toNNReal (ε*C)) α dF costaGTBoundaryInterval ∧
        (∀ x ∈ costaGTBoundaryIntervalInterior, dF x = deriv F x) ∧
        (∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ dF x) ∧
        ∀ (x : ℝ) (hx : x ∈ costaGTBoundaryInterval)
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
          let κ := W.rho - fderiv ℝ Θ (x,0) β / D.theta p.val
          F x = -(W.rho * inner ℝ (D.normal p.val) (D.position p.val))/(ε*κ) := by
  obtain ⟨_,_,_,P,_,_,_,hP,a,ha',hsupport⟩ := costa_saddle_support_profiles D ha
  obtain ⟨Q,hQ,b,hb,hnorm⟩ := costaMeridian_assembledChart_robin_normalization_profile H D ha α K
  obtain ⟨C,hC,c,hc,hforcing⟩ := costaMeridian_assembledChart_normalizedProfileForcing P Q hP hQ H α hα hα1 K
  obtain ⟨_,_,f,hf,hfactor⟩ := costaMeridian_assembledChart_quadraticFactor_first_order Q hQ H α hα1 K
  obtain ⟨d,hd,hvalue⟩ := costaArticleBoundary_radialRoot_value_upper_uniform
  obtain ⟨e,he,hpositive⟩ := costaMeridian_assembledChart_robin_normalization_positive H D ha α K
  let δ := min b (min c (min d (min e (min f (a/4)))))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨C,hC,δ,hδ,?_⟩
  intro ε hε hεsmall hr
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u t₀ W
  have hs : ε < b ∧ ε < c ∧ ε < d ∧ ε < e ∧ ε < f ∧ ε < a/4 := by simpa [δ,lt_min_iff] using hεsmall
  let z : ℝ → ℂ := fun x => Real.pi⁻¹ • W.gamma (W.chart.parameterChart.symm (W.rho*x))
  let F : ℝ → ℝ := fun x => -ε*(P (ε,z x)*(1+ε^2*Q (ε,z x))⁻¹)
  obtain ⟨dF,hreg,hcont,hdcont,hbound,hholder,hderiv⟩ := hforcing ε hε hs.2.1 u t₀ W
  obtain ⟨_,hfactor',_⟩ := hfactor ε hε hs.2.2.2.2.1 u t₀ W
  have hsmooth : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ F x := by
    intro x hx
    apply costaMeridian_assembledChart_normalizedProfile_smooth P Q hP hQ H α K ε hε u t₀ W x hx
    have hh := (hfactor' x hx).1
    linarith
  have heq : Set.EqOn dF (deriv F) costaGTBoundaryInterval := by
    intro x hx
    exact ((hbound x hx).1.deriv).symm
  have hdercont : ContinuousOn (deriv F) costaGTBoundaryInterval :=
    hdcont.congr heq.symm
  have hderholder : HolderOnWith (Real.toNNReal (ε*C)) α (deriv F) costaGTBoundaryInterval := by
    intro x hx y hy
    simpa only [← heq hx, ← heq hy] using hholder x hx y hy
  have hnewbound : ∀ x ∈ costaGTBoundaryInterval, HasDerivAt F (deriv F x) x ∧
      |F x| ≤ ε*C ∧ |deriv F x| ≤ ε*W.rho*C := by
    intro x hx
    simpa only [← heq hx] using hbound x hx
  have hdsmooth : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ (deriv F) x := by
    intro x hx
    have h := (hsmooth x hx).fderiv_right (m := ∞) (by simp)
    simpa only [fderiv_apply_one_eq_deriv] using h.clm_apply (contDiffAt_const (c := (1:ℝ)))
  refine ⟨F,deriv F,hreg,hcont,hdercont,hnewbound,hderholder,by simp,hdsmooth,?_⟩
  intro x hx p hp hpoint v hv E V Θ β κ
  have hpi : 0 ≤ Real.pi⁻¹ ∧ Real.pi⁻¹ ≤ 1 := by
    constructor
    · positivity
    · have hh := Real.pi_gt_three
      exact (inv_le_one₀ (by linarith : 0 < Real.pi)).2 (by linarith)
  have hz : ‖z x‖ ≤ 2 := by
    have hh := hvalue ε hε hs.2.2.1 W.direction W.direction_norm W.boundaryRadius W.boundaryRadius_spec
      (W.chart.parameterChart.symm (W.rho*x))
    rw [← W.gamma_eq] at hh
    change ‖(Real.pi⁻¹:ℝ) • W.gamma (W.chart.parameterChart.symm (W.rho*x))‖ ≤ 2
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hpi.1]
    nlinarith [mul_nonneg (sub_nonneg.mpr hpi.2) (norm_nonneg (W.gamma (W.chart.parameterChart.symm (W.rho*x))))]
  have hsmall : ‖ε • z x‖ < a := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hε]
    nlinarith
  have hmap := costaGTPhysicalArticleMap_boundary_graph_point W.gamma t₀ W.chart
    (by linarith [W.speed_lower] : 0 < ‖deriv W.gamma t₀‖) ε W.rho W.rho_pos W.rho_le x hx
  have hpz : p.val = costaTorusProjection (omega+ε • z x) := by
    have hh := hpoint.trans (congrArg costaTorusProjection hmap)
    simpa [z,div_eq_mul_inv,smul_smul,mul_assoc] using hh
  have hbval : inner ℝ (D.normal p.val) (D.position p.val) = ε^2*P (ε,z x) := by
    rw [hpz]
    exact (hsupport ε (z x) hsmall).2.2.2
  have hκ := hnorm ε hε hs.1 hr u t₀ W x hx p hp hpoint v hv
  change κ = W.rho*(1+ε^2*Q (ε,z x)) at hκ
  have hκpos := (hpositive ε hε hs.2.2.2.1 hr u t₀ W x hx p hp hpoint v hv).1
  change W.rho/2 ≤ κ at hκpos
  have hκne : κ ≠ 0 := ne_of_gt (lt_of_lt_of_le (by have := W.rho_pos; positivity : 0 < W.rho/2) hκpos)
  have hfne : 1+ε^2*Q (ε,z x) ≠ 0 := by
    intro hzero
    apply hκne
    rw [hκ,hzero,mul_zero]
  change -ε*(P (ε,z x)*(1+ε^2*Q (ε,z x))⁻¹) =
    -(W.rho * inner ℝ (D.normal p.val) (D.position p.val))/(ε*κ)
  rw [hbval,hκ]
  field_simp [hε.ne',W.rho_pos.ne',hfne]

end SteklovLean.Costa
