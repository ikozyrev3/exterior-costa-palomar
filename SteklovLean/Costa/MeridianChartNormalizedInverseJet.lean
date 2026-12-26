module

public import SteklovLean.Costa.ActualGTUniformProblemFamily
public import SteklovLean.Costa.FlowHeightFlatHolder
public import SteklovLean.Costa.MeridianChartInverseCoordinates

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric
open scoped NNReal ContDiff Topology RealInnerProductSpace
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxSynthPendingDepth 8

/-- The actual normalized inverse chart differential has a smooth ambient
representative near the full closed GT square, with a Hölder first jet. -/
theorem costaActualGTChart_normalizedInverse_oneSidedHolderJet
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : α ≤ 1)
    (K : CostaGTFlatObliqueControls) (s : ℝ) (hs : 0 < s)
    (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K) :
    ∃ A B : ℝ≥0, ∃ R : CostaGTPlane → ℂ →L[ℝ] CostaGTPlane,
    ∃ DR : CostaGTPlane → CostaGTPlane →L[ℝ] (ℂ →L[ℝ] CostaGTPlane),
      (∀ z (hz : z ∈ costaGTOuterHalfSquare),
        R z = (s*W.rho) • (costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
          W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz).symm.toContinuousLinearMap) ∧
      HolderOnWith A α R costaGTOuterHalfSquare ∧
      HolderOnWith B α DR costaGTOuterHalfSquare ∧
      ∀ z ∈ costaGTOuterHalfSquare, HasFDerivAt R (DR z) z := by
  let v : ℝ := ‖deriv W.gamma t₀‖
  let t : ℂ := v⁻¹ • deriv W.gamma t₀
  let a : ℂ →L[ℝ] ℝ := v⁻¹ • innerSL ℝ t
  let b : ℂ →L[ℝ] ℝ := v⁻¹ • innerSL ℝ (Complex.I*t)
  let R0 : ℂ →L[ℝ] CostaGTPlane := Real.pi • (a.prod b)
  let R1 : ℂ →L[ℝ] CostaGTPlane := Real.pi • ((0 : ℂ →L[ℝ] ℝ).prod a)
  let slope : CostaGTPlane → ℝ := fun z => deriv W.chart.graphFunction (W.rho*z.1)
  let R : CostaGTPlane → ℂ →L[ℝ] CostaGTPlane := fun z => R0 - slope z • R1
  have hslope (z : CostaGTPlane) (hz : z ∈ costaGTOuterHalfSquare) : ContDiffAt ℝ ∞ slope z := by
    have htarget : W.rho*z.1 ∈ W.chart.parameterChart.target := by
      apply W.chart.target_uniform_radius
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_mul,abs_of_pos W.rho_pos]
      have hx : |z.1| ≤ 1/32 := abs_le.mpr hz.1
      have hr : W.rho ≤ 1 := W.rho_le.trans (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_right hr (abs_nonneg z.1)]
    have hgraph : ContDiffAt ℝ ∞ W.chart.graphFunction (W.rho*z.1) :=
      (W.chart.graph_smooth _ htarget).contDiffAt (W.chart.parameterChart.open_target.mem_nhds htarget)
    have hgraph' : ContDiffAt ℝ ∞ (deriv W.chart.graphFunction) (W.rho*z.1) := by
      have hh := hgraph.fderiv_right (m := ∞) (by simp)
      simpa only [fderiv_apply_one_eq_deriv] using hh.clm_apply (contDiffAt_const (c := (1:ℝ)))
    exact hgraph'.comp z (contDiffAt_const.mul contDiffAt_fst)
  have hR (z : CostaGTPlane) (hz : z ∈ costaGTOuterHalfSquare) : ContDiffAt ℝ ∞ R z :=
    contDiffAt_const.sub ((hslope z hz).smul contDiffAt_const)
  have hcR : ContDiffOn ℝ 1 R costaGTOuterHalfSquare := fun z hz =>
    ((hR z hz).of_le (by simp)).contDiffWithinAt
  have hcDR : ContDiffOn ℝ 1 (fderiv ℝ R) costaGTOuterHalfSquare := by
    intro z hz
    exact (((hR z hz).fderiv_right (m := 1) (by simp)).contDiffWithinAt)
  have hcompact : IsCompact costaGTOuterHalfSquare := isCompact_Icc.prod isCompact_Icc
  obtain ⟨A,hA⟩ := hcR.exists_lipschitzOnWith one_ne_zero costaGTOuterHalfSquare_convex hcompact
  obtain ⟨B,hB⟩ := hcDR.exists_lipschitzOnWith one_ne_zero costaGTOuterHalfSquare_convex hcompact
  have hdiam : ∀ x ∈ costaGTOuterHalfSquare, ∀ y ∈ costaGTOuterHalfSquare, edist x y ≤ 1 := by
    intro x hx y hy
    rw [edist_dist,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (costaGTOuterHalfSquare_diameter x hx y hy)
  refine ⟨A,B,R,fderiv ℝ R,?_,by simpa using hA.holderOnWith.of_le hdiam hα,
    by simpa using hB.holderOnWith.of_le hdiam hα,?_⟩
  · intro z hz
    apply ContinuousLinearMap.ext
    intro x
    have hformula := costaGTPhysicalArticleMap_normalizedInverse_formula s W.rho hs W.rho_pos W.rho_le
      W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz x
    change R z x = (s*W.rho) • (costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
      W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz).symm x
    rw [hformula]
    simp [R,R0,R1,a,b,t,v,slope,costaBoundaryProjectionVectorCoordinates,smul_eq_mul] <;> ring
  · intro z hz
    exact ((hR z hz).differentiableAt (by simp)).hasFDerivAt


end SteklovLean.Costa
