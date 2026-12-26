module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import SteklovLean.Costa.ActualGTUniformProblemFamily
public import SteklovLean.Costa.MeridianChartInverseCoordinates

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 20000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false

/-- The normalized inverse differential has a genuinely smooth ambient
representative on the full closed physical chart. -/
theorem costaActualGTChart_normalizedInverse_smoothRepresentative
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (K : CostaGTFlatObliqueControls)
    (s : ℝ) (hs : 0 < s) (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K) :
    ∃ R : CostaGTPlane → ℂ →L[ℝ] CostaGTPlane,
      (∀ z (hz : z ∈ costaGTOuterHalfSquare),
        R z = (s*W.rho) • (costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
          W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz).symm.toContinuousLinearMap) ∧
      ∀ z ∈ costaGTOuterHalfSquare, ContDiffAt ℝ ∞ R z := by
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
  refine ⟨R,?_,hR⟩
  intro z hz
  apply ContinuousLinearMap.ext
  intro x
  have hformula := costaGTPhysicalArticleMap_normalizedInverse_formula s W.rho hs W.rho_pos W.rho_le
    W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz x
  change R z x = (s*W.rho) • (costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
    W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz).symm x
  rw [hformula]
  simp [R,R0,R1,a,b,t,v,slope,costaBoundaryProjectionVectorCoordinates,smul_eq_mul] <;> ring

end SteklovLean.Costa
