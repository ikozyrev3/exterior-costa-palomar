module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import SteklovLean.Costa.ActualGTRobinPhysicalCurve
public import SteklovLean.Costa.ActualGTScaledRobinData

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- The explicit components used for the actual normalized physical conormal
are smooth on the entire closed flattened boundary interval. -/
theorem costaArticleBoundary_graphConormal_components_smooth
    (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hn : ε < costaBoundaryNormalRadius H) (γ : ℝ → ℂ)
    (hγ : ContDiff ℝ ∞ γ) (hspeed : ∀ t, (1/2:ℝ) ≤ ‖deriv γ t‖)
    (t₀ : ℝ) (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1/8)
    (hfront : ∀ t, costaTorusProjection (omega + ((ε / Real.pi : ℝ) : ℂ) * γ t) ∈
      frontier (costaPhysicalHoleDomain ε)) :
    let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
    letI := costaPhysicalBoundaryChartedSpace H ε hε hat
    letI := costaPhysicalBoundary_isManifold H ε hε hat
    let z : ℝ → ℂ := fun t => omega + ((ε / Real.pi : ℝ) : ℂ) * γ t
    let q := costaPhysicalHoleFrontierCurve ε z hfront
    let b : ℝ → ℝ := fun t => costaBoundaryConormalScale H ε hat (q t) - 1/Real.pi
    let f := costaGTScaledRobinBoundaryData ρ (fun x => b (c.parameterChart.symm x))
    let k : ℝ → ℝ := fun x => ‖deriv γ (c.parameterChart.symm (ρ*x))‖⁻¹ *
      deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm (ρ*x))
    let F : ℝ → ℝ := fun x => Real.pi * ((f x+1/Real.pi)*k x)
    let p : ℝ → ℝ := fun x => deriv c.graphFunction (ρ*x)
    ∀ x ∈ costaGTBoundaryInterval,
      ContDiffAt ℝ ∞ (fun x => -(F x*p x)) x ∧
      ContDiffAt ℝ ∞ (fun x => F x*(1+(p x)^2)) x := by
  dsimp only
  let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
  letI := costaPhysicalBoundaryChartedSpace H ε hε hat
  letI := costaPhysicalBoundary_isManifold H ε hε hat
  let z : ℝ → ℂ := fun t => omega + ((ε / Real.pi : ℝ) : ℂ) * γ t
  let q := costaPhysicalHoleFrontierCurve ε z hfront
  let b : ℝ → ℝ := fun t => costaBoundaryConormalScale H ε hat (q t) - 1/Real.pi
  let f := costaGTScaledRobinBoundaryData ρ (fun x => b (c.parameterChart.symm x))
  let k : ℝ → ℝ := fun x => ‖deriv γ (c.parameterChart.symm (ρ*x))‖⁻¹ *
    deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm (ρ*x))
  let F : ℝ → ℝ := fun x => Real.pi * ((f x+1/Real.pi)*k x)
  let p : ℝ → ℝ := fun x => deriv c.graphFunction (ρ*x)
  have hz : ContDiff ℝ ∞ z := by dsimp [z]; fun_prop
  have hq : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ q := by
    intro t
    exact contMDiffAt_costaPhysicalHoleFrontierCurve H ε hε hat z hz hfront t
  have hb : ContDiff ℝ ∞ b := by
    apply ContDiff.sub _ contDiff_const
    apply contMDiff_iff_contDiff.mp
    change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ ((costaBoundaryConormalScale H ε hat) ∘ q)
    exact (contMDiff_costaBoundaryConormalScale H ε hε hat).comp hq
  intro x hx
  have ht : ρ*x ∈ c.parameterChart.target := by
    apply c.target_uniform_radius
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_mul,abs_of_pos hρ]
    change -(1/32:ℝ) ≤ x ∧ x ≤ 1/32 at hx
    have hxa : |x| ≤ 1/32 := abs_le.mpr hx
    have hr : ρ ≤ 1 := hρle.trans (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right hr (abs_nonneg x)]
  have hsource : c.parameterChart.symm (ρ*x) ∈ c.parameterChart.source := c.parameterChart.map_target ht
  have hinv : ContDiffAt ℝ ∞ c.parameterChart.symm (ρ*x) :=
    (c.parameter_inverse_smooth _ ht).contDiffAt (c.parameterChart.open_target.mem_nhds ht)
  have hs : ContDiffAt ℝ ∞ (fun x : ℝ => c.parameterChart.symm (ρ*x)) x :=
    hinv.comp x (contDiffAt_const.mul contDiffAt_id)
  have hp0 : ContDiffAt ℝ ∞ c.graphFunction (ρ*x) :=
    (c.graph_smooth _ ht).contDiffAt (c.parameterChart.open_target.mem_nhds ht)
  have hp1 : ContDiffAt ℝ ∞ (deriv c.graphFunction) (ρ*x) := by
    have hh := hp0.fderiv_right (m := ∞) (by simp)
    simpa only [fderiv_apply_one_eq_deriv] using hh.clm_apply (contDiffAt_const (c := (1:ℝ)))
  have hp : ContDiffAt ℝ ∞ p x := hp1.comp x (contDiffAt_const.mul contDiffAt_id)
  have hγd : ContDiff ℝ ∞ (deriv γ) := by
    have hh := hγ.fderiv_right (m := ∞) (by simp)
    convert hh.clm_apply (contDiff_const (c := (1:ℝ))) using 1
    funext t
    exact (fderiv_apply_one_eq_deriv (f := γ) (x := t)).symm
  have hγds := hγd.contDiffAt.comp x hs
  have hne : deriv γ (c.parameterChart.symm (ρ*x)) ≠ 0 := by
    have hh := hspeed (c.parameterChart.symm (ρ*x))
    intro hzero
    simp [hzero] at hh
    norm_num at hh
  have hnorm : ContDiffAt ℝ ∞ (fun x : ℝ => ‖deriv γ (c.parameterChart.symm (ρ*x))‖) x :=
    hγds.norm ℝ hne
  have hchart0 : ContDiffAt ℝ ∞ (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm (ρ*x)) :=
    (c.parameter_smooth _ hsource).contDiffAt (c.parameterChart.open_source.mem_nhds hsource)
  have hchart1 : ContDiffAt ℝ ∞ (deriv (c.parameterChart : ℝ → ℝ)) (c.parameterChart.symm (ρ*x)) := by
    have hh := hchart0.fderiv_right (m := ∞) (by simp)
    simpa only [fderiv_apply_one_eq_deriv] using hh.clm_apply (contDiffAt_const (c := (1:ℝ)))
  have hk : ContDiffAt ℝ ∞ k x := by
    have hh := (hnorm.inv (norm_ne_zero_iff.mpr hne)).mul (hchart1.comp x hs)
    simpa only [k,Function.comp_def,Pi.inv_apply] using hh
  have hf : ContDiffAt ℝ ∞ f x := by
    change ContDiffAt ℝ ∞ (fun x : ℝ => b (c.parameterChart.symm (ρ*x))) x
    exact hb.contDiffAt.comp x hs
  have hF : ContDiffAt ℝ ∞ F x := contDiffAt_const.mul ((hf.add contDiffAt_const).mul hk)
  exact ⟨(hF.mul hp).neg,hF.mul (contDiffAt_const.add (hp.pow 2))⟩

/-- The smooth meridian correction remains smooth in the same flattened chart. -/
theorem costaArticleBoundary_chartCorrection_smooth
    (P : ℝ × ℂ → ℂ) (hP : ContDiff ℝ ∞ P) (ε : ℝ)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1/8)
    (x : ℝ) (hx : x ∈ costaGTBoundaryInterval) :
    let ff : ℝ → ℂ := fun x => P (ε,Real.pi⁻¹ • γ (c.parameterChart.symm (ρ*x)))
    let qq : ℝ → ℝ × ℝ := fun x => costaBoundaryProjectionVectorCoordinates γ t₀ (ff x)
    ContDiffAt ℝ ∞ (fun x => (ε^2*Real.pi)*(qq x).1) x ∧
    ContDiffAt ℝ ∞ (fun x => (ε^2*Real.pi)*((qq x).2-deriv c.graphFunction (ρ*x)*(qq x).1)) x := by
  dsimp only
  have ht : ρ*x ∈ c.parameterChart.target := by
    apply c.target_uniform_radius
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_mul,abs_of_pos hρ]
    change -(1/32:ℝ) ≤ x ∧ x ≤ 1/32 at hx
    have hxa : |x| ≤ 1/32 := abs_le.mpr hx
    have hr : ρ ≤ 1 := hρle.trans (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right hr (abs_nonneg x)]
  have hi : ContDiffAt ℝ ∞ c.parameterChart.symm (ρ*x) :=
    (c.parameter_inverse_smooth _ ht).contDiffAt (c.parameterChart.open_target.mem_nhds ht)
  have hz : ContDiffAt ℝ ∞ (fun x : ℝ => Real.pi⁻¹ • γ (c.parameterChart.symm (ρ*x))) x :=
    (contDiffAt_const (c := (Real.pi⁻¹ : ℝ))).smul
      (hγ.contDiffAt.comp x (hi.comp x (contDiffAt_const.mul contDiffAt_id)))
  have hff : ContDiffAt ℝ ∞ (fun x : ℝ => P (ε,Real.pi⁻¹ • γ (c.parameterChart.symm (ρ*x)))) x :=
    hP.contDiffAt.comp x (contDiffAt_const.prodMk hz)
  have hq : ContDiffAt ℝ ∞ (fun x : ℝ => costaBoundaryProjectionVectorCoordinates γ t₀
      (P (ε,Real.pi⁻¹ • γ (c.parameterChart.symm (ρ*x))))) x := by
    unfold costaBoundaryProjectionVectorCoordinates
    exact (contDiffAt_const.mul (contDiffAt_const.inner ℝ hff)).prodMk
      (contDiffAt_const.mul (contDiffAt_const.inner ℝ hff))
  have hp0 : ContDiffAt ℝ ∞ c.graphFunction (ρ*x) :=
    (c.graph_smooth _ ht).contDiffAt (c.parameterChart.open_target.mem_nhds ht)
  have hp1 : ContDiffAt ℝ ∞ (deriv c.graphFunction) (ρ*x) := by
    have hh := hp0.fderiv_right (m := ∞) (by simp)
    simpa only [fderiv_apply_one_eq_deriv] using hh.clm_apply (contDiffAt_const (c := (1:ℝ)))
  have hp := hp1.comp x (contDiffAt_const.mul contDiffAt_id)
  exact ⟨contDiffAt_const.mul hq.fst,contDiffAt_const.mul (hq.snd.sub (hp.mul hq.fst))⟩

end SteklovLean.Costa
