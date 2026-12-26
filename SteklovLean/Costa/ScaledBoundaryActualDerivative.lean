module

public import SteklovLean.Costa.ActualGTScaledRobinData

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric
open scoped ContDiff

/-- The scaled boundary reading is differentiable at every point of the
closed GT interval, including its endpoints: the small dilation places the
argument strictly inside the original interval. -/
theorem costaGTScaledRobinBoundaryData_hasDerivAt_closed
    (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1/8) (b : ℝ → ℝ)
    (hb : ContDiffOn ℝ 1 b costaGTBoundaryIntervalInterior) :
    ∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt (costaGTScaledRobinBoundaryData ρ b) (ρ*deriv b (ρ*x)) x := by
  intro x hx
  have hxabs : |x| ≤ 1/32 := abs_le.mpr hx
  have hscaled : |ρ*x| ≤ 1/256 := by
    rw [abs_mul,abs_of_pos hρ]
    calc
      ρ*|x| ≤ (1/8)*(1/32) := mul_le_mul hρle hxabs (by norm_num) (by norm_num)
      _ = 1/256 := by norm_num
  have hxint : ρ*x ∈ costaGTBoundaryIntervalInterior := by
    change ρ*x ∈ interior (Icc (-(1/32:ℝ)) (1/32))
    rw [interior_Icc]
    have hh := abs_le.mp hscaled
    constructor <;> linarith [hh.1,hh.2]
  have hbAt : HasDerivAt b (deriv b (ρ*x)) (ρ*x) := by
    have hd := (hb.contDiffAt (isOpen_interior.mem_nhds hxint)).differentiableAt (by norm_num)
    exact hd.hasDerivAt
  have hchain := hbAt.comp x ((hasDerivAt_id x).const_mul ρ)
  change HasDerivAt (fun x => b (ρ*x)) (ρ*deriv b (ρ*x)) x
  convert hchain using 1 <;> simp only [Function.comp_def,id_eq,mul_one] <;> ring

/-- The same closed-interval derivative statement with its derivative
identified by `deriv`, ready for product rules. -/
theorem costaGTScaledRobinBoundaryData_hasDerivAt_deriv_closed
    (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1/8) (b : ℝ → ℝ)
    (hb : ContDiffOn ℝ 1 b costaGTBoundaryIntervalInterior) :
    ∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt (costaGTScaledRobinBoundaryData ρ b)
        (deriv (costaGTScaledRobinBoundaryData ρ b) x) x := by
  intro x hx
  have hh := costaGTScaledRobinBoundaryData_hasDerivAt_closed ρ hρ hρle b hb x hx
  simpa only [hh.deriv] using hh

/-- The closed-interval derivative statement for a datum read through an
actual tangent chart. -/
theorem costaGTScaledRobinBoundaryData_chart_hasDerivAt_closed
    (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1/8)
    (γ : ℝ → ℂ) (t₀ : ℝ) (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (b : ℝ → ℝ)
    (hb : ContDiffOn ℝ 1 (fun x => b (c.parameterChart.symm x)) c.parameterChart.target) :
    ∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt
        (costaGTScaledRobinBoundaryData ρ (fun x => b (c.parameterChart.symm x)))
        (deriv (costaGTScaledRobinBoundaryData ρ (fun x => b (c.parameterChart.symm x))) x) x := by
  have hsub : costaGTBoundaryIntervalInterior ⊆ c.parameterChart.target := by
    intro x hx
    have hxI : x ∈ costaGTBoundaryInterval := interior_subset hx
    have hxball : x ∈ closedBall 0 (1/32:ℝ) := by
      have hxabs : |x| ≤ 1/32 := abs_le.mpr hxI
      simpa [Metric.mem_closedBall,Real.dist_eq] using hxabs
    exact c.target_uniform_radius hxball
  exact costaGTScaledRobinBoundaryData_hasDerivAt_deriv_closed ρ hρ hρle _ (hb.mono hsub)

end SteklovLean.Costa
