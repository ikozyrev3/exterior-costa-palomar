module

public import SteklovLean.Costa.ExternalObliqueSchauder
public import SteklovLean.Costa.GraphNormalScaleFirstOrder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric
open scoped NNReal ContDiff
set_option maxHeartbeats 6000000

/-- After the final GT dilation, the exact unit-normal projection scale has
first-derivative bounds with the factors ρ and ρ^(1+α). -/
theorem CostaBoundaryProjectionFlatteningChart.normal_scale_scaled_first_order
    (M : ℝ≥0) (α : ℝ≥0) (hα : α ≤ 1) :
    ∃ C > 0, ∀ (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (hsecond : ∀ t, ‖deriv (deriv γ) t‖ ≤ 2)
    (hspeed : ∀ t, (1/2:ℝ) ≤ ‖deriv γ t‖)
    (hthird : ∀ t, ‖iteratedDeriv 3 γ t‖ ≤ (M:ℝ))
    (t₀ : ℝ) (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1/8),
      let k : ℝ → ℝ := fun x => ‖deriv γ (c.parameterChart.symm (ρ*x))‖⁻¹ *
        deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm (ρ*x))
      let d : ℝ → ℝ := fun x => ρ * (‖deriv γ t₀‖⁻¹ *
        (deriv costaGraphNormalLengthInverse (deriv c.graphFunction (ρ*x)) *
          iteratedDeriv 2 c.graphFunction (ρ*x)))
      (∀ x ∈ costaGTBoundaryInterval, HasDerivAt k (d x) x ∧ |d x| ≤ ρ*C) ∧
      ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
        |d x-d y| ≤ (ρ*C*ρ^(α:ℝ))*|x-y|^(α:ℝ) := by
  obtain ⟨C,hC,hcharts⟩ := CostaBoundaryProjectionFlatteningChart.normal_scale_first_order M α hα
  refine ⟨C,hC,?_⟩
  intro γ hγ hsecond hspeed hthird t₀ c ρ hρ hρle k d
  obtain ⟨hderiv,hholder⟩ := hcharts γ hγ hsecond hspeed hthird t₀ c
  have hmap (x : ℝ) (hx : x ∈ costaGTBoundaryInterval) :
      ρ*x ∈ closedBall (0:ℝ) (1/64) := by
    have hxabs : |x| ≤ 1/32 := abs_le.mpr hx
    have hh : |ρ*x| ≤ 1/64 := by
      rw [abs_mul,abs_of_pos hρ]
      calc
        ρ*|x| ≤ (1/8)*(1/32) := mul_le_mul hρle hxabs (by norm_num) (by norm_num)
        _ ≤ 1/64 := by norm_num
    simpa [Metric.mem_closedBall,Real.dist_eq] using hh
  constructor
  · intro x hx
    have hh := hderiv (ρ*x) (hmap x hx)
    constructor
    · have hchain := hh.1.comp x ((hasDerivAt_id x).const_mul ρ)
      change HasDerivAt _ _ x at hchain
      convert hchain using 1 <;> simp only [Function.comp_def,id_eq,mul_one] <;> ring
    · change |ρ * _| ≤ ρ*C
      rw [abs_mul,abs_of_pos hρ]
      exact mul_le_mul_of_nonneg_left hh.2 hρ.le
  · intro x hx y hy
    have hh := hholder (ρ*x) (hmap x hx) (ρ*y) (hmap y hy)
    have hdist : |ρ*x-ρ*y| = ρ*|x-y| := by
      rw [← mul_sub,abs_mul,abs_of_pos hρ]
    rw [hdist,Real.mul_rpow hρ.le (abs_nonneg _)] at hh
    change |ρ * _ - ρ * _| ≤ _
    rw [← mul_sub,abs_mul,abs_of_pos hρ]
    calc
      _ ≤ ρ*(C*(ρ^(α:ℝ)*|x-y|^(α:ℝ))) := mul_le_mul_of_nonneg_left hh hρ.le
      _ = _ := by ring

end SteklovLean.Costa
