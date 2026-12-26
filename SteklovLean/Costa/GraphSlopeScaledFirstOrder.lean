module

public import SteklovLean.Costa.ExternalObliqueSchauder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric
open scoped NNReal ContDiff
set_option maxHeartbeats 5000000

/-- The actual tangent-chart graph slope and its derivative after GT
dilation, with the exact ρ and ρ^(1+α) factors. -/
theorem CostaBoundaryProjectionFlatteningChart.scaled_graph_slope_first_order
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (hsecond : ∀ t, ‖deriv (deriv γ) t‖ ≤ 2)
    (M : ℝ≥0) (hthird : ∀ t, ‖iteratedDeriv 3 γ t‖ ≤ (M:ℝ))
    (t₀ : ℝ) (hspeed : (1/2:ℝ) ≤ ‖deriv γ t₀‖)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (α : ℝ≥0) (hα : α ≤ 1) (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1/8) :
    let p : ℝ → ℝ := fun x => deriv c.graphFunction (ρ*x)
    let dp : ℝ → ℝ := fun x => ρ * iteratedDeriv 2 c.graphFunction (ρ*x)
    (∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt p (dp x) x ∧ |p x| ≤ 1 ∧ |dp x| ≤ ρ*32) ∧
    ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |dp x-dp y| ≤ (ρ*(32*(M:ℝ)+4608)*ρ^(α:ℝ))*|x-y|^(α:ℝ) := by
  intro p dp
  have hbound := c.graph_iteratedDeriv_two_norm_le_32 γ hγ hsecond t₀ hspeed
  have hslope := c.graph_deriv_norm_le_one γ hγ hsecond t₀ hspeed
  have hholder := c.graph_second_deriv_holderOn γ hγ hsecond M hthird t₀ hspeed α hα
  have hsmooth : ContDiffOn ℝ 1 (deriv c.graphFunction) c.parameterChart.target :=
    c.graph_smooth.deriv_of_isOpen c.parameterChart.open_target (by norm_num)
  have hmap (x : ℝ) (hx : x ∈ costaGTBoundaryInterval) :
      ρ*x ∈ closedBall (0:ℝ) (1/32) := by
    have hxabs : |x| ≤ 1/32 := abs_le.mpr hx
    have hh : |ρ*x| ≤ 1/32 := by
      rw [abs_mul,abs_of_pos hρ]
      calc
        ρ*|x| ≤ (1/8)*(1/32) := mul_le_mul hρle hxabs (by norm_num) (by norm_num)
        _ ≤ 1/32 := by norm_num
    simpa [Metric.mem_closedBall,Real.dist_eq] using hh
  have hbaseDeriv (x : ℝ) (hx : x ∈ costaGTBoundaryInterval) :
      HasDerivAt (deriv c.graphFunction) (iteratedDeriv 2 c.graphFunction (ρ*x)) (ρ*x) := by
    have ht := c.target_uniform_radius (hmap x hx)
    have hd := (hsmooth.contDiffAt (c.parameterChart.open_target.mem_nhds ht)).differentiableAt (by norm_num)
    simpa [iteratedDeriv_succ',iteratedDeriv_one] using hd.hasDerivAt
  constructor
  · intro x hx
    have hchain := (hbaseDeriv x hx).comp x ((hasDerivAt_id x).const_mul ρ)
    have hp : HasDerivAt p (dp x) x := by
      change HasDerivAt (fun x => deriv c.graphFunction (ρ*x)) (ρ*iteratedDeriv 2 c.graphFunction (ρ*x)) x
      convert hchain using 1 <;> simp only [Function.comp_def,id_eq,mul_one] <;> ring
    refine ⟨hp,?_,?_⟩
    · simpa [p,Real.norm_eq_abs] using hslope (ρ*x) (hmap x hx)
    · change |ρ * iteratedDeriv 2 c.graphFunction (ρ*x)| ≤ ρ*32
      rw [abs_mul,abs_of_pos hρ]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hbound (ρ*x) (hmap x hx)) hρ.le
  · intro x hx y hy
    have hh := hholder.dist_le (hmap x hx) (hmap y hy)
    have hd : |ρ*x-ρ*y| = ρ*|x-y| := by rw [← mul_sub,abs_mul,abs_of_pos hρ]
    simp only [Real.dist_eq,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat] at hh
    rw [hd,Real.mul_rpow hρ.le (abs_nonneg _)] at hh
    change |ρ * _ - ρ * _| ≤ _
    rw [← mul_sub,abs_mul,abs_of_pos hρ]
    calc
      _ ≤ ρ*((32*(M:ℝ)+4608)*(ρ^(α:ℝ)*|x-y|^(α:ℝ))) :=
        mul_le_mul_of_nonneg_left hh hρ.le
      _ = _ := by ring

end SteklovLean.Costa
