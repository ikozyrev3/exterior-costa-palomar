module

public import SteklovLean.Costa.ArticleBoundaryFullKinematics
public import SteklovLean.Costa.ArticleBoundarySpeedUpper
public import SteklovLean.Costa.GraphChartCurveBounds

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric Complex
open scoped NNReal ContDiff Topology
set_option maxHeartbeats 7000000

/-- The real article radial-root curve has uniform scaled first-order
bounds in every admissible tangent graph chart. -/
theorem costaArticleBoundary_radialRoot_scaledCurve_first_order :
    ∃ e > 0, ∀ ε (hε : 0 < ε), ε < e → ∀ y : ℂ, ‖y‖ = 1 →
      ∀ radius : ℝ → ℝ,
        (∀ t : ℝ, radius t ∈ Ioo (1/2) (3/2) ∧
          ε • (radius t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
          ‖ε • (radius t • saddleUnitCircleDirection y t)‖^2 +
            saddleGraphHeight (ε • (radius t • saddleUnitCircleDirection y t))^2 = ε^2) →
      let γ := saddleRescaledBoundaryArticleCoordinate ε radius y
      ∀ (hγ : ContDiff ℝ ∞ γ) (t₀ : ℝ)
        (c : CostaBoundaryProjectionFlatteningChart γ t₀)
        (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1/8),
      let v := ‖deriv γ t₀‖
      let u : ℂ := v⁻¹ • deriv γ t₀
      let n := Complex.I*u
      let d : ℝ → ℂ := fun x => ρ • (v • u + (v*deriv c.graphFunction (ρ*x)) • n)
      (∀ x ∈ costaGTBoundaryInterval,
        HasDerivAt (fun x => γ (c.parameterChart.symm (ρ*x))) (d x) x ∧ ‖d x‖ ≤ 4*ρ) ∧
      ∀ x ∈ costaGTBoundaryInterval, ∀ z ∈ costaGTBoundaryInterval,
        ‖d x-d z‖ ≤ (64*ρ^2)*|x-z| := by
  obtain ⟨C,hC,a,ha,hkin⟩ := costaArticleBoundary_radialRoot_full_kinematics_uniform
  obtain ⟨b,hb,hupper⟩ := costaArticleBoundary_radialRoot_speed_upper_uniform
  let N : ℝ≥0 := Real.toNNReal C
  have hN : (N:ℝ) = C := Real.coe_toNNReal _ hC.le
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro ε hε he y hy radius hspec γ hγ t₀ c ρ hρ hρle v u n d
  have hsecond : ∀ t, ‖deriv (deriv γ) t‖ ≤ 2 := fun t =>
    (hkin ε hε (he.trans_le (min_le_left _ _)) y hy radius hspec t).2.1
  have hthird : ∀ t, ‖iteratedDeriv 3 γ t‖ ≤ (N:ℝ) := by
    intro t
    rw [hN]
    exact (hkin ε hε (he.trans_le (min_le_left _ _)) y hy radius hspec t).2.2
  have hlower : (1/2:ℝ) ≤ ‖deriv γ t₀‖ :=
    (hkin ε hε (he.trans_le (min_le_left _ _)) y hy radius hspec t₀).1
  have htop : ‖deriv γ t₀‖ ≤ 2 :=
    hupper ε hε (he.trans_le (min_le_right _ _)) y hy radius hspec t₀
  exact c.scaled_curve_first_order γ hγ hsecond N hthird t₀ hlower htop ρ hρ hρle

end SteklovLean.Costa
