module

public import SteklovLean.Costa.ActualGTScaledPotential
public import SteklovLean.Costa.SaddleBoundaryChartCompatibility

@[expose] public section

/-! Actual functions used by the local GT problem do not depend on the chosen
chart witness. This turns geometric compatibility of tangent charts into
compatibility of the equation, solution, potential, and boundary fields. -/

noncomputable section
namespace SteklovLean.Costa

open Set Metric
open Filter
open scoped NNReal Topology

/-- Two independently obtained actual boundary curves are equal when their
radial profiles satisfy the same unique graph-sphere intersection condition. -/
theorem costaRescaledBoundaryRadius_eq_of_rootSpec
    (ε : ℝ) (y : ℂ) (radius₁ radius₂ : ℝ → ℝ)
    (hunique : ∀ t : ℝ, ∀ r₁ r₂ : ℝ,
      (r₁ ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (r₁ • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
        ‖ε • (r₁ • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight (ε • (r₁ • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2) →
      (r₂ ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (r₂ • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
        ‖ε • (r₂ • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight (ε • (r₂ • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2) →
      r₁ = r₂)
    (hroot₁ : ∀ t : ℝ,
      radius₁ t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radius₁ t • saddleUnitCircleDirection y t) ∈
          saddleHorizontalChart.target ∧
        ‖ε • (radius₁ t • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight
            (ε • (radius₁ t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2)
    (hroot₂ : ∀ t : ℝ,
      radius₂ t ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radius₂ t • saddleUnitCircleDirection y t) ∈
          saddleHorizontalChart.target ∧
        ‖ε • (radius₂ t • saddleUnitCircleDirection y t)‖ ^ 2 +
          saddleGraphHeight
            (ε • (radius₂ t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2) :
    radius₁ = radius₂ := by
  funext t
  exact hunique t (radius₁ t) (radius₂ t) (hroot₁ t) (hroot₂ t)

theorem costaGTScaledCoordinate_mem_centralBall
    (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8)
    (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare) :
    ρ * p.1 ∈ Metric.closedBall 0 (1 / 32 : ℝ) := by
  have hx : |p.1| ≤ 1 / 32 := abs_le.mpr hp.1
  have hscaled : |ρ * p.1| ≤ 1 / 256 := by
    rw [abs_mul, abs_of_pos hρ]
    calc
      ρ * |p.1| ≤ ρ * (1 / 32) := mul_le_mul_of_nonneg_left hx hρ.le
      _ ≤ (1 / 8) * (1 / 32) := mul_le_mul_of_nonneg_right hρle (by norm_num)
      _ = 1 / 256 := by norm_num
  have hscaled' : dist (ρ * p.1) 0 ≤ (1 / 32 : ℝ) := by
    rw [Real.dist_eq]
    simpa using hscaled.trans (by norm_num : (1 / 256 : ℝ) ≤ 1 / 32)
  simpa only [Metric.mem_closedBall] using hscaled'


theorem costaGTScaledGraph_deriv_chart_eqOn
    {γ : ℝ → ℂ} {t₀ ρ x : ℝ}
    (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8)
    (c₁ c₂ : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hx : x ∈ costaGTBoundaryInterval) :
    deriv (costaGTScaledGraph ρ c₁.graphFunction) x =
      deriv (costaGTScaledGraph ρ c₂.graphFunction) x := by
  let T : Set ℝ := (fun z : ℝ => ρ * z) ⁻¹' Metric.ball 0 (1 / 32 : ℝ)
  have hTopen : IsOpen T := by
    exact isOpen_ball.preimage (by fun_prop)
  have hxabs : |x| ≤ 1 / 32 := abs_le.mpr (by
    simpa [costaGTBoundaryInterval] using hx)
  have hxscaled : |ρ * x| ≤ 1 / 256 := by
    rw [abs_mul, abs_of_pos hρ]
    calc
      ρ * |x| ≤ ρ * (1 / 32) := mul_le_mul_of_nonneg_left hxabs hρ.le
      _ ≤ (1 / 8) * (1 / 32) := mul_le_mul_of_nonneg_right hρle (by norm_num)
      _ = 1 / 256 := by norm_num
  have hxT : x ∈ T := by
    change dist (ρ * x) 0 < (1 / 32 : ℝ)
    rw [Real.dist_eq]
    simpa using lt_of_le_of_lt hxscaled (by norm_num : (1 / 256 : ℝ) < 1 / 32)
  have hlocal :
      costaGTScaledGraph ρ c₁.graphFunction =ᶠ[𝓝 x]
        costaGTScaledGraph ρ c₂.graphFunction := by
    filter_upwards [hTopen.mem_nhds hxT] with z hz
    change ρ * z ∈ Metric.ball 0 (1 / 32 : ℝ) at hz
    have hz' : ρ * z ∈ Metric.closedBall 0 (1 / 32 : ℝ) :=
      Metric.ball_subset_closedBall hz
    have hgraph := c₁.graphFunction_eqOn_centralBall c₂ (ρ * z) hz'
    simp [costaGTScaledGraph, hgraph]
  exact hlocal.deriv_eq

theorem costaGTScaledGraph_secondDeriv_chart_eqOn
    {γ : ℝ → ℂ} {t₀ ρ x : ℝ}
    (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8)
    (c₁ c₂ : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hx : x ∈ costaGTBoundaryInterval) :
    iteratedDeriv 2 (costaGTScaledGraph ρ c₁.graphFunction) x =
      iteratedDeriv 2 (costaGTScaledGraph ρ c₂.graphFunction) x := by
  let T : Set ℝ := (fun z : ℝ => ρ * z) ⁻¹' Metric.ball 0 (1 / 32 : ℝ)
  have hTopen : IsOpen T := by
    exact isOpen_ball.preimage (by fun_prop)
  have hxabs : |x| ≤ 1 / 32 := abs_le.mpr (by
    simpa [costaGTBoundaryInterval] using hx)
  have hxscaled : |ρ * x| ≤ 1 / 256 := by
    rw [abs_mul, abs_of_pos hρ]
    calc
      ρ * |x| ≤ ρ * (1 / 32) := mul_le_mul_of_nonneg_left hxabs hρ.le
      _ ≤ (1 / 8) * (1 / 32) := mul_le_mul_of_nonneg_right hρle (by norm_num)
      _ = 1 / 256 := by norm_num
  have hxT : x ∈ T := by
    change dist (ρ * x) 0 < (1 / 32 : ℝ)
    rw [Real.dist_eq]
    simpa using lt_of_le_of_lt hxscaled (by norm_num : (1 / 256 : ℝ) < 1 / 32)
  have hlocal :
      costaGTScaledGraph ρ c₁.graphFunction =ᶠ[𝓝 x]
        costaGTScaledGraph ρ c₂.graphFunction := by
    filter_upwards [hTopen.mem_nhds hxT] with z hz
    change ρ * z ∈ Metric.ball 0 (1 / 32 : ℝ) at hz
    have hz' : ρ * z ∈ Metric.closedBall 0 (1 / 32 : ℝ) :=
      Metric.ball_subset_closedBall hz
    have hgraph := c₁.graphFunction_eqOn_centralBall c₂ (ρ * z) hz'
    simp [costaGTScaledGraph, hgraph]
  have hderivLocal := hlocal.deriv
  have hsecond := hderivLocal.deriv_eq
  simpa only [iteratedDeriv_succ', iteratedDeriv_one, iteratedDeriv_zero] using hsecond


/-- Coefficient equality also holds on the full closed coefficient square
used by the analytic controls, including its corners. -/
theorem costaGTScaledLaplacianCoefficients_chart_eqOn_coefficientSquare
    {γ : ℝ → ℂ} {t₀ ρ : ℝ}
    (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8)
    (c₁ c₂ : CostaBoundaryProjectionFlatteningChart γ t₀) :
    ∀ p ∈ (Metric.closedBall 0 (1 / 32 : ℝ) ×ˢ
        Metric.closedBall 0 (1 / 32 : ℝ)),
      costaFlattenedLaplacianA12 (costaGTScaledGraph ρ c₁.graphFunction) p =
        costaFlattenedLaplacianA12 (costaGTScaledGraph ρ c₂.graphFunction) p ∧
      costaFlattenedLaplacianA22 (costaGTScaledGraph ρ c₁.graphFunction) p =
        costaFlattenedLaplacianA22 (costaGTScaledGraph ρ c₂.graphFunction) p ∧
      costaFlattenedLaplacianB2 (costaGTScaledGraph ρ c₁.graphFunction) p =
        costaFlattenedLaplacianB2 (costaGTScaledGraph ρ c₂.graphFunction) p := by
  intro p hp
  have hx : p.1 ∈ costaGTBoundaryInterval := by
    have hxabs : |p.1| ≤ 1 / 32 := by
      simpa [Metric.mem_closedBall, Real.dist_eq, Real.norm_eq_abs] using hp.1
    simpa [costaGTBoundaryInterval] using abs_le.mp hxabs
  have hfirst := costaGTScaledGraph_deriv_chart_eqOn hρ hρle c₁ c₂ hx
  have hsecond := costaGTScaledGraph_secondDeriv_chart_eqOn hρ hρle c₁ c₂ hx
  simp [costaFlattenedLaplacianA12, costaFlattenedLaplacianA22,
    costaFlattenedLaplacianB2, hfirst, hsecond]

/-- Uniform coefficient estimates proved on one actual chart transport to any
other chart of the same boundary point. The transport is proved on the full
closed square on which the coefficient, supremum, and ellipticity controls
are stated. -/
theorem costaGTScaledFlattenedLaplacianControls_chart_transfer
    {γ : ℝ → ℂ} {t₀ : ℝ} {ρ α H : ℝ≥0}
    (hρ : 0 < (ρ : ℝ)) (hρle : (ρ : ℝ) ≤ 1 / 8)
    (c₁ c₂ : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hcontrols : costaGTScaledFlattenedLaplacianControls ρ α H c₁.graphFunction) :
    costaGTScaledFlattenedLaplacianControls ρ α H c₂.graphFunction := by
  have heq := costaGTScaledLaplacianCoefficients_chart_eqOn_coefficientSquare
    hρ hρle c₁ c₂
  have heqPrincipal : ∀ p ∈ (Metric.closedBall 0 (1 / 32 : ℝ) ×ˢ
      Metric.closedBall 0 (1 / 32 : ℝ)), ∀ ξ : CostaGTPlane,
      costaFlattenedLaplacianPrincipalForm
          (costaGTScaledGraph (ρ : ℝ) c₁.graphFunction) p ξ =
        costaFlattenedLaplacianPrincipalForm
          (costaGTScaledGraph (ρ : ℝ) c₂.graphFunction) p ξ := by
    intro p hp ξ
    simp [costaFlattenedLaplacianPrincipalForm, heq p hp]
  unfold costaGTScaledFlattenedLaplacianControls at hcontrols ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq
    rw [← heq p hp |>.1, ← heq q hq |>.1]
    exact hcontrols.1 p hp q hq
  · intro p hp q hq
    rw [← heq p hp |>.2.1, ← heq q hq |>.2.1]
    exact hcontrols.2.1 p hp q hq
  · intro p hp q hq
    rw [← heq p hp |>.2.2, ← heq q hq |>.2.2]
    exact hcontrols.2.2.1 p hp q hq
  · intro p hp
    rcases hcontrols.2.2.2.1 p hp with ⟨h₁, h₂, h₃⟩
    rw [← heq p hp |>.1, ← heq p hp |>.2.1, ← heq p hp |>.2.2]
    exact ⟨h₁, h₂, h₃⟩
  · intro p hp ξ
    rcases hcontrols.2.2.2.2 p hp ξ with ⟨h₁, h₂⟩
    rw [← heqPrincipal p hp ξ]
    exact ⟨h₁, h₂⟩

/-- Closed and strict physical-level collars transfer between actual chart
witnesses. The physical level function is chart-independent; only the graph
used to describe its sublevel side changes. -/
theorem costaGTPhysicalLevelCollars_chart_transfer
    {γ : ℝ → ℂ} {t₀ δ level : ℝ}
    (c₁ c₂ : CostaBoundaryProjectionFlatteningChart γ t₀)
    (F : ℝ × ℝ → ℝ)
    (hclosed : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c₁.graphFunction x| ≤ δ →
        (level ≤ F (x, r) ↔ r ≤ c₁.graphFunction x))
    (hinterior : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c₁.graphFunction x| ≤ δ →
        (level < F (x, r) ↔ r < c₁.graphFunction x)) :
    (∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c₂.graphFunction x| ≤ δ →
        (level ≤ F (x, r) ↔ r ≤ c₂.graphFunction x)) ∧
    (∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c₂.graphFunction x| ≤ δ →
        (level < F (x, r) ↔ r < c₂.graphFunction x)) := by
  have hgraph : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32),
      c₁.graphFunction x = c₂.graphFunction x := by
    intro x hx
    have hxabs : |x| ≤ 1 / 32 := abs_le.mpr (by simpa using hx)
    have hxball : x ∈ Metric.closedBall 0 (1 / 32 : ℝ) := by
      simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using hxabs
    exact c₁.graphFunction_eqOn_centralBall c₂ x hxball
  constructor
  · intro x hx r hr
    have hr₁ : |r - c₁.graphFunction x| ≤ δ := by
      simpa [hgraph x hx] using hr
    simpa [hgraph x hx] using hclosed x hx r hr₁
  · intro x hx r hr
    have hr₁ : |r - c₁.graphFunction x| ≤ δ := by
      simpa [hgraph x hx] using hr
    simpa [hgraph x hx] using hinterior x hx r hr₁

/-- The physical article point represented by an outer-square coordinate is
independent of the genuine chart witness. -/
theorem costaGTPhysicalArticleMap_chart_eqOn
    {γ : ℝ → ℂ} {t₀ ε ρ : ℝ}
    (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8)
    (c₁ c₂ : CostaBoundaryProjectionFlatteningChart γ t₀) :
    ∀ p ∈ costaGTOuterHalfSquare,
      costaGTPhysicalArticleMap γ t₀ ε ρ c₁ p =
        costaGTPhysicalArticleMap γ t₀ ε ρ c₂ p := by
  intro p hp
  have hx := costaGTScaledCoordinate_mem_centralBall ρ hρ hρle p hp
  have hgraph := c₁.graphFunction_eqOn_centralBall c₂ (ρ * p.1) hx
  simp [costaGTPhysicalArticleMap, hgraph]


/-- The compactified Jacobi potential pulled to the actual GT square is
independent of the chart witness. -/
theorem costaGTScaledJacobiPotential_chart_eqOn
    {γ : ℝ → ℂ} {t₀ ε ρ : ℝ}
    (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8)
    (c₁ c₂ : CostaBoundaryProjectionFlatteningChart γ t₀) :
    ∀ p ∈ costaGTOuterHalfSquare,
      costaGTScaledJacobiPotential γ t₀ ε ρ c₁ p =
        costaGTScaledJacobiPotential γ t₀ ε ρ c₂ p := by
  intro p hp
  unfold costaGTScaledJacobiPotential
  rw [costaGTPhysicalArticleMap_chart_eqOn hρ hρle c₁ c₂ p hp]

/-- Potential Holder and supremum controls transfer between actual chart
witnesses because the pulled-back potential agrees on the complete closed
GT half-square. -/
theorem costaGTScaledJacobiPotential_controls_chart_transfer
    {γ : ℝ → ℂ} {t₀ ε ρ : ℝ} {α M : ℝ≥0}
    (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8)
    (c₁ c₂ : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hcontrols : 0 < M ∧
      HolderOnWith M α (costaGTScaledJacobiPotential γ t₀ ε ρ c₁)
        costaGTOuterHalfSquare ∧
      ∀ p ∈ costaGTOuterHalfSquare,
        ‖costaGTScaledJacobiPotential γ t₀ ε ρ c₁ p‖ ≤ (M : ℝ)) :
    0 < M ∧
      HolderOnWith M α (costaGTScaledJacobiPotential γ t₀ ε ρ c₂)
        costaGTOuterHalfSquare ∧
      ∀ p ∈ costaGTOuterHalfSquare,
        ‖costaGTScaledJacobiPotential γ t₀ ε ρ c₂ p‖ ≤ (M : ℝ) := by
  refine ⟨hcontrols.1, ?_, ?_⟩
  · intro p hp q hq
    rw [← costaGTScaledJacobiPotential_chart_eqOn (ε := ε) (ρ := ρ)
        hρ hρle c₁ c₂ p hp,
      ← costaGTScaledJacobiPotential_chart_eqOn (ε := ε) (ρ := ρ)
        hρ hρle c₁ c₂ q hq]
    exact hcontrols.2.1 p hp q hq
  · intro p hp
    rw [← costaGTScaledJacobiPotential_chart_eqOn (ε := ε) (ρ := ρ)
      hρ hρle c₁ c₂ p hp]
    exact hcontrols.2.2 p hp


end SteklovLean.Costa


