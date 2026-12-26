module

public import SteklovLean.Costa.ActualGTUniformProblemFamily
public import SteklovLean.Costa.BoundaryHessianUniformChartRegular

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter Metric Complex CostaChallenge
open scoped NNReal Topology ContDiff
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 200000

/-- The actual article-coordinate boundary curve in every assembled chart is
uniformly bounded, independently of the choice of radial-root witness. -/
theorem costaActualGTChartAssembly_gamma_uniform_bound
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (K : CostaGTFlatObliqueControls) :
    ∃ e > 0, ∀ ε (hε : 0 < ε), ε < e →
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε α) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H ε hε α u t₀ K), ‖W.gamma t₀‖ ≤ 2 := by
  obtain ⟨C,hC,a,ha,hvalue⟩ := saddleRescaledSphereLevel_global_article_boundary_value_estimate
  obtain ⟨b,hb,hroot⟩ := saddleRescaledSphereLevel_existsUnique_radial_root
  let e : ℝ := min a (min b (min 1 (1/(C+1))))
  have he : 0 < e := by dsimp [e]; positivity
  refine ⟨e,he,?_⟩
  intro ε hε hsmall u t₀ W
  have ha' : ε < a := hsmall.trans_le (min_le_left _ _)
  have hb' : ε < b := hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h1 : ε < 1 := hsmall.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hc : ε < 1/(C+1) := hsmall.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨R,hR,hperiod,hvalueR⟩ := hvalue ε hε ha' W.direction W.direction_norm
  have hrootUnique (t : ℝ) : W.boundaryRadius t = R t := by
    obtain ⟨r,hr,hunique⟩ := hroot ε hε hb' (saddleUnitCircleDirection W.direction t)
      (saddleUnitCircleDirection_norm W.direction_norm t)
    exact (hunique _ (W.boundaryRadius_spec t)).trans
      (hunique _ ⟨(hvalueR t).1,(hvalueR t).2.1,(hvalueR t).2.2.1⟩).symm
  have hR' : W.boundaryRadius = R := funext hrootUnique
  have hclose := (hvalueR t₀).2.2.2
  have hunit := saddleUnitCircleDirection_norm W.direction_norm t₀
  have hnorm := norm_sub_norm_le (saddleRescaledBoundaryArticleCoordinate ε R W.direction t₀)
    (saddleUnitCircleDirection W.direction t₀)
  rw [hunit] at hnorm
  have hc' : ε*(C+1) < 1 := (lt_div_iff₀ (by positivity)).mp hc
  rw [W.gamma_eq,hR']
  nlinarith [mul_nonneg hC.le (show 0 ≤ ε-ε^2 by nlinarith)]

/-- The explicit coordinates of every assembled physical chart remain in a
uniform ball on the standard GT square. -/
theorem costaActualGTChartAssembly_coordinate_uniform_bound
    (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H ε hε α) (t₀ : ℝ)
    (K : CostaGTFlatObliqueControls) (W : CostaActualGTChartAssembly H ε hε α u t₀ K) :
    ∀ p ∈ costaGTOuterHalfSquare,
      ‖(W.rho*p.1,W.rho*p.2+W.chart.graphFunction (W.rho*p.1))‖ ≤ (1/16:ℝ) := by
  have hgraphZero := W.chart.graph_value_center W.gamma t₀
  have hgraphDiff : ∀ x : ℝ, x ∈ closedBall 0 (1/32:ℝ) → DifferentiableAt ℝ W.chart.graphFunction x := by
    intro x hx
    exact (W.chart.graph_smooth.contDiffAt
      (W.chart.parameterChart.open_target.mem_nhds (W.chart.target_uniform_radius hx))).differentiableAt (by simp)
  have hgraphSlope : ∀ x : ℝ, x ∈ closedBall 0 (1/32:ℝ) → ‖deriv W.chart.graphFunction x‖ ≤ 1 :=
    W.chart.graph_deriv_norm_le_one W.gamma W.gamma_smooth W.acceleration_bound t₀ W.speed_lower
  have hgraphValue : ∀ x : ℝ, x ∈ closedBall 0 (1/32:ℝ) → ‖W.chart.graphFunction x‖ ≤ 1/32 := by
    intro x hx
    have hmv : ‖W.chart.graphFunction x-W.chart.graphFunction 0‖ ≤ 1*‖x-0‖ :=
      Convex.norm_image_sub_le_of_norm_deriv_le (C := 1) (s := closedBall 0 (1/32:ℝ)) (x := 0) (y := x)
        hgraphDiff hgraphSlope (convex_closedBall 0 _) (by simp) hx
    calc
      ‖W.chart.graphFunction x‖ = ‖W.chart.graphFunction x-W.chart.graphFunction 0‖ := by rw [hgraphZero]; simp
      _ ≤ 1*‖x-0‖ := hmv
      _ = ‖x‖ := by simp
      _ ≤ 1/32 := by simpa [dist_eq_norm] using hx
  intro p hp
  have hx : |p.1| ≤ (1/32:ℝ) := abs_le.mpr hp.1
  have hy : |p.2| ≤ (1/32:ℝ) := abs_le.mpr ⟨hp.2.1,hp.2.2.trans (by norm_num)⟩
  have hscaledx : |W.rho*p.1| ≤ (1/32:ℝ) := by
    rw [abs_mul,abs_of_pos W.rho_pos]
    nlinarith [mul_le_mul W.rho_le hx (abs_nonneg p.1) (by norm_num)]
  have hscaledy : |W.rho*p.2| ≤ (1/32:ℝ) := by
    rw [abs_mul,abs_of_pos W.rho_pos]
    nlinarith [mul_le_mul W.rho_le hy (abs_nonneg p.2) (by norm_num)]
  have hxball : W.rho*p.1 ∈ closedBall (0:ℝ) (1/32) := by
    simpa [mem_closedBall,Real.dist_eq] using hscaledx
  have hg := hgraphValue _ hxball
  rw [Prod.norm_def]
  apply max_le
  · rw [Real.norm_eq_abs]
    linarith
  · calc
      ‖W.rho*p.2+W.chart.graphFunction (W.rho*p.1)‖ ≤
          ‖W.rho*p.2‖ + ‖W.chart.graphFunction (W.rho*p.1)‖ := norm_add_le _ _
      _ ≤ 1/16 := by rw [Real.norm_eq_abs]; linarith

/-- A single positive hole threshold makes every point of every actual
assembled physical GT chart a regular Costa parameter. The threshold is
independent of the hole, source, chart center, and chart witness. -/
theorem costaActualGTChartAssembly_regular_uniform
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (K : CostaGTFlatObliqueControls) :
    ∃ e > 0, ∀ ε (hε : 0 < ε), ε < e →
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε α) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H ε hε α u t₀ K), ∀ p ∈ costaGTOuterHalfSquare,
          costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart p ∈ costaRegularParameters := by
  obtain ⟨e₁,he₁,hgamma⟩ := costaActualGTChartAssembly_gamma_uniform_bound H α K
  obtain ⟨e₂,he₂,hregular⟩ := costaGTPhysicalArticleMap_uniform_regular 2 2 (1/16) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨min e₁ e₂,lt_min he₁ he₂,?_⟩
  intro ε hε hs u t₀ W p hp
  have h₁ : ε < e₁ := hs.trans_le (min_le_left _ _)
  have h₂ : |ε| < e₂ := by rw [abs_of_pos hε]; exact hs.trans_le (min_le_right _ _)
  exact hregular ε h₂ W.gamma t₀ W.rho W.chart (hgamma ε hε h₁ u t₀ W)
    W.speed_upper (costaActualGTChartAssembly_coordinate_uniform_bound H ε hε α u t₀ K W) p hp


end SteklovLean.Costa
