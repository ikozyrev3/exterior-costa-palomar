module

public import SteklovLean.Costa.MeridianNormalizationFactorFirstOrder
public import SteklovLean.Costa.PositiveInverseScaledFirstOrder

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology
set_option maxHeartbeats 8000000

/-- The reciprocal of the positive quadratic boundary factor has uniform
scaled first-order Hölder control on every assembled Costa chart. -/
theorem costaMeridian_assembledChart_quadraticFactor_inverse_first_order
    (P : ℝ × ℂ → ℝ) (hP : ContDiff ℝ ∞ P) (H : HoffmanMeeks1985CostaEmbeddedness)
    (α : ℝ≥0) (hα : α ≤ 1) (K : CostaGTFlatObliqueControls) :
    ∃ N > 0, ∃ δ > 0, ∀ ε (hε : 0 < ε), ε < δ →
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε α) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H ε hε α u t₀ K),
      let f : ℝ → ℝ := fun x => 1+ε^2*P (ε,Real.pi⁻¹ • W.gamma (W.chart.parameterChart.symm (W.rho*x)))
      ∃ d : ℝ → ℝ,
        (∀ x ∈ costaGTBoundaryInterval,
          HasDerivAt (fun x => (f x)⁻¹) (d x) x ∧ |(f x)⁻¹| ≤ N ∧ |d x| ≤ W.rho*N) ∧
        ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
          |d x-d y| ≤ (N*W.rho*W.rho^(α:ℝ))*|x-y|^(α:ℝ) := by
  obtain ⟨C,hC,a,ha,hfactor⟩ := costaMeridian_assembledChart_quadraticFactor_first_order P hP H α hα K
  obtain ⟨N,hN,hinv⟩ := costaGTBoundary_scaledPositiveInverse_first_order α hα C hC.le
  refine ⟨N,hN,min a 1,lt_min ha (by norm_num),?_⟩
  intro ε hε he u t₀ W f
  have hρ : 0 < W.rho := W.rho_pos
  have hε2 : ε^2 ≤ 1 := by nlinarith [(lt_min_iff.mp he).2,sq_nonneg (ε-1)]
  obtain ⟨df,hfirst,hholder⟩ := hfactor ε hε (he.trans_le (min_le_left _ _)) u t₀ W
  have hfirst' : ∀ x ∈ costaGTBoundaryInterval,
      f x ∈ Icc (1/2:ℝ) (3/2) ∧ HasDerivAt f (df x) x ∧ |df x| ≤ W.rho*C := by
    intro x hx
    obtain ⟨hl,hu,hd,hb⟩ := hfirst x hx
    refine ⟨⟨hl,hu⟩,hd,hb.trans ?_⟩
    have hh := mul_le_mul_of_nonneg_right hε2 (show 0 ≤ W.rho*C by positivity)
    nlinarith
  have hholder' : ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |df x-df y| ≤ (C*W.rho*W.rho^(α:ℝ))*|x-y|^(α:ℝ) := by
    intro x hx y hy
    have hh := hholder x hx y hy
    have hpos : 0 ≤ C*W.rho*W.rho^(α:ℝ)*|x-y|^(α:ℝ) := by positivity
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_right hε2 hpos])
  exact ⟨fun x => -(f x)⁻¹^2*df x,
    hinv W.rho W.rho_pos (W.rho_le.trans (by norm_num)) f df hfirst' hholder'⟩

end SteklovLean.Costa
