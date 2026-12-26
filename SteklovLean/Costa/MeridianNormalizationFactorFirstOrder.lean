module

public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.ActualGTUniformProblemFamily
public import SteklovLean.Costa.ArticleBoundaryRealProfileUniform

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 200000

private theorem chart_cast_symm {γ γ' : ℝ → ℂ} {t₀ : ℝ} (h : γ = γ')
    (c : CostaBoundaryProjectionFlatteningChart γ t₀) (x : ℝ) :
    (h ▸ c).parameterChart.symm x = c.parameterChart.symm x := by
  cases h
  rfl

/-- A smooth quadratic correction on the genuine assembled boundary has a
positive unit-scale factor with uniform first-order Hölder control. -/
theorem costaMeridian_assembledChart_quadraticFactor_first_order
    (P : ℝ × ℂ → ℝ) (hP : ContDiff ℝ ∞ P) (H : HoffmanMeeks1985CostaEmbeddedness)
    (α : ℝ≥0) (hα : α ≤ 1) (K : CostaGTFlatObliqueControls) :
    ∃ C > 0, ∃ δ > 0, ∀ ε (hε : 0 < ε), ε < δ →
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε α) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H ε hε α u t₀ K),
      let f : ℝ → ℝ := fun x => 1+ε^2*P (ε,Real.pi⁻¹ • W.gamma (W.chart.parameterChart.symm (W.rho*x)))
      ∃ df : ℝ → ℝ,
        (∀ x ∈ costaGTBoundaryInterval,
          (1/2:ℝ) ≤ f x ∧ f x ≤ 3/2 ∧ HasDerivAt f (df x) x ∧ |df x| ≤ ε^2*W.rho*C) ∧
        ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
          |df x-df y| ≤ (ε^2*C*W.rho*W.rho^(α:ℝ))*|x-y|^(α:ℝ) := by
  obtain ⟨C,hC,a,ha,hprofile⟩ := costaArticleBoundary_scaledRealProfile_uniform_first_order P hP α hα
  let δ := min a (min 1 (1/(4*(C+1))))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨C,hC,δ,hδ,?_⟩
  intro ε hε he u t₀ W f
  have hs : ε < a ∧ ε < 1 ∧ ε < 1/(4*(C+1)) := by simpa [δ,lt_min_iff] using he
  have hε2 : ε^2 ≤ ε := by nlinarith [hs.2.1]
  have hsmall : ε^2*C ≤ 1/4 := by
    have hh : ε*(4*(C+1)) < 1 := (lt_div_iff₀ (by positivity : 0 < 4*(C+1))).mp hs.2.2
    nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hε2)]
  let γ := saddleRescaledBoundaryArticleCoordinate ε W.boundaryRadius W.direction
  have hγ : ContDiff ℝ ∞ γ := by
    dsimp [γ]
    exact W.gamma_eq ▸ W.gamma_smooth
  let c : CostaBoundaryProjectionFlatteningChart γ t₀ := by
    dsimp [γ]
    exact W.gamma_eq ▸ W.chart
  obtain ⟨d,hder,hholder⟩ := hprofile ε hε hs.1 W.direction W.direction_norm W.boundaryRadius
    W.boundaryRadius_spec hγ t₀ c W.rho W.rho_pos W.rho_le
  have hchart (x : ℝ) : c.parameterChart.symm x = W.chart.parameterChart.symm x := by
    change (W.gamma_eq ▸ W.chart).parameterChart.symm x = W.chart.parameterChart.symm x
    exact chart_cast_symm W.gamma_eq W.chart x
  let F : ℝ → ℝ := fun x => P (ε,Real.pi⁻¹ • W.gamma (W.chart.parameterChart.symm (W.rho*x)))
  have hF : ∀ x ∈ costaGTBoundaryInterval, HasDerivAt F (d x) x ∧ |F x| ≤ C ∧ |d x| ≤ W.rho*C := by
    intro x hx
    have hh := hder x hx
    simpa only [hchart,← W.gamma_eq] using hh
  let df : ℝ → ℝ := fun x => ε^2*d x
  refine ⟨df,?_,?_⟩
  · intro x hx
    obtain ⟨hd,hf,hdb⟩ := hF x hx
    have habs : |ε^2*F x| ≤ 1/4 := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg ε)]
      exact (mul_le_mul_of_nonneg_left hf (sq_nonneg ε)).trans hsmall
    have hrange := abs_le.mp habs
    have hFder : HasDerivAt f (df x) x := by
      change HasDerivAt (fun x => 1+ε^2*F x) (ε^2*d x) x
      simpa using (hd.const_mul (ε^2)).const_add 1
    refine ⟨?_,?_,hFder,?_⟩
    · change (1/2:ℝ) ≤ 1+ε^2*F x
      linarith
    · change 1+ε^2*F x ≤ 3/2
      linarith
    · change |ε^2*d x| ≤ _
      rw [abs_mul,abs_of_nonneg (sq_nonneg ε)]
      exact (mul_le_mul_of_nonneg_left hdb (sq_nonneg ε)).trans_eq (by ring)
  · intro x hx y hy
    change |ε^2*d x-ε^2*d y| ≤ _
    rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg ε)]
    exact (mul_le_mul_of_nonneg_left (hholder x hx y hy) (sq_nonneg ε)).trans_eq (by ring)

end SteklovLean.Costa
