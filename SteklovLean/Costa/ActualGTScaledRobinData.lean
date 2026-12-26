module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import SteklovLean.Costa.ExternalObliqueSchauder

@[expose] public section

/-! Transfer the article tangent-chart Robin datum through the final spatial
dilation used to put the oblique problem on the fixed GT square. -/

noncomputable section
namespace SteklovLean.Costa

open Set
open scoped NNReal ContDiff

/-- The article tangent-coordinate Robin datum, pulled back to the fixed GT
boundary interval by the chart dilation. -/
def costaGTScaledRobinBoundaryData (ρ : ℝ) (b : ℝ → ℝ) : ℝ → ℝ :=
  fun x => b (ρ * x)

/-- Scaling an article tangent-chart datum to the fixed GT interval preserves
its value control and introduces exactly one factor of `rho` in the first
derivative and in the derivative Hölder coefficient. The derivative Hölder
factor is recorded as `rho * rho^alpha`, which is the article's
`rho^(1+alpha)` scaling for positive `rho`. -/
theorem costaGTScaledRobinBoundaryData_controls
    (α : ℝ≥0) (hα : 0 < α) (ρ Z : ℝ)
    (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8) (hZ : 0 ≤ Z)
    (b : ℝ → ℝ)
    (hb : ContDiffOn ℝ 1 b costaGTBoundaryIntervalInterior)
    (hbValue : ∀ x ∈ costaGTBoundaryInterval, |b x| ≤ Z)
    (hbDerivative : ∀ x ∈ costaGTBoundaryInterval,
      |deriv b x| ≤ 4 * Z)
    (hbDerivativeHolder : HolderOnWith (Real.toNNReal (152 * Z)) α
      (deriv b) costaGTBoundaryInterval) :
    ContDiffOn ℝ 1 (costaGTScaledRobinBoundaryData ρ b)
      costaGTBoundaryIntervalInterior ∧
    ContinuousOn (costaGTScaledRobinBoundaryData ρ b)
      costaGTBoundaryInterval ∧
    ContinuousOn (deriv (costaGTScaledRobinBoundaryData ρ b))
      costaGTBoundaryInterval ∧
    (∀ x ∈ costaGTBoundaryInterval,
      ‖costaGTScaledRobinBoundaryData ρ b x‖ ≤ (Real.toNNReal Z : ℝ)) ∧
    (∀ x ∈ costaGTBoundaryInterval,
      ‖deriv (costaGTScaledRobinBoundaryData ρ b) x‖ ≤
        (Real.toNNReal (4 * ρ * Z) : ℝ)) ∧
    HolderOnWith
      (Real.toNNReal ρ *
        (Real.toNNReal (152 * Z) * (Real.toNNReal ρ) ^ (α : ℝ))) α
      (deriv (costaGTScaledRobinBoundaryData ρ b)) costaGTBoundaryInterval ∧
    (∀ x ∈ costaGTBoundaryInterval,
      deriv (costaGTScaledRobinBoundaryData ρ b) x =
        ρ * deriv b (ρ * x)) := by
  let I : Set ℝ := costaGTBoundaryInterval
  let Iint : Set ℝ := costaGTBoundaryIntervalInterior
  let dilate : ℝ → ℝ := fun x => ρ * x
  let L : ℝ≥0 := Real.toNNReal ρ
  have hρleOne : ρ ≤ 1 := by linarith
  have hLcoe : (L : ℝ) = ρ := by
    dsimp [L]
    exact Real.coe_toNNReal _ hρ.le
  have hmap : MapsTo dilate I I := by
    intro x hx
    have hx' : |x| ≤ 1 / 32 := abs_le.mpr (by
      simpa [I, costaGTBoundaryInterval] using hx)
    have hscaled : |ρ * x| ≤ 1 / 32 := by
      rw [abs_mul, abs_of_pos hρ]
      calc
        ρ * |x| ≤ ρ * (1 / 32) := mul_le_mul_of_nonneg_left hx' hρ.le
        _ ≤ 1 / 32 := by nlinarith [hρleOne]
    change ρ * x ∈ I
    have hh := abs_le.mp hscaled
    simpa [I, costaGTBoundaryInterval] using hh
  have hmapInterior : MapsTo dilate I Iint := by
    intro x hx
    have hx' : |x| ≤ 1 / 32 := abs_le.mpr (by
      simpa [I, costaGTBoundaryInterval] using hx)
    have hscaled : |ρ * x| ≤ 1 / 256 := by
      rw [abs_mul, abs_of_pos hρ]
      calc
        ρ * |x| ≤ (1 / 8) * (1 / 32) :=
          mul_le_mul hρle hx' (by norm_num) (by norm_num)
        _ = 1 / 256 := by norm_num
    change ρ * x ∈ Iint
    have hscaled' : -(1 / 32 : ℝ) < ρ * x ∧ ρ * x < 1 / 32 := by
      have := abs_le.mp hscaled
      constructor <;> nlinarith
    change ρ * x ∈ interior (Icc (-(1 / 32 : ℝ)) (1 / 32))
    rw [interior_Icc]
    exact hscaled'
  have hlinLip : LipschitzWith L dilate := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    calc
      |ρ * x - ρ * y| = ρ * |x - y| := by
        rw [show ρ * x - ρ * y = ρ * (x - y) by ring,
          abs_mul, abs_of_pos hρ]
      _ = (L : ℝ) * |x - y| := by rw [hLcoe]
      _ ≤ (L : ℝ) * |x - y| := le_rfl
  have hlinHolder : HolderWith L 1 dilate := hlinLip.holderWith
  have hlinHolderOn : HolderOnWith L 1 dilate I :=
    hlinHolder.holderOnWith I
  have hscaledSmooth : ContDiffOn ℝ 1 (costaGTScaledRobinBoundaryData ρ b) Iint := by
    intro x hx
    have hxρ : ρ * x ∈ Iint := hmapInterior (interior_subset hx)
    have hbAt : ContDiffAt ℝ 1 b (ρ * x) := by
      have hopen : IsOpen Iint := by
        exact isOpen_interior
      exact hb.contDiffAt (hopen.mem_nhds hxρ)
    have hdilateAt : ContDiffAt ℝ 1 dilate x := by
      dsimp [dilate]
      fun_prop
    change ContDiffWithinAt ℝ 1 (b ∘ dilate) Iint x
    exact (hbAt.comp x hdilateAt).contDiffWithinAt
  have hbContinuous : ContinuousOn b Iint :=
    contDiffOn_zero.mp (hb.of_le (by norm_num))
  have hscaledContinuous : ContinuousOn
      (costaGTScaledRobinBoundaryData ρ b) I := by
    change ContinuousOn (b ∘ dilate) I
    exact hbContinuous.comp (continuous_const.mul continuous_id).continuousOn hmapInterior
  have hderivFormula : ∀ x ∈ I,
      deriv (costaGTScaledRobinBoundaryData ρ b) x = ρ * deriv b (ρ * x) := by
    intro x hx
    have hxρ : ρ * x ∈ Iint := hmapInterior hx
    have hbAt : HasDerivAt b (deriv b (ρ * x)) (ρ * x) := by
      have hopen : IsOpen Iint := by
        exact isOpen_interior
      have hdiff := (hb.contDiffAt (hopen.mem_nhds hxρ)).differentiableAt
        (by norm_num)
      exact hdiff.hasDerivAt
    have hdilateAt : HasDerivAt dilate ρ x := by
      dsimp [dilate]
      simpa using (hasDerivAt_id x).const_mul ρ
    have hcomp := hbAt.comp x hdilateAt
    change deriv (b ∘ dilate) x = ρ * deriv b (ρ * x)
    rw [hcomp.deriv]
    ring
  have hcomposedHolder : HolderOnWith
      (Real.toNNReal (152 * Z) * L ^ (α : ℝ)) α
      (deriv b ∘ dilate) I := by
    simpa only [mul_one] using
      hbDerivativeHolder.comp hlinHolderOn hmap
  have hscaledHolder : HolderOnWith
      (L * (Real.toNNReal (152 * Z) * L ^ (α : ℝ))) α
      (dilate ∘ (deriv b ∘ dilate)) I := by
    have h := hlinHolder.comp_holderOnWith hcomposedHolder
    simpa only [Function.comp_def, NNReal.coe_one, one_mul, mul_one,
      NNReal.rpow_one, mul_assoc] using h
  have hscaledHolder' : HolderOnWith
      (L * (Real.toNNReal (152 * Z) * L ^ (α : ℝ))) α
      (deriv (costaGTScaledRobinBoundaryData ρ b)) I := by
    intro x hx y hy
    rw [hderivFormula x hx, hderivFormula y hy]
    exact hscaledHolder x hx y hy
  have hderivContinuous : ContinuousOn
      (deriv (costaGTScaledRobinBoundaryData ρ b)) I :=
    hscaledHolder'.continuousOn hα
  refine ⟨hscaledSmooth, hscaledContinuous, hderivContinuous, ?_, ?_, ?_, hderivFormula⟩
  · intro x hx
    have hxρ := hmap hx
    have hbound := hbValue (ρ * x) hxρ
    rw [Real.norm_eq_abs, Real.coe_toNNReal _ hZ]
    exact hbound
  · intro x hx
    rw [hderivFormula x hx, Real.norm_eq_abs, abs_mul, abs_of_pos hρ,
      Real.coe_toNNReal _ (mul_nonneg (by positivity) hZ)]
    have hbound := hbDerivative (ρ * x) (hmap hx)
    nlinarith [hbound]
  · exact hscaledHolder'

/-- Apply the final GT dilation to an actual tangent-projection chart datum.
The input chart smoothness and quantitative controls are exactly the local
slots produced by the article `Z`-norm estimate. -/
theorem costaGTScaledRobinBoundaryData_chart_adapter
    (α : ℝ≥0) (hα : 0 < α) (ρ Z : ℝ)
    (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8) (hZ : 0 ≤ Z)
    (γ : ℝ → ℂ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀) (b : ℝ → ℝ)
    (hbChart : ContDiffOn ℝ 1 (fun x => b (c.parameterChart.symm x))
      c.parameterChart.target)
    (hbValue : ∀ x ∈ costaGTBoundaryInterval,
      |b (c.parameterChart.symm x)| ≤ Z)
    (hbDerivative : ∀ x ∈ costaGTBoundaryInterval,
      |deriv (fun x => b (c.parameterChart.symm x)) x| ≤ 4 * Z)
    (hbDerivativeHolder : HolderOnWith (Real.toNNReal (152 * Z)) α
      (deriv (fun x => b (c.parameterChart.symm x)))
      costaGTBoundaryInterval) :
    ContDiffOn ℝ 1
      (costaGTScaledRobinBoundaryData ρ
        (fun x => b (c.parameterChart.symm x)))
      costaGTBoundaryIntervalInterior ∧
    ContinuousOn
      (costaGTScaledRobinBoundaryData ρ
        (fun x => b (c.parameterChart.symm x)))
      costaGTBoundaryInterval ∧
    ContinuousOn
      (deriv (costaGTScaledRobinBoundaryData ρ
        (fun x => b (c.parameterChart.symm x))))
      costaGTBoundaryInterval ∧
    (∀ x ∈ costaGTBoundaryInterval,
      ‖costaGTScaledRobinBoundaryData ρ
        (fun x => b (c.parameterChart.symm x)) x‖ ≤
        (Real.toNNReal Z : ℝ)) ∧
    (∀ x ∈ costaGTBoundaryInterval,
      ‖deriv (costaGTScaledRobinBoundaryData ρ
        (fun x => b (c.parameterChart.symm x))) x‖ ≤
        (Real.toNNReal (4 * ρ * Z) : ℝ)) ∧
    HolderOnWith
      (Real.toNNReal ρ *
        (Real.toNNReal (152 * Z) * (Real.toNNReal ρ) ^ (α : ℝ))) α
      (deriv (costaGTScaledRobinBoundaryData ρ
        (fun x => b (c.parameterChart.symm x))))
      costaGTBoundaryInterval ∧
    (∀ x ∈ costaGTBoundaryInterval,
      deriv (costaGTScaledRobinBoundaryData ρ
        (fun x => b (c.parameterChart.symm x))) x =
        ρ * deriv (fun x => b (c.parameterChart.symm x)) (ρ * x)) := by
  have hintervalTarget :
      costaGTBoundaryIntervalInterior ⊆ c.parameterChart.target := by
    intro x hx
    have hxI : x ∈ costaGTBoundaryInterval := interior_subset hx
    have hxball : x ∈ Metric.closedBall 0 (1 / 32 : ℝ) := by
      have hxabs : |x| ≤ 1 / 32 := abs_le.mpr (by
        simpa [costaGTBoundaryInterval] using hxI)
      simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using hxabs
    exact c.target_uniform_radius hxball
  have hbInterior : ContDiffOn ℝ 1
      (fun x => b (c.parameterChart.symm x)) costaGTBoundaryIntervalInterior :=
    hbChart.mono hintervalTarget
  exact costaGTScaledRobinBoundaryData_controls α hα ρ Z hρ hρle hZ
    (fun x => b (c.parameterChart.symm x)) hbInterior hbValue hbDerivative
    hbDerivativeHolder

end SteklovLean.Costa
