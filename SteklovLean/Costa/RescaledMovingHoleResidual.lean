module

public import SteklovLean.Costa.BoundedWeightedHoleJacobi
public import SteklovLean.Costa.RescaledMovingHoleJacobi

@[expose] public section

/-! # The scaled Costa Jacobi residual is controlled by the weighted `Y` norm

The article's `Y` norm controls `ϑ |Ju|`. On the physical hole the actual
weight satisfies `ϑ ≥ ε`; the blow-up coefficient is `ε/π²`. These two facts
give a pointwise residual bound uniform in the hole size.
-/
noncomputable section
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Costa

open Filter InnerProductSpace Laplacian
open scoped Topology NNReal Laplacian

/-- The Jacobi right-hand side in the article's saddle blow-up equation, read
from the actual weighted target of the physical-hole Jacobi map. -/
def costaPhysicalHoleScaledJacobiResidual
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε) : ℝ :=
  ((ε / Real.pi) ^ 2 / ε) *
    costaWeightedHoleJacobiContinuousOperator hHM ε hε α u q

/-- The scaled residual on `Ω_ε` is bounded by `‖Ju‖_Y / π²`, independently
of ε and of the point. The only target estimate used is the actual weighted
supremum term `ϑ |Ju|` in the article's `Y` norm. -/
theorem costaPhysicalHoleScaledJacobiResidual_abs_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM)
    (hερ : ε < costaWeightedSourceValueHolderRadius hHM)
    (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε) :
    |costaPhysicalHoleScaledJacobiResidual hHM ε hε α u q| ≤
      ‖costaWeightedHoleJacobi hHM ε hε hερ α hα u‖ / Real.pi ^ 2 := by
  let T := costaWeightedHoleJacobi hHM ε hε hερ α hα u
  let w := costaPhysicalHoleWeight hHM ε q
  have hw : 0 < w := costaPhysicalHoleWeight_pos hHM ε hε q
  have hwε : ε ≤ w := costaPhysicalHoleWeight_lower_bound hHM ε hεscale q
  have hpoint := (costaPhysicalHoleHolderTarget_norm_iff hHM ε hε α T ‖T‖
    (norm_nonneg T)).1 le_rfl
  have hread : costaPhysicalHoleHolderTargetToContinuous hHM ε hε α T q =
      costaWeightedHoleJacobiContinuousOperator hHM ε hε α u q := by
    exact congrArg (fun f : C(CostaPhysicalHoleCarrier ε, ℝ) => f q)
      (costaWeightedHoleJacobi_read hHM ε hε hερ α hα u)
  have hvalue :
      ‖costaWeightedHoleJacobiContinuousOperator hHM ε hε α u q‖ ≤ ‖T‖ / w := by
    apply (le_div_iff₀ hw).2
    calc
      ‖costaWeightedHoleJacobiContinuousOperator hHM ε hε α u q‖ * w =
          w * ‖costaPhysicalHoleHolderTargetToContinuous hHM ε hε α T q‖ := by
            rw [← hread]
            ring
      _ ≤ ‖T‖ := hpoint.1 q
  have hcoef : 0 ≤ (ε / Real.pi) ^ 2 / ε := by positivity
  have hcoef_eq : (ε / Real.pi) ^ 2 / ε = ε / Real.pi ^ 2 := by
    field_simp [ne_of_gt hε, Real.pi_ne_zero]
  have hfrac : ε / w ≤ 1 := (div_le_one hw).2 hwε
  have hnormnonneg : 0 ≤ ‖T‖ / Real.pi ^ 2 :=
    div_nonneg (norm_nonneg T) (sq_nonneg Real.pi)
  calc
    |costaPhysicalHoleScaledJacobiResidual hHM ε hε α u q| =
        (ε / Real.pi) ^ 2 / ε *
          |costaWeightedHoleJacobiContinuousOperator hHM ε hε α u q| := by
            rw [costaPhysicalHoleScaledJacobiResidual, abs_mul, abs_of_nonneg hcoef]
    _ = ε / Real.pi ^ 2 *
          |costaWeightedHoleJacobiContinuousOperator hHM ε hε α u q| := by
            rw [hcoef_eq]
    _ ≤ ε / Real.pi ^ 2 * (‖T‖ / w) :=
      mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hvalue)
        (div_nonneg hε.le (sq_nonneg Real.pi))
    _ ≤ ‖T‖ / Real.pi ^ 2 := by
      calc
        ε / Real.pi ^ 2 * (‖T‖ / w) = ε / w * (‖T‖ / Real.pi ^ 2) := by
          field_simp [ne_of_gt hw, Real.pi_ne_zero]
        _ ≤ 1 * (‖T‖ / Real.pi ^ 2) :=
          mul_le_mul_of_nonneg_right hfrac hnormnonneg
        _ = ‖T‖ / Real.pi ^ 2 := one_mul _

/-- Jacobi residual for the same physical-hole source read at an independent
positive scale. -/
def costaPhysicalHoleWeightScaleJacobiResidual
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (scale : ℝ) (q : CostaPhysicalHoleCarrier ε) : ℝ :=
  ((scale / Real.pi) ^ 2 / scale) *
    costaWeightedHoleJacobiContinuousOperator hHM ε hε α u q

/-- On a region where the physical article weight dominates the observation
scale, the rescaled Jacobi residual is bounded by the actual weighted `Y`
norm, with the same universal factor `π⁻²` as in the article scale. -/
theorem costaPhysicalHoleWeightScaleJacobiResidual_abs_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaWeightedSourceValueHolderRadius hHM)
    (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (scale : ℝ) (hscale : 0 < scale) (q : CostaPhysicalHoleCarrier ε)
    (hscaleWeight : scale ≤ costaPhysicalHoleWeight hHM ε q) :
    |costaPhysicalHoleWeightScaleJacobiResidual hHM ε hε α u scale q| ≤
      ‖costaWeightedHoleJacobi hHM ε hε hερ α hα u‖ / Real.pi ^ 2 := by
  let T := costaWeightedHoleJacobi hHM ε hε hερ α hα u
  let w := costaPhysicalHoleWeight hHM ε q
  have hw : 0 < w := costaPhysicalHoleWeight_pos hHM ε hε q
  have hpoint := (costaPhysicalHoleHolderTarget_norm_iff hHM ε hε α T ‖T‖
    (norm_nonneg T)).1 le_rfl
  have hread : costaPhysicalHoleHolderTargetToContinuous hHM ε hε α T q =
      costaWeightedHoleJacobiContinuousOperator hHM ε hε α u q := by
    exact congrArg (fun f : C(CostaPhysicalHoleCarrier ε, ℝ) => f q)
      (costaWeightedHoleJacobi_read hHM ε hε hερ α hα u)
  have hvalue :
      ‖costaWeightedHoleJacobiContinuousOperator hHM ε hε α u q‖ ≤ ‖T‖ / w := by
    apply (le_div_iff₀ hw).2
    calc
      ‖costaWeightedHoleJacobiContinuousOperator hHM ε hε α u q‖ * w =
          w * ‖costaPhysicalHoleHolderTargetToContinuous hHM ε hε α T q‖ := by
            rw [← hread]
            ring
      _ ≤ ‖T‖ := hpoint.1 q
  have hcoef : 0 ≤ (scale / Real.pi) ^ 2 / scale := by positivity
  have hcoefEq : (scale / Real.pi) ^ 2 / scale = scale / Real.pi ^ 2 := by
    field_simp [ne_of_gt hscale, Real.pi_ne_zero]
  have hfrac : scale / w ≤ 1 := (div_le_one hw).2 hscaleWeight
  have hnormnonneg : 0 ≤ ‖T‖ / Real.pi ^ 2 :=
    div_nonneg (norm_nonneg T) (sq_nonneg Real.pi)
  calc
    |costaPhysicalHoleWeightScaleJacobiResidual hHM ε hε α u scale q| =
        (scale / Real.pi) ^ 2 / scale *
          |costaWeightedHoleJacobiContinuousOperator hHM ε hε α u q| := by
            rw [costaPhysicalHoleWeightScaleJacobiResidual, abs_mul, abs_of_nonneg hcoef]
    _ = scale / Real.pi ^ 2 *
          |costaWeightedHoleJacobiContinuousOperator hHM ε hε α u q| := by
            rw [hcoefEq]
    _ ≤ scale / Real.pi ^ 2 * (‖T‖ / w) :=
      mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hvalue)
        (div_nonneg hscale.le (sq_nonneg Real.pi))
    _ ≤ ‖T‖ / Real.pi ^ 2 := by
      calc
        scale / Real.pi ^ 2 * (‖T‖ / w) = scale / w * (‖T‖ / Real.pi ^ 2) := by
          field_simp [ne_of_gt hw, Real.pi_ne_zero]
        _ ≤ 1 * (‖T‖ / Real.pi ^ 2) :=
          mul_le_mul_of_nonneg_right hfrac hnormnonneg
        _ = ‖T‖ / Real.pi ^ 2 := one_mul _

/-- The independent-scale residual estimate with a general lower weight ratio.
If the actual Costa weight dominates `κ` times the observation scale, the
weighted `Y` norm controls the residual with the precise loss `κ⁻¹`. -/
theorem costaPhysicalHoleWeightScaleJacobiResidual_abs_le_of_ratio
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaWeightedSourceValueHolderRadius hHM)
    (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (scale κ : ℝ) (hscale : 0 < scale) (hκ : 0 < κ)
    (q : CostaPhysicalHoleCarrier ε)
    (hκscaleWeight : κ * scale ≤ costaPhysicalHoleWeight hHM ε q) :
    |costaPhysicalHoleWeightScaleJacobiResidual hHM ε hε α u scale q| ≤
      ‖costaWeightedHoleJacobi hHM ε hε hερ α hα u‖ /
        (κ * Real.pi ^ 2) := by
  let T := costaWeightedHoleJacobi hHM ε hε hερ α hα u
  let w := costaPhysicalHoleWeight hHM ε q
  have hw : 0 < w := costaPhysicalHoleWeight_pos hHM ε hε q
  have hpoint := (costaPhysicalHoleHolderTarget_norm_iff hHM ε hε α T ‖T‖
    (norm_nonneg T)).1 le_rfl
  have hread : costaPhysicalHoleHolderTargetToContinuous hHM ε hε α T q =
      costaWeightedHoleJacobiContinuousOperator hHM ε hε α u q := by
    exact congrArg (fun f : C(CostaPhysicalHoleCarrier ε, ℝ) => f q)
      (costaWeightedHoleJacobi_read hHM ε hε hερ α hα u)
  have hvalue :
      ‖costaWeightedHoleJacobiContinuousOperator hHM ε hε α u q‖ ≤ ‖T‖ / w := by
    apply (le_div_iff₀ hw).2
    calc
      ‖costaWeightedHoleJacobiContinuousOperator hHM ε hε α u q‖ * w =
          w * ‖costaPhysicalHoleHolderTargetToContinuous hHM ε hε α T q‖ := by
            rw [← hread]
            ring
      _ ≤ ‖T‖ := hpoint.1 q
  have hcoef : 0 ≤ (scale / Real.pi) ^ 2 / scale := by positivity
  have hcoefEq : (scale / Real.pi) ^ 2 / scale = scale / Real.pi ^ 2 := by
    field_simp [ne_of_gt hscale, Real.pi_ne_zero]
  have hratio : scale / w ≤ scale / (κ * scale) :=
    div_le_div_of_nonneg_left hscale.le (mul_pos hκ hscale) hκscaleWeight
  have hratio' : scale / (κ * scale) = κ⁻¹ := by
    field_simp [ne_of_gt hκ, ne_of_gt hscale]
  have hnormnonneg : 0 ≤ ‖T‖ / Real.pi ^ 2 :=
    div_nonneg (norm_nonneg T) (sq_nonneg Real.pi)
  calc
    |costaPhysicalHoleWeightScaleJacobiResidual hHM ε hε α u scale q| =
        (scale / Real.pi ^ 2) *
          |costaWeightedHoleJacobiContinuousOperator hHM ε hε α u q| := by
            rw [costaPhysicalHoleWeightScaleJacobiResidual, abs_mul,
              abs_of_nonneg hcoef, hcoefEq]
    _ ≤ (scale / Real.pi ^ 2) * (‖T‖ / w) :=
      mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hvalue)
        (div_nonneg hscale.le (sq_nonneg Real.pi))
    _ = (scale / w) * (‖T‖ / Real.pi ^ 2) := by
      field_simp [ne_of_gt hw, Real.pi_ne_zero]
    _ ≤ κ⁻¹ * (‖T‖ / Real.pi ^ 2) :=
      mul_le_mul_of_nonneg_right (by rw [← hratio']; exact hratio) hnormnonneg
    _ = ‖T‖ / (κ * Real.pi ^ 2) := by
      field_simp [ne_of_gt hκ, Real.pi_ne_zero]

/-- On any sequence of moving-hole points where the article weight dominates
the observation scale, vanishing actual weighted `Y` residuals give
vanishing residuals in that independent blow-up. -/
theorem costaPhysicalHoleWeightScaleJacobiResidual_tendsto_zero
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε scale : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hscale : ∀ n, 0 < scale n)
    (hερ : ∀ n, ε n < costaWeightedSourceValueHolderRadius hHM)
    (α : ℝ≥0) (hα : α ≤ 1)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (q : ∀ n, CostaPhysicalHoleCarrier (ε n))
    (hscaleWeight : ∀ n,
      scale n ≤ costaPhysicalHoleWeight hHM (ε n) (q n))
    (hY : Tendsto (fun n =>
      ‖costaWeightedHoleJacobi hHM (ε n) (hε n) (hερ n) α hα (u n)‖)
      atTop (𝓝 0)) :
    Tendsto (fun n => costaPhysicalHoleWeightScaleJacobiResidual hHM
      (ε n) (hε n) α (u n) (scale n) (q n)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hbound : ∀ n, ‖costaPhysicalHoleWeightScaleJacobiResidual hHM
      (ε n) (hε n) α (u n) (scale n) (q n)‖ ≤
        ‖costaWeightedHoleJacobi hHM (ε n) (hε n) (hερ n) α hα (u n)‖ /
          Real.pi ^ 2 := by
    intro n
    rw [Real.norm_eq_abs]
    exact costaPhysicalHoleWeightScaleJacobiResidual_abs_le hHM (ε n) (hε n)
      (hερ n) α hα (u n) (scale n) (hscale n) (q n) (hscaleWeight n)
  have hYpi : Tendsto (fun n =>
      ‖costaWeightedHoleJacobi hHM (ε n) (hε n) (hερ n) α hα (u n)‖ /
        Real.pi ^ 2) atTop (𝓝 0) := by
    simpa using hY.div_const (Real.pi ^ 2)
  exact squeeze_zero (fun n => norm_nonneg _) hbound hYpi

/-- Vanishing actual weighted `Y` residuals imply vanishing of an
independent-scale point residual under a uniform positive weight ratio. -/
theorem costaPhysicalHoleWeightScaleJacobiResidual_tendsto_zero_of_ratio
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε scale : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hscale : ∀ n, 0 < scale n)
    (hερ : ∀ n, ε n < costaWeightedSourceValueHolderRadius hHM)
    (α : ℝ≥0) (hα : α ≤ 1) (κ : ℝ) (hκ : 0 < κ)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (q : ∀ n, CostaPhysicalHoleCarrier (ε n))
    (hκscaleWeight : ∀ n,
      κ * scale n ≤ costaPhysicalHoleWeight hHM (ε n) (q n))
    (hY : Tendsto (fun n =>
      ‖costaWeightedHoleJacobi hHM (ε n) (hε n) (hερ n) α hα (u n)‖)
      atTop (𝓝 0)) :
    Tendsto (fun n => costaPhysicalHoleWeightScaleJacobiResidual hHM
      (ε n) (hε n) α (u n) (scale n) (q n)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hbound : ∀ n, ‖costaPhysicalHoleWeightScaleJacobiResidual hHM
      (ε n) (hε n) α (u n) (scale n) (q n)‖ ≤
        ‖costaWeightedHoleJacobi hHM (ε n) (hε n) (hερ n) α hα (u n)‖ /
          (κ * Real.pi ^ 2) := by
    intro n
    rw [Real.norm_eq_abs]
    exact costaPhysicalHoleWeightScaleJacobiResidual_abs_le_of_ratio
      hHM (ε n) (hε n) (hερ n) α hα (u n) (scale n) κ (hscale n) hκ
      (q n) (hκscaleWeight n)
  have hYratio : Tendsto (fun n =>
      ‖costaWeightedHoleJacobi hHM (ε n) (hε n) (hερ n) α hα (u n)‖ /
        (κ * Real.pi ^ 2)) atTop (𝓝 0) := by
    simpa using hY.div_const (κ * Real.pi ^ 2)
  exact squeeze_zero (fun n => norm_nonneg _) hbound hYratio

/-- In the contradiction sequence of the uniform estimate, the scaled Jacobi
residual tends to zero uniformly over arbitrary points of the moving carriers
as soon as the actual weighted `Y` norms tend to zero. -/
theorem costaPhysicalHoleScaledJacobiResidual_tendsto_zero
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n)
    (hεscale : ∀ n, ε n < costaArticleScaleRadius hHM)
    (hερ : ∀ n, ε n < costaWeightedSourceValueHolderRadius hHM)
    (α : ℝ≥0) (hα : α ≤ 1)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (q : ∀ n, CostaPhysicalHoleCarrier (ε n))
    (hY : Tendsto
      (fun n => ‖costaWeightedHoleJacobi hHM (ε n) (hε n) (hερ n) α hα (u n)‖)
      atTop (𝓝 0)) :
    Tendsto
      (fun n => costaPhysicalHoleScaledJacobiResidual hHM (ε n) (hε n) α (u n) (q n))
      atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hbound : ∀ n,
      ‖costaPhysicalHoleScaledJacobiResidual hHM (ε n) (hε n) α (u n) (q n)‖ ≤
        ‖costaWeightedHoleJacobi hHM (ε n) (hε n) (hερ n) α hα (u n)‖ / Real.pi ^ 2 := by
    intro n
    rw [Real.norm_eq_abs]
    exact costaPhysicalHoleScaledJacobiResidual_abs_le hHM (ε n) (hε n)
      (hεscale n) (hερ n) α hα (u n) (q n)
  have hYpi : Tendsto
      (fun n => ‖costaWeightedHoleJacobi hHM (ε n) (hε n) (hερ n) α hα (u n)‖ /
        Real.pi ^ 2) atTop (𝓝 0) := by
    simpa using hY.div_const (Real.pi ^ 2)
  exact squeeze_zero (fun n => norm_nonneg _) hbound hYpi

/-- The exact moving-hole Jacobi identity with its right-hand side expressed
as the weighted target residual controlled above. -/
theorem costaPhysicalHoleRescaledJacobiReadout_identity_with_residual
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (y : ℂ)
    (hy : omega + (ε / Real.pi) • y ∈ costaPhysicalHoleInteriorLift ε) :
    Δ (costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u) y +
      (ε / Real.pi) ^ 2 *
        costaCompactifiedPotentialCover (omega + (ε / Real.pi) • y) *
          costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u y =
      costaPhysicalHoleScaledJacobiResidual hHM ε hε α u
        (costaPhysicalHoleInteriorReading ε ⟨
          omega + (ε / Real.pi) • y, hy⟩) := by
  simpa [costaPhysicalHoleScaledJacobiResidual] using
    costaPhysicalHoleRescaledJacobiReadout_identity hHM ε hε α u y hy

end SteklovLean.Costa
