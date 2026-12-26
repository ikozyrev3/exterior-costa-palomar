module

public import SteklovLean.Costa.WeightedRobinRegularity

@[expose] public section

/-! Exact scale adapters for the value and gradient traces on the genuine
moving physical boundary. The boundary itself is not replaced by a model
circle; convergence of these traces to the limiting circle is a separate compactness statement. -/
noncomputable section
set_option maxHeartbeats 2400000
namespace SteklovLean.Costa

open scoped Topology ContDiff Manifold NNReal

/-- The actual weighted source value divided by the hole scale, restricted
to the true physical boundary. -/
def costaPhysicalHoleRescaledBoundaryValue
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    C(CostaPhysicalHoleBoundary ε, ℝ) :=
  ε⁻¹ • costaWeightedSourceBoundaryValue hHM ε hε α u

/-- The actual boundary covector in the article's rescaled coordinate
`y = π (z - ω) / ε`. The affine coordinate change contributes exactly
`1 / π`; the covector is evaluated on the unchanged unit flat normal. -/
def costaPhysicalHoleRescaledBoundaryGradient
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    C(CostaPhysicalHoleBoundary ε, ℂ →L[ℝ] ℝ) :=
  (1 / Real.pi) • costaWeightedSourceBoundaryGradient hHM ε hε α u

lemma costaPhysicalHoleRescaledBoundaryValue_apply
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleBoundary ε) :
    costaPhysicalHoleRescaledBoundaryValue hHM ε hε α u q =
      u.val.1 (costaPhysicalBoundaryToHole ε q) := by
  let p := costaPhysicalBoundaryToHole ε q
  have hp : p.val ∈ frontier (costaPhysicalHoleDomain ε) := q.property
  have hw : costaPhysicalHoleWeight hHM ε p = ε :=
    costaPhysicalHoleWeight_on_frontier hHM ε hεscale p hp
  rw [costaPhysicalHoleRescaledBoundaryValue, ContinuousMap.smul_apply,
    costaWeightedSourceBoundaryValue]
  change ε⁻¹ *
      (costaPhysicalHoleWeight hHM ε p * u.val.1 p) = u.val.1 p
  rw [hw]
  field_simp [ne_of_gt hε]


lemma costaPhysicalHoleRescaledBoundaryGradient_norm_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    ‖costaPhysicalHoleRescaledBoundaryGradient hHM ε hε α u‖ ≤
      ‖u‖ / Real.pi := by
  apply (ContinuousMap.norm_le _ (div_nonneg (norm_nonneg u) Real.pi_pos.le)).mpr
  intro q
  rw [costaPhysicalHoleRescaledBoundaryGradient, ContinuousMap.smul_apply,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / Real.pi)]
  have hD : ‖costaWeightedSourceBoundaryGradient hHM ε hε α u q‖ ≤ ‖u‖ := by
    let p := costaPhysicalBoundaryToHole ε q
    have hcomponent : ‖u.val.2.1‖ ≤ ‖u‖ :=
      (le_max_left _ _).trans (le_max_right _ _)
    exact (u.val.2.1.norm_coe_le_norm p).trans hcomponent
  calc
    (1 / Real.pi) * ‖costaWeightedSourceBoundaryGradient hHM ε hε α u q‖ ≤
        (1 / Real.pi) * ‖u‖ :=
      mul_le_mul_of_nonneg_left hD (by positivity)
    _ = ‖u‖ / Real.pi := by ring

/-- The true moving-boundary Robin reading is exactly the article Robin
expression in the rescaled boundary value and gradient. This identity keeps
the actual Costa conormal scale and actual outward normal explicit. -/
lemma costaWeightedSourceBoundaryRobinReading_rescaled_formula
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleBoundary ε) :
    costaWeightedSourceBoundaryRobinReading hHM ε hε
        (hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)) α u q =
      Real.pi * costaBoundaryConormalScale hHM ε
        (hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)) q *
          costaPhysicalHoleRescaledBoundaryGradient hHM ε hε α u q
            (costaBoundaryFlatOutwardNormal ε q) +
        costaPhysicalHoleRescaledBoundaryValue hHM ε hε α u q := by
  rw [costaPhysicalHoleRescaledBoundaryValue,
    costaPhysicalHoleRescaledBoundaryGradient,
    ContinuousMap.smul_apply, ContinuousMap.smul_apply,
    costaWeightedSourceBoundaryRobinReading,
    costaWeightedSourceBoundaryMNormalReading,
    costaWeightedSourceBoundaryFlatNormalReading]
  change costaBoundaryConormalScale hHM ε
      (hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)) q *
        costaWeightedSourceBoundaryGradient hHM ε hε α u q
          (costaBoundaryFlatOutwardNormal ε q) +
      ε⁻¹ * costaWeightedSourceBoundaryValue hHM ε hε α u q =
    Real.pi * costaBoundaryConormalScale hHM ε
      (hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)) q *
        ((1 / Real.pi) • costaWeightedSourceBoundaryGradient hHM ε hε α u q)
          (costaBoundaryFlatOutwardNormal ε q) +
      ε⁻¹ * costaWeightedSourceBoundaryValue hHM ε hε α u q
  congr 1
  rw [smul_apply, smul_eq_mul]
  field_simp [Real.pi_ne_zero]

end SteklovLean.Costa
