module

public import SteklovLean.Costa.ActualGTSourceNearBoundaryHolder
public import SteklovLean.Costa.ArticleWeightLipschitz

@[expose] public section

/-! Uniform control of the actual normalized GT solution by its article
source norm. The value at the chart center uses the exact physical boundary
weight, and the local derivative estimate propagates that bound across the
fixed half-square. -/

noncomputable section
set_option maxHeartbeats 3000000
namespace SteklovLean.Costa

open Set
open Metric
open scoped NNReal


/-- On the fixed GT half-square, the normalized solution is controlled by
the article's weighted value supremum alone. The physical chart has diameter
of order `epsilon`, and the actual Costa weight is uniformly Lipschitz, so
the ratio of the weight to its boundary value `epsilon` stays bounded by a
constant independent of the source and hole size. This is the value term
needed in the article's Step 1 estimate; it does not use the full `X` norm. -/
theorem costaActualGTWeightedSourceLocalSolution_sup_bound_by_weighted_value
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε ρ δ : ℝ)
    (hε : 0 < ε) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hρeq : ρ = 16 * δ) (hδsmall : δ ≤ 1 / 128)
    (hεscale : ε < costaArticleScaleRadius hHM)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (γ : ℝ → ℂ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hspeed : ‖deriv γ t₀‖ ≤ 2)
    (hgraphSlope : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
      ‖deriv c.graphFunction x‖ ≤ 1)
    (hclosed : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r ≤ c.graphFunction x)) :
    ∀ p ∈ costaGTOuterHalfSquare,
      ‖costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c p‖ ≤
        (1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM) : ℝ) *
          (12 * ρ / (16 * Real.pi))) * ‖u.val.1‖ := by
  let carrier := costaGTPhysicalArticleCarrierMap ε ρ δ hρ hδ hρeq hδsmall
    γ t₀ c hclosed
  let ψ := costaGTPhysicalArticleMap γ t₀ ε ρ c
  let f := localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
    u.val.1
  let A : ℝ := 12 * ε * ρ / Real.pi
  let H : ℝ := nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM)
  let C : ℝ := 1 + H * (12 * ρ / (16 * Real.pi))
  have hρle : ρ ≤ 1 / 8 := by
    rw [hρeq]
    nlinarith [hδsmall]
  have hzero : (0 : CostaGTPlane) ∈ costaGTOuterHalfSquare := by
    change (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) ∧
      (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) 0
    norm_num
  have hcenterWeight : costaPhysicalHoleWeight hHM ε (carrier 0) = ε := by
    simpa only [carrier] using costaGTPhysicalArticleCarrierMap_center_weight_eq
      hHM ε ρ δ hε hεscale hρ hδ hρeq hδsmall γ t₀ c hclosed
  have hcarrierLip : LipschitzOnWith (Real.toNNReal A) carrier
      costaGTOuterHalfSquare := by
    simpa [carrier, A] using costaGTPhysicalArticleCarrierMap_lipschitzOn_scaled
      ε ρ δ hε hρ hρle hδ hρeq hδsmall γ t₀ c hspeed hgraphSlope hclosed
  have hweightLip := costaPhysicalHoleWeight_lipschitzWith hHM ε
  have hAcoe : (Real.toNNReal A : ℝ) = A := by
    apply Real.coe_toNNReal
    dsimp [A]
    positivity
  have hCnonneg : 0 ≤ C := by
    dsimp [C, H]
    positivity
  intro p hp
  have hclosedPoint : ψ p ∈ costaPhysicalHoleClosedLift ε :=
    costaGTPhysicalArticleMap_mem_closedLift ε ρ δ hρ hδ hρeq hδsmall
      γ t₀ c hclosed p hp
  have hcarrierValue : (carrier p).val = costaTorusProjection (ψ p) := by
    simp only [carrier, costaGTPhysicalArticleCarrierMap, dite_eq_left hp, ψ]
  have hreading : costaPhysicalHoleClosedReading ε ⟨ψ p, hclosedPoint⟩ = carrier p := by
    apply Subtype.ext
    exact hcarrierValue.symm
  have hsolutionFormula :
      costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c p =
        ε⁻¹ * (costaPhysicalHoleWeight hHM ε (carrier p) * u.val.1 (carrier p)) := by
    change ε⁻¹ * openLiftReading (costaPhysicalHoleClosedLift ε)
      (costaPhysicalHoleClosedReading ε) f (ψ p) = _
    rw [openLiftReading_mem _ _ f ⟨ψ p, hclosedPoint⟩, hreading]
    simp [f, localWeightedHolderScalarMultiplier_apply]
  have hpDistance : dist p 0 ≤ 1 / 16 := by
    rcases hp with ⟨hx, hy⟩
    have hxabs : |p.1| ≤ 1 / 32 := abs_le.mpr hx
    have hyabs : |p.2| ≤ 1 / 32 :=
      abs_le.mpr ⟨hy.1, hy.2.trans (by norm_num)⟩
    have hpair : p = (p.1, 0) + (0, p.2) := by
      ext <;> simp
    rw [dist_eq_norm, sub_zero, hpair]
    calc
      ‖(p.1, 0) + (0, p.2)‖ ≤ ‖(p.1, 0)‖ + ‖(0, p.2)‖ := norm_add_le _ _
      _ = |p.1| + |p.2| := by simp [Real.norm_eq_abs]
      _ ≤ 1 / 32 + 1 / 32 := add_le_add hxabs hyabs
      _ = 1 / 16 := by norm_num
  have hcarrierDistance : dist (carrier p) (carrier 0) ≤ A * (1 / 16) := by
    have h := hcarrierLip.dist_le_mul p hp 0 hzero
    rw [hAcoe, dist_zero_right] at h
    have hpnorm : ‖p‖ ≤ 1 / 16 := by simpa [dist_eq_norm] using hpDistance
    exact h.trans (mul_le_mul_of_nonneg_left hpnorm (by positivity))
  have hweightDistance := hweightLip.dist_le_mul (carrier p) (carrier 0)
  have hweightUpper : costaPhysicalHoleWeight hHM ε (carrier p) ≤
      ε + H * (12 * ε * ρ / Real.pi) * (1 / 16) := by
    have hdiff : |costaPhysicalHoleWeight hHM ε (carrier p) - ε| ≤
        H * (12 * ε * ρ / Real.pi) * (1 / 16) := by
      have h := hweightDistance
      rw [Real.dist_eq, hcenterWeight] at h
      calc
        |costaPhysicalHoleWeight hHM ε (carrier p) - ε| ≤
            H * dist (carrier p) (carrier 0) := by simpa [H] using h
        _ ≤ H * (A * (1 / 16)) :=
          mul_le_mul_of_nonneg_left hcarrierDistance (by dsimp [H]; positivity)
        _ = H * (12 * ε * ρ / Real.pi) * (1 / 16) := by
          dsimp [A]
          ring
    have habs := le_abs_self
      (costaPhysicalHoleWeight hHM ε (carrier p) - ε)
    linarith
  have hratio : costaPhysicalHoleWeight hHM ε (carrier p) / ε ≤ C := by
    apply (div_le_iff₀ hε).2
    calc
      costaPhysicalHoleWeight hHM ε (carrier p) ≤
          ε + H * (12 * ε * ρ / Real.pi) * (1 / 16) := hweightUpper
      _ = C * ε := by
        dsimp [C]
        ring
  have hweightPos := costaPhysicalHoleWeight_pos hHM ε hε (carrier p)
  have hformulaNorm :
      ‖costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c p‖ =
        (costaPhysicalHoleWeight hHM ε (carrier p) / ε) * ‖u.val.1 (carrier p)‖ := by
    rw [hsolutionFormula, Real.norm_eq_abs, abs_mul, abs_inv,
      abs_of_pos hε, abs_mul, abs_of_pos hweightPos, Real.norm_eq_abs]
    ring
  rw [hformulaNorm]
  exact mul_le_mul hratio (u.val.1.norm_coe_le_norm (carrier p))
    (norm_nonneg _) hCnonneg

end SteklovLean.Costa
