module

public import SteklovLean.Costa.ActualGTSourceCarrierHolder

@[expose] public section

/-! A smaller physical boundary ball is covered by the region on which the
flat oblique Schauder conclusion is available. -/

noncomputable section
namespace SteklovLean.Costa

open Set Metric
open scoped NNReal Topology ContDiff

/-- The smaller physical ball around an actual boundary-chart center lies in
the image of the inner GT half-square. The true scale is `epsilon * rho`; the
inverse-distance estimate improves outer-square coverage to the inner region. -/
theorem costaGTPhysicalArticleCarrierMap_contains_inner_boundary_ball
    (ε ρ δ : ℝ) (hε : 0 < ε) (hεle : ε ≤ 1)
    (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8) (hδ : 0 < δ)
    (hρeq : ρ = 16 * δ) (hδsmall : δ ≤ 1 / 128)
    (γ : ℝ → ℂ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (hchartSpeed : ‖deriv γ t₀‖ ≤ 2)
    (hgraphSlope : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
      ‖deriv c.graphFunction x‖ ≤ 1)
    (hclosed : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r ≤ c.graphFunction x)) :
    ∀ q : CostaPhysicalHoleCarrier ε,
      dist q.val (costaTorusProjection
        (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega
          (0 : CostaGTPlane))) <
          ε * ρ / (512 * Real.pi) →
      ∃ p ∈ costaGTInnerHalfSquare,
        costaGTPhysicalArticleCarrierMap ε ρ δ hρ hδ hρeq hδsmall
          γ t₀ c hclosed p = q := by
  let carrier := costaGTPhysicalArticleCarrierMap ε ρ δ hρ hδ hρeq hδsmall
    γ t₀ c hclosed
  have hzero : (0 : CostaGTPlane) ∈ costaGTOuterHalfSquare := by
    change (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) ∧
      (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) 0
    norm_num
  have hcenter : (carrier 0).val = costaTorusProjection
      (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega
        (0 : CostaGTPlane)) := by
    simp only [carrier, costaGTPhysicalArticleCarrierMap, dif_pos hzero]
    change costaTorusProjection (costaGTPhysicalArticleMap γ t₀ ε ρ c 0) = _
    rw [costaGTPhysicalArticleMap]
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add]
    rw [CostaBoundaryProjectionFlatteningChart.graph_value_center γ t₀ c]
    rfl
  intro q hq
  have houterRadius : ε * ρ / (512 * Real.pi) ≤
      ε * ρ / (128 * Real.pi) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    apply mul_le_mul_of_nonneg_left
    · nlinarith [Real.pi_pos]
    · positivity
  have hqOuter : dist q.val
      (costaTorusProjection
        (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega
          (0 : CostaGTPlane))) < ε * ρ / (128 * Real.pi) :=
    lt_of_lt_of_le hq houterRadius
  obtain ⟨p, hpOuter, hmap⟩ :=
    costaGTPhysicalArticleCarrierMap_contains_boundary_ball
      ε ρ δ hε hρ hρle hδ hρeq hδsmall γ t₀ c hspeed hgraphSlope hclosed q hqOuter
  have hanti := costaGTPhysicalArticleCarrierMap_antilipschitzOn
    ε ρ δ hε hεle hρ hρle hδ hρeq hδsmall γ t₀ c hspeed hchartSpeed
    hgraphSlope hclosed p hpOuter 0 hzero
  have hcarrierDist : dist (carrier p) (carrier 0) =
      dist q.val (costaTorusProjection
        (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega
          (0 : CostaGTPlane))) := by
    simpa only [carrier, hmap, Subtype.dist_eq, hcenter]
  have hpDist : dist p 0 < 1 / 128 := by
    calc
      dist p 0 ≤ (4 * Real.pi / (ε * ρ)) *
          dist (carrier p) (carrier 0) := by
        simpa only [carrier] using hanti
      _ < (4 * Real.pi / (ε * ρ)) * (ε * ρ / (512 * Real.pi)) := by
        rw [hcarrierDist]
        exact mul_lt_mul_of_pos_left hq (by positivity)
      _ = 1 / 128 := by
        field_simp [ne_of_gt hε, ne_of_gt hρ, Real.pi_ne_zero]
        ring
  have hpNorm : ‖p‖ < 1 / 128 := by
    simpa only [dist_eq_norm, sub_zero] using hpDist
  have hp1abs : |p.1| < 1 / 128 := by
    calc
      |p.1| = ‖p.1‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖p‖ := norm_fst_le p
      _ < 1 / 128 := hpNorm
  have hp2abs : |p.2| < 1 / 128 := by
    calc
      |p.2| = ‖p.2‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖p‖ := norm_snd_le p
      _ < 1 / 128 := hpNorm
  have hpInner : p ∈ costaGTInnerHalfSquare := by
    change p.1 ∈ Icc (-(1 / 64 : ℝ)) (1 / 64) ∧
      p.2 ∈ Icc (-(1 / 64 : ℝ)) 0
    change p.1 ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) ∧
      p.2 ∈ Icc (-(1 / 32 : ℝ)) 0 at hpOuter
    rcases hpOuter with ⟨_, hpOuterY⟩
    rcases hpOuterY with ⟨_, hpYupper⟩
    have hp1 := abs_le.mp (le_of_lt hp1abs)
    have hp2 := abs_le.mp (le_of_lt hp2abs)
    constructor
    · constructor <;> linarith
    · constructor
      · linarith
      · exact hpYupper
  exact ⟨p, hpInner, by simpa only [carrier] using hmap⟩

end SteklovLean.Costa
