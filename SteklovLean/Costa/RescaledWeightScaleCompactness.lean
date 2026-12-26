module

public import SteklovLean.Costa.RescaledMovingHoleEquicontinuity
public import SteklovLean.Costa.RescaledWeightScaleBounds

@[expose] public section

/-! Compactness of actual Costa Hessians read at an observation scale
independent of the physical hole radius. The datum keeps the source, scales,
chart control, and actual moving-domain inclusion explicit. -/
noncomputable section
set_option maxHeartbeats 5000000

namespace SteklovLean.Costa

open Filter Topology
open scoped NNReal BoundedContinuousFunction

/-- Actual weighted sources on one fixed annulus, with explicit chart and
moving-domain hypotheses at the independent observation scale. -/
structure CostaWeightScaleHessianDatum
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ) (α : ℝ≥0) where
  ε : ℝ
  hε : 0 < ε
  scale : ℝ
  hscale : 0 < scale
  hscaleRadius : scale < costaArticleScaleRadius hHM
  hchart : scale * b ≤ costaArticleScaleRadius hHM
  u : CostaPhysicalHoleWeightedSource hHM ε hε α
  hu : ‖u‖ ≤ 1
  hinside : ∀ y : CostaRescaledAnnulus a b,
    omega + (scale / Real.pi) • y.val ∈ costaPhysicalHoleInteriorLift ε


/-- Vanishing observation scales and vanishing hole-to-scale ratios make the
explicit annular datum conditions valid on an eventual tail of any actual
normalized source sequence. -/
theorem costaWeightScaleHessian_actual_sequence_eventually_datum
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (ha : 0 < a) (hab : a ≤ b)
    (ε scale : ℕ → ℝ) (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (𝓝 0))
    (hratio : Tendsto (fun n => ε n / scale n) atTop (𝓝 0)) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      scale n < costaArticleScaleRadius hHM ∧
      scale n * b ≤ costaArticleScaleRadius hHM ∧
      ∀ y : CostaRescaledAnnulus a b,
        omega + (scale n / Real.pi) • y.val ∈ costaPhysicalHoleInteriorLift (ε n) := by
  have hb : 0 < b := lt_of_lt_of_le (by linarith) hab
  have hR : 0 < costaArticleScaleRadius hHM := costaArticleScaleRadius_pos hHM
  have hinside := costaPhysicalHoleInteriorLift_contains_weight_scale_annulus_eventually
    hHM a b ha hab ε scale hscalePos hscale hratio
  obtain ⟨Ninside, hNinside⟩ := (eventually_atTop.mp hinside)
  have hscaleNear : ∀ᶠ n in atTop,
      scale n < costaArticleScaleRadius hHM :=
    hscale.eventually (Iio_mem_nhds hR)
  obtain ⟨Nscale, hNscale⟩ := eventually_atTop.mp hscaleNear
  have hchartNear : ∀ᶠ n in atTop,
      scale n < costaArticleScaleRadius hHM / b :=
    hscale.eventually (Iio_mem_nhds (div_pos hR hb))
  obtain ⟨Nchart, hNchart⟩ := eventually_atTop.mp hchartNear
  refine ⟨max Ninside (max Nchart Nscale), fun n hn => ?_⟩
  have hninside : Ninside ≤ n := le_trans (le_max_left _ _) hn
  have hnchart : Nchart ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnscale : Nscale ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hchartStrict : scale n * b < costaArticleScaleRadius hHM := by
    calc
      scale n * b < (costaArticleScaleRadius hHM / b) * b :=
        mul_lt_mul_of_pos_right (hNchart n hnchart) hb
      _ = costaArticleScaleRadius hHM := by field_simp [ne_of_gt hb]
  refine ⟨hNscale n hnscale, le_of_lt hchartStrict, ?_⟩
  intro y
  exact hNinside n hninside y.val y.property.1 y.property.2


end SteklovLean.Costa
