module

public import SteklovLean.Costa.WeightedOpenLiftSource

@[expose] public section

noncomputable section
open scoped Topology NNReal
set_option maxHeartbeats 1200000

namespace SteklovLean.Costa

local instance costaPlanarHessianNormedAddCommGroup :
    NormedAddCommGroup (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := inferInstance
local instance costaPlanarHessianNormedSpace :
    NormedSpace ℝ (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := inferInstance

/-- Pull back the actual Hessian coordinate of a physical-hole weighted source
through a Lipschitz chart.  The source and target carriers are explicit: `u`
is the article's weighted source on `CostaPhysicalHoleCarrier ε`, while `q`
maps the compact chart carrier `X` into it.  If the article weight is bounded
below by `c` on the chart and every distinct chart pair lies in the local
quotient radius at its first point, then the pulled-back Hessian is Holder,
with a bound linear in the weighted source norm.  This is the weighted source
estimate only; identifying this field with the Hessian of the article's
inverted graph-height correction is a separate chain-rule obligation. -/
theorem costaWeightedSourceHessian_pullback_holderWith
    {X : Type*} [MetricSpace X] [CompactSpace X]
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : C(X, CostaPhysicalHoleCarrier ε)) (K : ℝ≥0)
    (hq : LipschitzWith K q) (c : ℝ) (hc : 0 < c)
    (hweight : ∀ x, c ≤ costaPhysicalHoleWeight hHM ε (q x))
    (hlocal : ∀ x y, x ≠ y →
      dist (q x) (q y) < costaPhysicalHoleWeight hHM ε (q x) / (8 * Real.pi)) :
    HolderWith (Real.toNNReal
      (‖u‖ / c ^ (1 + (α : ℝ)) * (K : ℝ) ^ (α : ℝ))) α
      (fun x => scaledLocalHolderToContinuous α
        (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 (q x)) := by
  let w := costaPhysicalHoleWeight hHM ε
  let H : C(CostaPhysicalHoleCarrier ε, ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) :=
    scaledLocalHolderToContinuous α w
      (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
  let Hq : C(X, ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := H.comp q
  let cpow : ℝ := c ^ (1 + (α : ℝ))
  have hcpow : 0 < cpow := by
    dsimp [cpow]
    positivity
  have hexp : 0 ≤ 1 + (α : ℝ) := by positivity
  have hquotnorm : ‖u.val.2.2.val.2‖ ≤ ‖u‖ := by
    have hsub : ‖u.val.2.2.val.2‖ ≤ ‖u.val.2.2‖ := by
      change ‖u.val.2.2.val.2‖ ≤ max ‖u.val.2.2.val.1‖ ‖u.val.2.2.val.2‖
      exact le_max_right _ _
    have houter : ‖u.val.2.2‖ ≤ ‖u‖ := by
      change ‖u.val.2.2‖ ≤ max ‖u.val.1‖ (max ‖u.val.2.1‖ ‖u.val.2.2‖)
      exact (le_max_right _ _).trans (le_max_right _ _)
    exact hsub.trans houter
  let Cval : ℝ := ‖u‖ / cpow * (K : ℝ) ^ (α : ℝ)
  have hCval : 0 ≤ Cval := by
    dsimp [Cval]
    positivity
  let C : ℝ≥0 := Real.toNNReal Cval
  have hCeq : (C : ℝ) = Cval := Real.coe_toNNReal _ hCval
  have hbound : ∀ x y, ‖Hq x - Hq y‖ ≤
      Cval * dist x y ^ (α : ℝ) := by
    intro x y
    change ‖H (q x) - H (q y)‖ ≤ Cval * dist x y ^ (α : ℝ)
    by_cases hxy : x = y
    · subst y
      simp
      positivity
    by_cases hqxy : q x = q y
    · rw [hqxy]
      simp
      positivity
    let P : LocalWeightedHolderPairs (CostaPhysicalHoleCarrier ε)
        (fun z => w z / (8 * Real.pi)) :=
      ⟨(q x, (q x, q y)), hqxy, by
        change dist (q x) (q x) < w (q x) / (8 * Real.pi)
        simp only [dist_self]
        exact div_pos (costaPhysicalHoleWeight_pos hHM ε hε (q x)) (by positivity),
       by
        change dist (q y) (q x) < w (q x) / (8 * Real.pi)
        rw [dist_comm]
        exact hlocal x y hxy⟩
    have hp := scaledLocalHolderSpace_pair_bound α w
      (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 P
    have hp' : w (q x) ^ (1 + (α : ℝ)) *
        ‖H (q x) - H (q y)‖ ≤ ‖u.val.2.2.val.2‖ *
          dist (q x) (q y) ^ (α : ℝ) := by
      simp only [P] at hp
      simpa only [H] using hp
    have hp'' : w (q x) ^ (1 + (α : ℝ)) *
        ‖H (q x) - H (q y)‖ ≤ ‖u‖ * dist (q x) (q y) ^ (α : ℝ) := by
      calc
        w (q x) ^ (1 + (α : ℝ)) * ‖H (q x) - H (q y)‖ ≤
            ‖u.val.2.2.val.2‖ * dist (q x) (q y) ^ (α : ℝ) := hp'
        _ ≤ ‖u‖ * dist (q x) (q y) ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right hquotnorm (Real.rpow_nonneg dist_nonneg _)
    have hpow : cpow ≤ w (q x) ^ (1 + (α : ℝ)) := by
      change c ^ (1 + (α : ℝ)) ≤ w (q x) ^ (1 + (α : ℝ))
      exact Real.rpow_le_rpow (le_of_lt hc) (hweight x) hexp
    have hraw : cpow * ‖H (q x) - H (q y)‖ ≤
        ‖u‖ * dist (q x) (q y) ^ (α : ℝ) :=
      (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans hp''
    have hraw' : ‖H (q x) - H (q y)‖ * cpow ≤
        ‖u‖ * dist (q x) (q y) ^ (α : ℝ) := by
      calc
        ‖H (q x) - H (q y)‖ * cpow =
            cpow * ‖H (q x) - H (q y)‖ := by ring
        _ ≤ _ := hraw
    have hratio' : ‖H (q x) - H (q y)‖ ≤
        (‖u‖ * dist (q x) (q y) ^ (α : ℝ)) / cpow :=
      (le_div_iff₀ hcpow).2 hraw'
    have hratio : ‖H (q x) - H (q y)‖ ≤
        (‖u‖ / cpow) * dist (q x) (q y) ^ (α : ℝ) := by
      convert hratio' using 1; ring
    have hdist : dist (q x) (q y) ≤ (K : ℝ) * dist x y :=
      hq.dist_le_mul x y
    have hdistpow := Real.rpow_le_rpow dist_nonneg hdist α.coe_nonneg
    calc
      ‖H (q x) - H (q y)‖ ≤
          (‖u‖ / cpow) * dist (q x) (q y) ^ (α : ℝ) := hratio
      _ ≤ (‖u‖ / cpow) * ((K : ℝ) * dist x y) ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_left hdistpow (by positivity)
      _ = Cval * dist x y ^ (α : ℝ) := by
        rw [Real.mul_rpow (by positivity) dist_nonneg]
        dsimp [Cval]
        ring
  have hbound' : ∀ x y, ‖Hq x - Hq y‖ ≤
      (C : ℝ) * dist x y ^ (α : ℝ) := by
    intro x y
    rw [hCeq]
    exact hbound x y
  have hHolder := compactHolderWith_of_dist_bound α C Hq (by
    intro x y
    rw [dist_eq_norm]
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg dist_nonneg _)] using
      hbound' x y)
  change HolderWith (Real.toNNReal
      (‖u‖ / c ^ (1 + (α : ℝ)) * (K : ℝ) ^ (α : ℝ))) α Hq
  simpa [C, Cval, cpow] using hHolder

end SteklovLean.Costa
