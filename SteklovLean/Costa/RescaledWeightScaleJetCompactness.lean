module

public import SteklovLean.Costa.RescaledWeightScaleCompactness

@[expose] public section

/-! Compactness of the complete value-gradient-Hessian jet at an observation
scale independent of the physical hole radius. -/
noncomputable section
set_option maxHeartbeats 5000000

namespace SteklovLean.Costa

open Filter Topology
open scoped NNReal BoundedContinuousFunction

/-- A fixed positive margin used to keep short segments in a surrounding
annulus while staying away from the puncture. -/
def costaWeightScaleJetMargin (a : ℝ) : ℝ := a / 4

def costaWeightScaleJetInnerRadius (a : ℝ) : ℝ := a - costaWeightScaleJetMargin a

def costaWeightScaleJetOuterRadius (a b : ℝ) : ℝ := b + costaWeightScaleJetMargin a

/-- Value, full first derivative, and full second derivative in one finite
dimensional target, so their compactness extraction uses one subsequence. -/
abbrev CostaWeightScaleJet := ℝ × (CostaRescaledGradientCLM × CostaRescaledHessianCLM)

def costaWeightScaleJetEmbedAnnulus
    (a b : ℝ) (ha : 0 < a)
    (y : CostaRescaledAnnulus a b) :
    CostaRescaledAnnulus (costaWeightScaleJetInnerRadius a)
      (costaWeightScaleJetOuterRadius a b) := by
  have hmargin : 0 < costaWeightScaleJetMargin a := by
    dsimp [costaWeightScaleJetMargin]
    positivity
  refine ⟨y.val, ?_, ?_⟩
  · dsimp [costaWeightScaleJetInnerRadius]
    linarith [y.property.1, hmargin]
  · dsimp [costaWeightScaleJetOuterRadius]
    linarith [y.property.2, hmargin]

lemma costaWeightScaleReadout_contDiffAt_of_inside
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ) (α : ℝ≥0)
    (d : CostaWeightScaleHessianDatum hHM a b α) (y : ℂ)
    (hy : omega + (d.scale / Real.pi) • y ∈ costaPhysicalHoleInteriorLift d.ε) :
    ContDiffAt ℝ 2 (costaPhysicalHoleWeightScaleJacobiReadout
      hHM d.ε d.hε α d.u d.scale) y := by
  let S := costaPhysicalHoleInteriorLift d.ε
  let F := openLiftReading S (costaPhysicalHoleInteriorReading d.ε)
    (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM d.ε) d.u.val.1)
  let c : ℝ := d.scale / Real.pi
  let A : ℂ → ℂ := fun z => omega + c • z
  have hF : ContDiffOn ℝ 2 F S := by
    exact costaPhysicalHoleWeightedSource_contDiffOn hHM d.ε d.hε α d.u
  have hS : IsOpen S := costaPhysicalHoleInteriorLift_isOpen d.ε
  have hx : A y ∈ S := by simpa [A, c] using hy
  have hFAt : ContDiffAt ℝ 2 F (A y) :=
    (hF (A y) hx).contDiffAt (hS.mem_nhds hx)
  have hA : ContDiffAt ℝ 2 A y := by
    simpa [A] using contDiffAt_const.add
      ((c • ContinuousLinearMap.id ℝ ℂ).contDiff.contDiffAt)
  have hcomp : ContDiffAt ℝ 2 (fun z => F (A z)) y := hFAt.comp y hA
  have hread : costaPhysicalHoleWeightScaleJacobiReadout hHM d.ε d.hε α d.u d.scale =
      fun z => d.scale⁻¹ * F (A z) := by
    funext z
    rfl
  rw [hread]
  exact contDiffAt_const.mul hcomp

lemma costaWeightScaleJet_weight_ratio
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ) (ha : 0 < a)
    (d : CostaWeightScaleHessianDatum hHM
      (costaWeightScaleJetInnerRadius a) (costaWeightScaleJetOuterRadius a b) α)
    (y : ℂ)
    (hyAnn : costaWeightScaleJetInnerRadius a ≤ ‖y‖ ∧
      ‖y‖ ≤ costaWeightScaleJetOuterRadius a b)
    (hyInside : omega + (d.scale / Real.pi) • y ∈
      costaPhysicalHoleInteriorLift d.ε) :
    min 1 (costaWeightScaleJetInnerRadius a / 2) * d.scale ≤
      costaPhysicalHoleWeight hHM d.ε
        (costaPhysicalHoleInteriorReading d.ε ⟨
          omega + (d.scale / Real.pi) • y, hyInside⟩) := by
  let q := costaPhysicalHoleInteriorReading d.ε ⟨
    omega + (d.scale / Real.pi) • y, hyInside⟩
  have hlocal : d.scale * ‖y‖ ≤ costaArticleScaleRadius hHM := by
    calc
      d.scale * ‖y‖ ≤ d.scale * costaWeightScaleJetOuterRadius a b :=
        mul_le_mul_of_nonneg_left hyAnn.2 d.hscale.le
      _ ≤ costaArticleScaleRadius hHM := d.hchart
  have hweight := costaPhysicalHoleWeight_weightScale_lower_bound
    hHM d.ε q d.scale d.hscale y rfl hlocal
  have hinner : 0 < costaWeightScaleJetInnerRadius a := by
    dsimp [costaWeightScaleJetInnerRadius, costaWeightScaleJetMargin]
    nlinarith
  have hκpos : 0 < min 1 (costaWeightScaleJetInnerRadius a / 2) :=
    lt_min (by norm_num) (by positivity)
  have hκa : min 1 (costaWeightScaleJetInnerRadius a / 2) ≤
      costaWeightScaleJetInnerRadius a / 2 := min_le_right _ _
  have hrad : costaWeightScaleJetInnerRadius a / 2 ≤ ‖y‖ / 2 := by
    linarith [hyAnn.1]
  calc
    min 1 (costaWeightScaleJetInnerRadius a / 2) * d.scale ≤
        (costaWeightScaleJetInnerRadius a / 2) * d.scale :=
      mul_le_mul_of_nonneg_right hκa d.hscale.le
    _ ≤ (1 / 2 : ℝ) * d.scale * ‖y‖ := by nlinarith [d.hscale.le]
    _ ≤ costaPhysicalHoleWeight hHM d.ε q := hweight

lemma costaWeightScaleJet_hessian_norm_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ) (ha : 0 < a)
    (d : CostaWeightScaleHessianDatum hHM
      (costaWeightScaleJetInnerRadius a) (costaWeightScaleJetOuterRadius a b) α)
    (y : ℂ)
    (hyAnn : costaWeightScaleJetInnerRadius a ≤ ‖y‖ ∧
      ‖y‖ ≤ costaWeightScaleJetOuterRadius a b)
    (hyInside : omega + (d.scale / Real.pi) • y ∈
      costaPhysicalHoleInteriorLift d.ε) :
    ‖fderiv ℝ (fun t => fderiv ℝ
      (costaPhysicalHoleWeightScaleJacobiReadout hHM d.ε d.hε α d.u d.scale) t) y‖ ≤
      1 / (min 1 (costaWeightScaleJetInnerRadius a / 2) * Real.pi ^ 2) := by
  have hinner : 0 < costaWeightScaleJetInnerRadius a := by
    dsimp [costaWeightScaleJetInnerRadius, costaWeightScaleJetMargin]
    nlinarith
  have hκpos : 0 < min 1 (costaWeightScaleJetInnerRadius a / 2) :=
    lt_min (by norm_num) (by positivity)
  have hratio := costaWeightScaleJet_weight_ratio hHM a b ha d y hyAnn hyInside
  have hbound := costaPhysicalHoleWeightScaleJacobiReadout_second_fderiv_norm_le_of_weight_ratio
    hHM d.ε d.hε α d.u d.scale (min 1 (costaWeightScaleJetInnerRadius a / 2))
    d.hscale hκpos y hyInside hratio
  calc
    ‖fderiv ℝ (fun t => fderiv ℝ
        (costaPhysicalHoleWeightScaleJacobiReadout hHM d.ε d.hε α d.u d.scale) t) y‖ ≤
        ‖d.u‖ / (min 1 (costaWeightScaleJetInnerRadius a / 2) * Real.pi ^ 2) := hbound
    _ ≤ 1 / (min 1 (costaWeightScaleJetInnerRadius a / 2) * Real.pi ^ 2) :=
      div_le_div_of_nonneg_right d.hu (by positivity)

def costaWeightScaleJetValueField
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (α : ℝ≥0) (d : CostaWeightScaleHessianDatum hHM
      (costaWeightScaleJetInnerRadius a) (costaWeightScaleJetOuterRadius a b) α)
    (y : CostaRescaledAnnulus a b) : ℝ :=
  costaPhysicalHoleWeightScaleJacobiReadout hHM d.ε d.hε α d.u d.scale y.val

def costaWeightScaleJetGradientField
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (α : ℝ≥0) (d : CostaWeightScaleHessianDatum hHM
      (costaWeightScaleJetInnerRadius a) (costaWeightScaleJetOuterRadius a b) α)
    (y : CostaRescaledAnnulus a b) : CostaRescaledGradientCLM :=
  fderiv ℝ (costaPhysicalHoleWeightScaleJacobiReadout hHM d.ε d.hε α d.u d.scale) y.val

def costaWeightScaleJetHessianField
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (α : ℝ≥0) (d : CostaWeightScaleHessianDatum hHM
      (costaWeightScaleJetInnerRadius a) (costaWeightScaleJetOuterRadius a b) α)
    (y : CostaRescaledAnnulus a b) : CostaRescaledHessianCLM :=
  fderiv ℝ (fun t => fderiv ℝ
    (costaPhysicalHoleWeightScaleJacobiReadout hHM d.ε d.hε α d.u d.scale) t) y.val

def costaWeightScaleJetField
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (α : ℝ≥0)
    (d : CostaWeightScaleHessianDatum hHM
      (costaWeightScaleJetInnerRadius a) (costaWeightScaleJetOuterRadius a b) α)
    (y : CostaRescaledAnnulus a b) : CostaWeightScaleJet :=
  (costaWeightScaleJetValueField hHM a b α d y,
    (costaWeightScaleJetGradientField hHM a b α d y,
      costaWeightScaleJetHessianField hHM a b α d y))

lemma costaWeightScaleJet_point_bounds
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (α : ℝ≥0)
    (d : CostaWeightScaleHessianDatum hHM
      (costaWeightScaleJetInnerRadius a) (costaWeightScaleJetOuterRadius a b) α)
    (y : CostaRescaledAnnulus a b) :
    ‖costaWeightScaleJetValueField hHM a b α d y‖ ≤ (3 / 2 : ℝ) * b ∧
    ‖costaWeightScaleJetGradientField hHM a b α d y‖ ≤ 1 / Real.pi ∧
    ‖costaWeightScaleJetHessianField hHM a b α d y‖ ≤
      1 / (min 1 (costaWeightScaleJetInnerRadius a / 2) * Real.pi ^ 2) := by
  have hyInside : omega + (d.scale / Real.pi) • y.val ∈
      costaPhysicalHoleInteriorLift d.ε := by
    change omega + (d.scale / Real.pi) •
      (costaWeightScaleJetEmbedAnnulus a b ha y).val ∈ _
    exact d.hinside (costaWeightScaleJetEmbedAnnulus a b ha y)
  have hyAnn : costaWeightScaleJetInnerRadius a ≤ ‖y.val‖ ∧
      ‖y.val‖ ≤ costaWeightScaleJetOuterRadius a b := by
    constructor
    · dsimp [costaWeightScaleJetInnerRadius, costaWeightScaleJetMargin]
      linarith [y.property.1, ha]
    · dsimp [costaWeightScaleJetOuterRadius, costaWeightScaleJetMargin]
      linarith [y.property.2, ha]
  have hlocal : d.scale * ‖y.val‖ ≤ costaArticleScaleRadius hHM := by
    calc
      d.scale * ‖y.val‖ ≤ d.scale * b :=
        mul_le_mul_of_nonneg_left y.property.2 d.hscale.le
      _ ≤ d.scale * costaWeightScaleJetOuterRadius a b := by
        apply mul_le_mul_of_nonneg_left
        · have hmargin : 0 ≤ costaWeightScaleJetMargin a := by
            dsimp [costaWeightScaleJetMargin]
            linarith [ha]
          dsimp [costaWeightScaleJetOuterRadius]
          linarith
        · exact d.hscale.le
      _ ≤ costaArticleScaleRadius hHM := d.hchart
  have hvalue := costaPhysicalHoleWeightScaleJacobiReadout_norm_le_local
    hHM d.ε d.hε α d.u d.scale d.hscale y.val hyInside hlocal
  have hgradient := costaPhysicalHoleWeightScaleJacobiReadout_fderiv_norm_le
    hHM d.ε d.hε α d.u d.scale d.hscale y.val hyInside
  have hhessian := costaWeightScaleJet_hessian_norm_le hHM a b ha d y.val
    hyAnn hyInside
  have hb : 0 ≤ b := by linarith [ha, hab]
  refine ⟨?_, ?_, ?_⟩
  · calc
      ‖costaWeightScaleJetValueField hHM a b α d y‖ ≤
          (3 / 2 : ℝ) * ‖y.val‖ * ‖d.u‖ := by
            simpa [costaWeightScaleJetValueField] using hvalue
      _ ≤ ((3 / 2 : ℝ) * b) * ‖d.u‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg d.u)
            exact mul_le_mul_of_nonneg_left y.property.2 (by norm_num)
      _ ≤ ((3 / 2 : ℝ) * b) * 1 :=
            mul_le_mul_of_nonneg_left d.hu (by positivity)
      _ = (3 / 2 : ℝ) * b := by ring
  · calc
      ‖costaWeightScaleJetGradientField hHM a b α d y‖ ≤ ‖d.u‖ / Real.pi := by
        simpa [costaWeightScaleJetGradientField] using hgradient
      _ ≤ 1 / Real.pi := div_le_div_of_nonneg_right d.hu Real.pi_pos.le
  · simpa [costaWeightScaleJetHessianField] using hhessian

/-- The actual value, gradient, and full Hessian form an equicontinuous family
on a fixed annulus when the datum supplies the true moving-domain inclusion on
a small surrounding annulus. -/
theorem costaWeightScaleJet_fields_equicontinuous_on_annulus
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (α : ℝ≥0) (hα : 0 < (α : ℝ)) :
    Equicontinuous (fun (d : CostaWeightScaleHessianDatum hHM
        (costaWeightScaleJetInnerRadius a) (costaWeightScaleJetOuterRadius a b) α) =>
      fun y : CostaRescaledAnnulus a b => costaWeightScaleJetField hHM a b α d y) := by
  let r : ℝ := costaWeightScaleJetMargin a
  let a' : ℝ := costaWeightScaleJetInnerRadius a
  let b' : ℝ := costaWeightScaleJetOuterRadius a b
  let κ : ℝ := min 1 (a' / 2)
  let C : ℝ := 1 / (κ * Real.pi ^ 2)
  let Mv : ℝ := (3 / 2 : ℝ) * b
  let Mg : ℝ := 1 / Real.pi
  let δ : ℝ := min r (κ / 8)
  have hr : 0 < r := by dsimp [r, costaWeightScaleJetMargin]; linarith [ha]
  have ha' : 0 < a' := by
    dsimp [a', costaWeightScaleJetInnerRadius, costaWeightScaleJetMargin]
    nlinarith
  have hκ : 0 < κ := by
    dsimp [κ]
    exact lt_min (by norm_num) (by positivity)
  have hκle : κ ≤ 1 := min_le_left _ _
  have hδ : 0 < δ := by dsimp [δ]; exact lt_min hr (by positivity)
  have hC : 0 < C := by dsimp [C]; positivity
  have hb : 0 ≤ b := by linarith [ha, hab]
  have hMv : 0 ≤ Mv := by dsimp [Mv]; positivity
  have hMg : 0 ≤ Mg := by dsimp [Mg]; positivity
  have hpow : Tendsto (fun d : ℝ => ((d / κ) / Real.pi) ^ (α : ℝ))
      (𝓝 0) (𝓝 0) := by
    have hcont := Real.continuousAt_rpow_of_pos (0, (α : ℝ)) hα
    have harg : ContinuousAt (fun d : ℝ => ((d / κ) / Real.pi, (α : ℝ))) 0 :=
      ((continuousAt_id.div_const κ).div_const Real.pi).prodMk continuousAt_const
    have htarg : Tendsto (fun d : ℝ => ((d / κ) / Real.pi, (α : ℝ)))
        (𝓝 0) (𝓝 (0, (α : ℝ))) := by simpa using harg.tendsto
    have ht := hcont.tendsto.comp htarg
    change Tendsto (fun d : ℝ => ((d / κ) / Real.pi) ^ (α : ℝ))
      (𝓝 0) (𝓝 ((0 : ℝ) ^ (α : ℝ))) at ht
    rw [Real.zero_rpow (ne_of_gt hα)] at ht
    exact ht
  have hnear : (fun d : ℝ =>
      if d < δ then (Mg + C) * d + C * ((d / κ) / Real.pi) ^ (α : ℝ)
      else 2 * (Mv + Mg + C)) =ᶠ[𝓝 0]
      fun d => (Mg + C) * d + C * ((d / κ) / Real.pi) ^ (α : ℝ) := by
    filter_upwards [Iio_mem_nhds hδ] with d hd
    change d < δ at hd
    simp [hd]
  let modulus : ℝ → ℝ := fun d =>
    if d < δ then (Mg + C) * d + C * ((d / κ) / Real.pi) ^ (α : ℝ)
    else 2 * (Mv + Mg + C)
  have hmod : Tendsto modulus (𝓝 0) (𝓝 0) := by
    apply Tendsto.congr' hnear.symm
    have hlinear : Tendsto (fun d : ℝ => (Mg + C) * d) (𝓝 0) (𝓝 0) := by
      have hconst : Tendsto (fun _ : ℝ => Mg + C) (𝓝 0) (𝓝 (Mg + C)) :=
        tendsto_const_nhds
      simpa using hconst.mul tendsto_id
    simpa using hlinear.add (tendsto_const_nhds.mul hpow)
  refine Metric.equicontinuous_of_continuity_modulus modulus hmod
    (fun d y => costaWeightScaleJetField hHM a b α d y) ?_
  intro y z d
  have hyExpanded := costaWeightScaleJetEmbedAnnulus a b ha y
  have hzExpanded := costaWeightScaleJetEmbedAnnulus a b ha z
  have hyInside : omega + (d.scale / Real.pi) • y.val ∈
      costaPhysicalHoleInteriorLift d.ε := by
    change omega + (d.scale / Real.pi) •
      (costaWeightScaleJetEmbedAnnulus a b ha y).val ∈ _
    exact d.hinside (costaWeightScaleJetEmbedAnnulus a b ha y)
  have hzInside : omega + (d.scale / Real.pi) • z.val ∈
      costaPhysicalHoleInteriorLift d.ε := by
    change omega + (d.scale / Real.pi) •
      (costaWeightScaleJetEmbedAnnulus a b ha z).val ∈ _
    exact d.hinside (costaWeightScaleJetEmbedAnnulus a b ha z)
  have hdistNorm : ‖y.val - z.val‖ = dist y z := by
    calc
      ‖y.val-z.val‖ = dist y.val z.val := by rw [dist_eq_norm]
      _ = dist y z := rfl
  by_cases hclose : dist y z < δ
  · have hcloseR : dist y z < r := by
      dsimp [δ] at hclose
      exact hclose.trans_le (min_le_left _ _)
    have hcloseκ : dist y z < κ / 8 := by
      dsimp [δ] at hclose
      exact hclose.trans_le (min_le_right _ _)
    let s : Set ℂ := Metric.ball y.val r
    have hyin : y.val ∈ s := by simp [s, Metric.mem_ball, hr]
    have hzin : z.val ∈ s := by
      change dist z.val y.val < r
      rw [dist_comm]
      exact hcloseR
    have hsegment : Convex ℝ s := convex_ball y.val r
    have hring (x : ℂ) (hx : x ∈ s) : a' ≤ ‖x‖ ∧
        ‖x‖ ≤ costaWeightScaleJetOuterRadius a b := by
      have hxball : dist x y.val < r := by simpa [s, Metric.mem_ball] using hx
      have hnormDiff : ‖x-y.val‖ < r := by
        rw [← dist_eq_norm]
        exact hxball
      have hnormDiff' : ‖x-y.val‖ < a / 4 := by
        simpa [r, costaWeightScaleJetMargin] using hnormDiff
      have hnormSymm : ‖y.val-x‖ = ‖x-y.val‖ := norm_sub_rev y.val x
      have htriangle : ‖y.val‖ ≤ ‖x‖ + ‖x-y.val‖ := by
        calc
          ‖y.val‖ = ‖(y.val-x)+x‖ := by congr 1 <;> abel
          _ ≤ ‖y.val-x‖ + ‖x‖ := norm_add_le _ _
          _ = ‖x‖ + ‖y.val-x‖ := by ac_rfl
          _ = ‖x‖ + ‖x-y.val‖ := by rw [hnormSymm]
      have htriangle' : ‖x‖ ≤ ‖x-y.val‖ + ‖y.val‖ := by
        calc
          ‖x‖ = ‖(x-y.val)+y.val‖ := by congr 1 <;> abel
          _ ≤ ‖x-y.val‖ + ‖y.val‖ := norm_add_le _ _
      constructor
      · dsimp [a', costaWeightScaleJetInnerRadius, costaWeightScaleJetMargin, r]
        linarith [y.property.1, htriangle, hnormDiff']
      · dsimp [costaWeightScaleJetOuterRadius, costaWeightScaleJetMargin, r]
        linarith [y.property.2, htriangle', hnormDiff']
    have hmove (x : ℂ) (hx : x ∈ s) :
        omega + (d.scale / Real.pi) • x ∈ costaPhysicalHoleInteriorLift d.ε :=
      d.hinside ⟨x, (hring x hx).1, (hring x hx).2⟩
    let f : ℂ → ℝ :=
      costaPhysicalHoleWeightScaleJacobiReadout hHM d.ε d.hε α d.u d.scale
    let g : ℂ → CostaRescaledGradientCLM := fun x => fderiv ℝ f x
    have hC2 (x : ℂ) (hx : x ∈ s) : ContDiffAt ℝ 2 f x := by
      have hxmove := hmove x hx
      simpa [f] using costaWeightScaleReadout_contDiffAt_of_inside hHM a' b' α d x hxmove
    have hderivF (x : ℂ) (hx : x ∈ s) : DifferentiableAt ℝ f x :=
      (hC2 x hx).differentiableAt (by norm_num)
    have hboundF (x : ℂ) (hx : x ∈ s) : ‖fderiv ℝ f x‖ ≤ Mg := by
      have hgrad := costaPhysicalHoleWeightScaleJacobiReadout_fderiv_norm_le
        hHM d.ε d.hε α d.u d.scale d.hscale x (hmove x hx)
      calc
        ‖fderiv ℝ f x‖ ≤ ‖d.u‖ / Real.pi := by simpa [f] using hgrad
        _ ≤ Mg := by
          dsimp [Mg]
          exact div_le_div_of_nonneg_right d.hu Real.pi_pos.le
    have hderivG (x : ℂ) (hx : x ∈ s) : DifferentiableAt ℝ g x := by
      have hC1 : ContDiffAt ℝ 1 g x := by
        dsimp [g, f]
        exact (hC2 x hx).fderiv_right (by norm_num)
      exact hC1.differentiableAt (by norm_num)
    have hboundG (x : ℂ) (hx : x ∈ s) : ‖fderiv ℝ g x‖ ≤ C := by
      have hxann : a' ≤ ‖x‖ ∧
          ‖x‖ ≤ costaWeightScaleJetOuterRadius a b := hring x hx
      have hsecond := costaWeightScaleJet_hessian_norm_le hHM a b ha d x hxann (hmove x hx)
      simpa [g, f, costaWeightScaleJetHessianField, C, κ, a'] using hsecond
    have hmvF := hsegment.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => hderivF x hx) (fun x hx => hboundF x hx) hyin hzin
    have hmvG := hsegment.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => hderivG x hx) (fun x hx => hboundG x hx) hyin hzin
    have hpowNonneg : 0 ≤ ((dist y z / κ) / Real.pi) ^ (α : ℝ) :=
      Real.rpow_nonneg
        (div_nonneg (div_nonneg dist_nonneg hκ.le) Real.pi_pos.le) _
    have hvalueDist : dist (costaWeightScaleJetValueField hHM a b α d y)
        (costaWeightScaleJetValueField hHM a b α d z) ≤
        (Mg + C) * dist y z + C * ((dist y z / κ) / Real.pi) ^ (α : ℝ) := by
      change dist (f y.val) (f z.val) ≤ _
      rw [dist_eq_norm]
      calc
        ‖f y.val - f z.val‖ = ‖f z.val-f y.val‖ := by rw [norm_sub_rev]
        _ ≤ Mg * ‖z.val-y.val‖ := hmvF
        _ = Mg * dist y z := by rw [norm_sub_rev, hdistNorm]
        _ ≤ (Mg + C) * dist y z := by
          exact mul_le_mul_of_nonneg_right (by linarith [hC]) dist_nonneg
        _ ≤ (Mg + C) * dist y z + C * ((dist y z / κ) / Real.pi) ^ (α : ℝ) :=
          le_add_of_nonneg_right (mul_nonneg hC.le hpowNonneg)
    have hgradDist : dist (costaWeightScaleJetGradientField hHM a b α d y)
        (costaWeightScaleJetGradientField hHM a b α d z) ≤
        (Mg + C) * dist y z + C * ((dist y z / κ) / Real.pi) ^ (α : ℝ) := by
      change dist (g y.val) (g z.val) ≤ _
      rw [dist_eq_norm]
      have hmv' : ‖g z.val - g y.val‖ ≤ C * ‖z.val-y.val‖ := by simpa using hmvG
      calc
        ‖g y.val-g z.val‖ = ‖g z.val-g y.val‖ := by rw [norm_sub_rev]
        _ ≤ C * ‖z.val-y.val‖ := hmv'
        _ = C * dist y z := by rw [norm_sub_rev, hdistNorm]
        _ ≤ (Mg + C) * dist y z := by
          exact mul_le_mul_of_nonneg_right (by linarith [hMg]) dist_nonneg
        _ ≤ (Mg + C) * dist y z + C * ((dist y z / κ) / Real.pi) ^ (α : ℝ) :=
          le_add_of_nonneg_right (mul_nonneg hC.le hpowNonneg)
    have hyAnn : costaWeightScaleJetInnerRadius a ≤ ‖y.val‖ ∧
        ‖y.val‖ ≤ costaWeightScaleJetOuterRadius a b := by
      constructor
      · dsimp [costaWeightScaleJetInnerRadius, costaWeightScaleJetMargin]
        linarith [y.property.1, ha]
      · dsimp [costaWeightScaleJetOuterRadius, costaWeightScaleJetMargin]
        linarith [y.property.2, ha]
    have hratio := costaWeightScaleJet_weight_ratio hHM a b ha d y.val hyAnn hyInside
    have hholder := costaPhysicalHoleWeightScaleJacobiReadout_hessian_holder_close_of_weight_ratio
      hHM d.ε d.hε α d.u d.scale κ d.hscale d.hscaleRadius hκ hκle
      y.val z.val hyInside hzInside hratio (by
        rw [hdistNorm]
        exact hcloseκ)
    have hhessDist : dist (costaWeightScaleJetHessianField hHM a b α d y)
        (costaWeightScaleJetHessianField hHM a b α d z) ≤
        C * ((dist y z / κ) / Real.pi) ^ (α : ℝ) := by
      calc
        dist (costaWeightScaleJetHessianField hHM a b α d y)
            (costaWeightScaleJetHessianField hHM a b α d z) =
          ‖costaWeightScaleJetHessianField hHM a b α d y -
            costaWeightScaleJetHessianField hHM a b α d z‖ :=
              dist_eq_norm (costaWeightScaleJetHessianField hHM a b α d y)
                (costaWeightScaleJetHessianField hHM a b α d z)
        _ ≤
          (‖d.u‖ / (κ * Real.pi ^ 2)) * ((‖y.val-z.val‖ / κ) / Real.pi) ^
            (α : ℝ) := by simpa [costaWeightScaleJetHessianField] using hholder
        _ ≤ C * ((dist y z / κ) / Real.pi) ^ (α : ℝ) := by
          rw [hdistNorm]
          apply mul_le_mul_of_nonneg_right
          · dsimp [C]
            exact div_le_div_of_nonneg_right d.hu (by positivity)
          · exact Real.rpow_nonneg
              (div_nonneg (div_nonneg dist_nonneg hκ.le) Real.pi_pos.le) _
    have hmodEq : modulus (dist y z) =
        (Mg + C) * dist y z + C * ((dist y z / κ) / Real.pi) ^ (α : ℝ) := by
      dsimp [modulus]
      rw [if_pos hclose]
    change max (dist (costaWeightScaleJetValueField hHM a b α d y)
          (costaWeightScaleJetValueField hHM a b α d z))
        (max (dist (costaWeightScaleJetGradientField hHM a b α d y)
          (costaWeightScaleJetGradientField hHM a b α d z))
          (dist (costaWeightScaleJetHessianField hHM a b α d y)
            (costaWeightScaleJetHessianField hHM a b α d z))) ≤ modulus (dist y z)
    rw [hmodEq]
    exact max_le_iff.mpr ⟨hvalueDist, max_le_iff.mpr ⟨hgradDist, by
      nlinarith [hhessDist,
        mul_nonneg (add_nonneg hMg hC.le) (dist_nonneg : 0 ≤ dist y z)]⟩⟩
  · have hboundsY := costaWeightScaleJet_point_bounds hHM a b ha hab α d y
    have hboundsZ := costaWeightScaleJet_point_bounds hHM a b ha hab α d z
    have hvalueDist : dist (costaWeightScaleJetValueField hHM a b α d y)
        (costaWeightScaleJetValueField hHM a b α d z) ≤ 2 * (Mv + Mg + C) := by
      calc
        dist _ _ ≤ ‖costaWeightScaleJetValueField hHM a b α d y‖ +
            ‖costaWeightScaleJetValueField hHM a b α d z‖ := by
          calc
            dist _ _ = ‖costaWeightScaleJetValueField hHM a b α d y -
                costaWeightScaleJetValueField hHM a b α d z‖ := dist_eq_norm _ _
            _ ≤ _ := norm_sub_le _ _
        _ ≤ Mv + Mv := by simpa [Mv] using add_le_add hboundsY.1 hboundsZ.1
        _ ≤ 2 * (Mv + Mg + C) := by nlinarith [hMg, hC.le]
    have hgradDist : dist (costaWeightScaleJetGradientField hHM a b α d y)
        (costaWeightScaleJetGradientField hHM a b α d z) ≤ 2 * (Mv + Mg + C) := by
      calc
        dist _ _ ≤ ‖costaWeightScaleJetGradientField hHM a b α d y‖ +
            ‖costaWeightScaleJetGradientField hHM a b α d z‖ := by
          calc
            dist _ _ = ‖costaWeightScaleJetGradientField hHM a b α d y -
                costaWeightScaleJetGradientField hHM a b α d z‖ := dist_eq_norm _ _
            _ ≤ _ := norm_sub_le _ _
        _ ≤ Mg + Mg := by simpa [Mg] using add_le_add hboundsY.2.1 hboundsZ.2.1
        _ ≤ 2 * (Mv + Mg + C) := by nlinarith [hMv, hC.le]
    have hhessDist : dist (costaWeightScaleJetHessianField hHM a b α d y)
        (costaWeightScaleJetHessianField hHM a b α d z) ≤ 2 * (Mv + Mg + C) := by
      calc
        dist _ _ ≤ ‖costaWeightScaleJetHessianField hHM a b α d y‖ +
            ‖costaWeightScaleJetHessianField hHM a b α d z‖ := by
          calc
            dist _ _ = ‖costaWeightScaleJetHessianField hHM a b α d y -
                costaWeightScaleJetHessianField hHM a b α d z‖ :=
              dist_eq_norm (costaWeightScaleJetHessianField hHM a b α d y)
                (costaWeightScaleJetHessianField hHM a b α d z)
            _ ≤ _ := norm_sub_le
              (costaWeightScaleJetHessianField hHM a b α d y)
              (costaWeightScaleJetHessianField hHM a b α d z)
        _ ≤ C + C := by
          simpa [C, κ, a'] using add_le_add hboundsY.2.2 hboundsZ.2.2
        _ ≤ 2 * (Mv + Mg + C) := by nlinarith [hMv, hMg]
    have hmodEq : modulus (dist y z) = 2 * (Mv + Mg + C) := by
      dsimp [modulus]
      rw [if_neg hclose]
    change max (dist (costaWeightScaleJetValueField hHM a b α d y)
          (costaWeightScaleJetValueField hHM a b α d z))
        (max (dist (costaWeightScaleJetGradientField hHM a b α d y)
          (costaWeightScaleJetGradientField hHM a b α d z))
          (dist (costaWeightScaleJetHessianField hHM a b α d y)
            (costaWeightScaleJetHessianField hHM a b α d z))) ≤ modulus (dist y z)
    rw [hmodEq]
    exact max_le_iff.mpr ⟨hvalueDist, max_le_iff.mpr ⟨hgradDist, hhessDist⟩⟩

/-- Arzelà–Ascoli compactness for the full value-gradient-Hessian jet on one
fixed annulus, using source datums that certify the actual moving domain on a
surrounding annulus. -/
theorem costaWeightScaleJet_field_closure_compact_on_annulus
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (α : ℝ≥0) (hα : 0 < (α : ℝ)) :
    ∃ B : CostaWeightScaleHessianDatum hHM
        (costaWeightScaleJetInnerRadius a) (costaWeightScaleJetOuterRadius a b) α →
        CostaRescaledAnnulus a b →ᵇ CostaWeightScaleJet,
      (∀ d y, B d y = costaWeightScaleJetField hHM a b α d y) ∧
      IsCompact (closure (Set.range B)) := by
  have hEquicont := costaWeightScaleJet_fields_equicontinuous_on_annulus
    hHM a b ha hab α hα
  have hclosed : IsClosed {y : ℂ | a ≤ ‖y‖ ∧ ‖y‖ ≤ b} :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hball : IsCompact (Metric.closedBall (0 : ℂ) b) := isCompact_closedBall _ _
  have hsubset : {y : ℂ | a ≤ ‖y‖ ∧ ‖y‖ ≤ b} ⊆ Metric.closedBall 0 b := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hy.2
  have hcompact := hball.of_isClosed_subset hclosed hsubset
  letI : CompactSpace (CostaRescaledAnnulus a b) :=
    isCompact_iff_compactSpace.mp hcompact
  have hcontinuous (d : CostaWeightScaleHessianDatum hHM
      (costaWeightScaleJetInnerRadius a) (costaWeightScaleJetOuterRadius a b) α) :
      Continuous (fun y : CostaRescaledAnnulus a b =>
        costaWeightScaleJetField hHM a b α d y) := by
    have hsingle : Equicontinuous (fun _ : Unit =>
        fun y : CostaRescaledAnnulus a b => costaWeightScaleJetField hHM a b α d y) :=
      hEquicont.comp (fun _ : Unit => d)
    exact (equicontinuous_unique).mp hsingle
  let toBCF (d : CostaWeightScaleHessianDatum hHM
      (costaWeightScaleJetInnerRadius a) (costaWeightScaleJetOuterRadius a b) α) :
      CostaRescaledAnnulus a b →ᵇ CostaWeightScaleJet :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun y => costaWeightScaleJetField hHM a b α d y, hcontinuous d⟩
  let A : Set (CostaRescaledAnnulus a b →ᵇ CostaWeightScaleJet) := Set.range toBCF
  have hAequicont : Equicontinuous ((↑) : A → CostaRescaledAnnulus a b →
      CostaWeightScaleJet) := by
    have hBCFequicont : Equicontinuous (fun d y => toBCF d y) := by
      simpa [toBCF] using hEquicont
    let preimage : A → CostaWeightScaleHessianDatum hHM
        (costaWeightScaleJetInnerRadius a) (costaWeightScaleJetOuterRadius a b) α := fun f =>
      Classical.choose (Set.mem_range.mp f.property)
    have hpreimage (f : A) : toBCF (preimage f) = f.val :=
      Classical.choose_spec (Set.mem_range.mp f.property)
    have hAequicont' : Equicontinuous (fun f : A =>
        fun y => toBCF (preimage f) y) := hBCFequicont.comp preimage
    have heq : (fun f : A => fun y => toBCF (preimage f) y) =
        fun f y => f.val y := by
      funext f y
      exact congrArg (fun g : CostaRescaledAnnulus a b →ᵇ CostaWeightScaleJet => g y)
        (hpreimage f)
    rw [← heq]
    exact hAequicont'
  let κ : ℝ := min 1 (costaWeightScaleJetInnerRadius a / 2)
  let C : ℝ := 1 / (κ * Real.pi ^ 2)
  let Mv : ℝ := (3 / 2 : ℝ) * b
  let Mg : ℝ := 1 / Real.pi
  let M : ℝ := Mv + Mg + C
  have hκ : 0 < κ := by
    dsimp [κ]
    have ha' : 0 < costaWeightScaleJetInnerRadius a := by
      dsimp [costaWeightScaleJetInnerRadius, costaWeightScaleJetMargin]
      nlinarith
    exact lt_min (by norm_num) (by positivity)
  have hC : 0 < C := by dsimp [C]; positivity
  have hb : 0 ≤ b := by linarith [ha, hab]
  have hMv : 0 ≤ Mv := by dsimp [Mv]; positivity
  have hMg : 0 ≤ Mg := by dsimp [Mg]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hrange : ∀ (f : CostaRescaledAnnulus a b →ᵇ CostaWeightScaleJet)
      (y : CostaRescaledAnnulus a b), f ∈ A →
        f y ∈ Metric.closedBall (0 : CostaWeightScaleJet) M := by
    intro f y hf
    rcases Set.mem_range.mp hf with ⟨d, rfl⟩
    have hbounds := costaWeightScaleJet_point_bounds hHM a b ha hab α d y
    have hMvC : Mv ≤ M := by dsimp [M]; linarith [hMg, hC.le]
    have hMgC : Mg ≤ M := by dsimp [M]; linarith [hMv, hC.le]
    have hCC : C ≤ M := by dsimp [M]; linarith [hMv, hMg]
    change dist (costaWeightScaleJetField hHM a b α d y) 0 ≤ M
    calc
      dist (costaWeightScaleJetField hHM a b α d y) 0 =
          ‖costaWeightScaleJetField hHM a b α d y - 0‖ :=
            dist_eq_norm (costaWeightScaleJetField hHM a b α d y) 0
      _ = ‖costaWeightScaleJetField hHM a b α d y‖ :=
        congrArg norm (sub_zero (costaWeightScaleJetField hHM a b α d y))
      _ ≤ M := by
        unfold costaWeightScaleJetField
        rw [Prod.norm_def, Prod.norm_def]
        apply max_le_iff.mpr
        constructor
        · exact hbounds.1.trans hMvC
        · apply max_le_iff.mpr
          exact ⟨hbounds.2.1.trans hMgC, hbounds.2.2.trans hCC⟩
  letI : ProperSpace CostaWeightScaleJet := FiniteDimensional.proper ℝ CostaWeightScaleJet
  have hcompactRange : IsCompact (Metric.closedBall (0 : CostaWeightScaleJet) M) :=
    isCompact_closedBall _ _
  have hclosure := BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall (0 : CostaWeightScaleJet) M) hcompactRange A hrange hAequicont
  refine ⟨toBCF, ?_, hclosure⟩
  intro d y
  rfl


/-- The value component of a uniform jet limit, extended by zero outside the
closed annulus so it is a function on the ambient plane. -/
def costaWeightScaleJetLimitValue (a b : ℝ)
    (limit : CostaRescaledAnnulus a b →ᵇ CostaWeightScaleJet) (x : ℂ) : ℝ :=
  if hx : a ≤ ‖x‖ ∧ ‖x‖ ≤ b then (limit ⟨x, hx⟩).1 else 0

/-- The gradient component of a uniform jet limit, extended by zero outside
the closed annulus. -/
def costaWeightScaleJetLimitGradient (a b : ℝ)
    (limit : CostaRescaledAnnulus a b →ᵇ CostaWeightScaleJet) (x : ℂ) :
    CostaRescaledGradientCLM :=
  if hx : a ≤ ‖x‖ ∧ ‖x‖ ≤ b then (limit ⟨x, hx⟩).2.1 else 0

/-- The Hessian component of a uniform jet limit, extended by zero outside
the closed annulus. -/
def costaWeightScaleJetLimitHessian (a b : ℝ)
    (limit : CostaRescaledAnnulus a b →ᵇ CostaWeightScaleJet) (x : ℂ) :
    CostaRescaledHessianCLM :=
  if hx : a ≤ ‖x‖ ∧ ‖x‖ ≤ b then (limit ⟨x, hx⟩).2.2 else 0

/-- On the open annulus, uniform convergence of actual value-gradient-Hessian
jets forces the two derivative identities for the limit. The source datum
retains its larger moving-domain annulus through the explicit inclusion field. -/
theorem costaWeightScaleJet_uniform_limit_derivatives_on_open_annulus
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (ha : 0 < a) (α : ℝ≥0)
    (d : ℕ → CostaWeightScaleHessianDatum hHM
      (costaWeightScaleJetInnerRadius a) (costaWeightScaleJetOuterRadius a b) α)
    (B : CostaWeightScaleHessianDatum hHM
      (costaWeightScaleJetInnerRadius a) (costaWeightScaleJetOuterRadius a b) α →
      CostaRescaledAnnulus a b →ᵇ CostaWeightScaleJet)
    (hB : ∀ d y, B d y = costaWeightScaleJetField hHM a b α d y)
    (limit : CostaRescaledAnnulus a b →ᵇ CostaWeightScaleJet)
    (hlim : Tendsto (fun n => B (d n)) atTop (𝓝 limit)) :
    (∀ x : ℂ, a < ‖x‖ → ‖x‖ < b →
      HasFDerivAt (costaWeightScaleJetLimitValue a b limit)
        (costaWeightScaleJetLimitGradient a b limit x) x) ∧
    (∀ x : ℂ, a < ‖x‖ → ‖x‖ < b →
      HasFDerivAt (costaWeightScaleJetLimitGradient a b limit)
        (costaWeightScaleJetLimitHessian a b limit x) x) := by
  let s : Set ℂ := {x | a < ‖x‖ ∧ ‖x‖ < b}
  let embed : s → CostaRescaledAnnulus a b := fun x =>
    ⟨x.1, ⟨le_of_lt x.2.1, le_of_lt x.2.2⟩⟩
  let j : ℕ → CostaRescaledAnnulus a b → CostaWeightScaleJet :=
    fun n => B (d n)
  let value : ℕ → ℂ → ℝ := fun n x =>
    costaPhysicalHoleWeightScaleJacobiReadout hHM (d n).ε (d n).hε α (d n).u (d n).scale x
  let gradient : ℕ → ℂ → CostaRescaledGradientCLM := fun n => fderiv ℝ (value n)
  let hessian : ℕ → ℂ → CostaRescaledHessianCLM := fun n => fderiv ℝ (gradient n)
  have hs : IsOpen s := by
    dsimp [s]
    exact (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hjet : TendstoUniformly j (fun y => limit y) atTop := by
    exact (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim)
  have hvalue : TendstoUniformly
      (fun n y => (j n y).1) (fun y => (limit y).1) atTop := by
    exact uniformContinuous_fst.comp_tendstoUniformly hjet
  have hgradient : TendstoUniformly
      (fun n y => (j n y).2.1) (fun y => (limit y).2.1) atTop := by
    exact (uniformContinuous_fst.comp uniformContinuous_snd).comp_tendstoUniformly hjet
  have hhessian : TendstoUniformly
      (fun n y => (j n y).2.2) (fun y => (limit y).2.2) atTop := by
    exact (uniformContinuous_snd.comp uniformContinuous_snd).comp_tendstoUniformly hjet
  have hvalueS : TendstoUniformly
      (fun (n : ℕ) (x : s) => (j n (embed x)).1)
      (fun x : s => (limit (embed x)).1) atTop := hvalue.comp embed
  have hgradientS : TendstoUniformly
      (fun (n : ℕ) (x : s) => (j n (embed x)).2.1)
      (fun x : s => (limit (embed x)).2.1) atTop := hgradient.comp embed
  have hhessianS : TendstoUniformly
      (fun (n : ℕ) (x : s) => (j n (embed x)).2.2)
      (fun x : s => (limit (embed x)).2.2) atTop := hhessian.comp embed
  have hfield (n : ℕ) (x : s) :
      j n (embed x) = (value n x.1, (gradient n x.1, hessian n x.1)) := by
    change B (d n) (embed x) = _
    rw [hB]
    simp [value, gradient, hessian, costaWeightScaleJetField,
      costaWeightScaleJetValueField, costaWeightScaleJetGradientField,
      costaWeightScaleJetHessianField, embed]
  have hvalueSeq : (fun (n : ℕ) (x : s) => value n x.1) =
      (fun n x => (j n (embed x)).1) := by
    funext n x
    simpa using congrArg Prod.fst (hfield n x).symm
  have hgradientSeq : (fun (n : ℕ) (x : s) => gradient n x.1) =
      (fun n x => (j n (embed x)).2.1) := by
    funext n x
    simpa using congrArg (fun z : CostaWeightScaleJet => z.2.1) (hfield n x).symm
  have hhessianSeq : (fun (n : ℕ) (x : s) => hessian n x.1) =
      (fun n x => (j n (embed x)).2.2) := by
    funext n x
    simpa using congrArg (fun z : CostaWeightScaleJet => z.2.2) (hfield n x).symm
  have hvalueLim : (fun x : s => costaWeightScaleJetLimitValue a b limit x.1) =
      (fun x => (limit (embed x)).1) := by
    funext x
    change (if hx : a ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ b then (limit ⟨x.1, hx⟩).1 else 0) = _
    have hx : a ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ b := ⟨le_of_lt x.2.1, le_of_lt x.2.2⟩
    rw [dif_pos hx]
  have hgradientLim :
      (fun x : s => costaWeightScaleJetLimitGradient a b limit x.1) =
      (fun x => (limit (embed x)).2.1) := by
    funext x
    change (if hx : a ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ b then (limit ⟨x.1, hx⟩).2.1 else 0) = _
    have hx : a ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ b := ⟨le_of_lt x.2.1, le_of_lt x.2.2⟩
    rw [dif_pos hx]
  have hhessianLim :
      (fun x : s => costaWeightScaleJetLimitHessian a b limit x.1) =
      (fun x => (limit (embed x)).2.2) := by
    funext x
    change (if hx : a ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ b then (limit ⟨x.1, hx⟩).2.2 else 0) = _
    have hx : a ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ b := ⟨le_of_lt x.2.1, le_of_lt x.2.2⟩
    rw [dif_pos hx]
  have hvalueActual : TendstoUniformly
      (fun (n : ℕ) (x : s) => value n x.1)
      (fun x : s => costaWeightScaleJetLimitValue a b limit x.1) atTop := by
    rw [hvalueSeq, hvalueLim]
    exact hvalueS
  have hgradientActual : TendstoUniformly
      (fun (n : ℕ) (x : s) => gradient n x.1)
      (fun x : s => costaWeightScaleJetLimitGradient a b limit x.1) atTop := by
    rw [hgradientSeq, hgradientLim]
    exact hgradientS
  have hhessianActual : TendstoUniformly
      (fun (n : ℕ) (x : s) => hessian n x.1)
      (fun x : s => costaWeightScaleJetLimitHessian a b limit x.1) atTop := by
    rw [hhessianSeq, hhessianLim]
    exact hhessianS
  have hvalueOn : TendstoUniformlyOn value
      (costaWeightScaleJetLimitValue a b limit) atTop s :=
    (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe).2 hvalueActual
  have hgradientOn : TendstoUniformlyOn gradient
      (costaWeightScaleJetLimitGradient a b limit) atTop s :=
    (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe).2 hgradientActual
  have hhessianOn : TendstoUniformlyOn hessian
      (costaWeightScaleJetLimitHessian a b limit) atTop s :=
    (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe).2 hhessianActual
  constructor
  · intro x hxa hxb
    have hx : x ∈ s := ⟨hxa, hxb⟩
    have hpoint (n : ℕ) (z : ℂ) (hz : z ∈ s) :
        HasFDerivAt (value n) (gradient n z) z := by
      rcases hz with ⟨hza, hzb⟩
      have hxmove : omega + ((d n).scale / Real.pi) • z ∈
          costaPhysicalHoleInteriorLift (d n).ε := by
        let y : CostaRescaledAnnulus (costaWeightScaleJetInnerRadius a)
            (costaWeightScaleJetOuterRadius a b) := ⟨z, by
              constructor
              · dsimp [costaWeightScaleJetInnerRadius, costaWeightScaleJetMargin]
                linarith [hza]
              · dsimp [costaWeightScaleJetOuterRadius, costaWeightScaleJetMargin]
                linarith [hzb, ha]⟩
        simpa [y] using (d n).hinside y
      have hcont := costaWeightScaleReadout_contDiffAt_of_inside hHM
        (costaWeightScaleJetInnerRadius a) (costaWeightScaleJetOuterRadius a b)
        α (d n) z hxmove
      simpa [value] using (hcont.differentiableAt (by norm_num)).hasFDerivAt
    have hpointwise (z : ℂ) (hz : z ∈ s) :
        Tendsto (fun n => value n z) atTop
          (𝓝 (costaWeightScaleJetLimitValue a b limit z)) :=
      hvalueOn.tendsto_at hz
    exact hasFDerivAt_of_tendstoUniformlyOn hs hgradientOn hpoint hpointwise hx
  · intro x hxa hxb
    have hx : x ∈ s := ⟨hxa, hxb⟩
    have hpoint (n : ℕ) (z : ℂ) (hz : z ∈ s) :
        HasFDerivAt (gradient n) (hessian n z) z := by
      rcases hz with ⟨hza, hzb⟩
      have hxmove : omega + ((d n).scale / Real.pi) • z ∈
          costaPhysicalHoleInteriorLift (d n).ε := by
        let y : CostaRescaledAnnulus (costaWeightScaleJetInnerRadius a)
            (costaWeightScaleJetOuterRadius a b) := ⟨z, by
              constructor
              · dsimp [costaWeightScaleJetInnerRadius, costaWeightScaleJetMargin]
                linarith [hza]
              · dsimp [costaWeightScaleJetOuterRadius, costaWeightScaleJetMargin]
                linarith [hzb, ha]⟩
        simpa [y] using (d n).hinside y
      have hcont := costaWeightScaleReadout_contDiffAt_of_inside hHM
        (costaWeightScaleJetInnerRadius a) (costaWeightScaleJetOuterRadius a b)
        α (d n) z hxmove
      have hgradCont : ContDiffAt ℝ 1 (gradient n) z := by
        simpa [gradient, value] using hcont.fderiv_right (by norm_num)
      exact (hgradCont.differentiableAt (by norm_num)).hasFDerivAt
    have hpointwise (z : ℂ) (hz : z ∈ s) :
        Tendsto (fun n => gradient n z) atTop
          (𝓝 (costaWeightScaleJetLimitGradient a b limit z)) :=
      hgradientOn.tendsto_at hz
    exact hasFDerivAt_of_tendstoUniformlyOn hs hhessianOn hpoint hpointwise hx


end SteklovLean.Costa
