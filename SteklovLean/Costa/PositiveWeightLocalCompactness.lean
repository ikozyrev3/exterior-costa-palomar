module

public import SteklovLean.Costa.RescaledWeightScaleJetCompactness

@[expose] public section

/-! Local Arzela--Ascoli compactness for actual weighted Costa two-jets on a
fixed lifted ball away from the moving physical hole. -/
noncomputable section
set_option maxHeartbeats 5000000
namespace SteklovLean.Costa

open Filter Topology
open Metric
open scoped NNReal BoundedContinuousFunction

abbrev CostaActualLocalLiftBall (a : ℂ) (r : ℝ) :=
  {z : ℂ // z ∈ Metric.closedBall a r}

lemma costa_rescaled_gradient_dist_eq_norm_sub
    (u v : CostaRescaledGradientCLM) : dist u v = ‖u - v‖ := by
  change @dist CostaRescaledGradientCLM
    (@PseudoMetricSpace.toDist CostaRescaledGradientCLM
      (@SeminormedAddCommGroup.toPseudoMetricSpace CostaRescaledGradientCLM _)) u v = _
  exact dist_eq_norm_sub _ _

lemma costa_rescaled_hessian_dist_eq_norm_sub
    (u v : CostaRescaledHessianCLM) : dist u v = ‖u - v‖ := by
  change @dist CostaRescaledHessianCLM
    (@PseudoMetricSpace.toDist CostaRescaledHessianCLM
      (@SeminormedAddCommGroup.toPseudoMetricSpace CostaRescaledHessianCLM _)) u v = _
  exact dist_eq_norm_sub _ _

/-- The actual value, derivative, and Hessian of a weighted source read on a
fixed lifted ball contained in the physical-hole interior. -/
def costaActualLocalJetField
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℝ) (hε : 0 < ε)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (a : ℂ) (r : ℝ) (hinside : ∀ z : CostaActualLocalLiftBall a r,
      z.val ∈ costaPhysicalHoleInteriorLift ε)
    (z : CostaActualLocalLiftBall a r) : CostaWeightScaleJet := by
  let q := costaPhysicalHoleInteriorReading ε ⟨z.val, hinside z⟩
  exact (costaWeightedSourceValueContinuousOperator hHM ε hε α u q,
    (u.val.2.1 q, scaledLocalHolderToContinuous α
      (costaPhysicalHoleWeight hHM ε) (costaPhysicalHoleWeight_pos hHM ε hε)
      u.val.2.2 q))

lemma costaActualLocalJetField_continuous
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℝ) (hε : 0 < ε)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (a : ℂ) (r : ℝ)
    (hinside : ∀ z : CostaActualLocalLiftBall a r,
      z.val ∈ costaPhysicalHoleInteriorLift ε) :
    Continuous (costaActualLocalJetField hHM α ε hε u a r hinside) := by
  let K := CostaActualLocalLiftBall a r
  let lift : K → costaPhysicalHoleInteriorLift ε := fun z => ⟨z.val, hinside z⟩
  have hlift : Continuous lift := continuous_subtype_val.subtype_mk _
  let read : K → CostaPhysicalHoleCarrier ε := costaPhysicalHoleInteriorReading ε ∘ lift
  have hread : Continuous read := (costaPhysicalHoleInteriorReading_continuous ε).comp hlift
  let w := costaPhysicalHoleWeight hHM ε
  let H := scaledLocalHolderToContinuous α w
    (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
  have hw : Continuous (fun z : K => w (read z)) := w.continuous.comp hread
  have hu0 : Continuous (fun z : K => u.val.1 (read z)) := u.val.1.continuous.comp hread
  have hu1 : Continuous (fun z : K => u.val.2.1 (read z)) := u.val.2.1.continuous.comp hread
  have hu2 : Continuous (fun z : K => H (read z)) := H.continuous.comp hread
  have hvalue : Continuous (fun z : K => w (read z) * u.val.1 (read z)) := hw.mul hu0
  change Continuous (fun z : K =>
    (costaWeightedSourceValueContinuousOperator hHM ε hε α u (read z),
      (u.val.2.1 (read z), H (read z))))
  convert hvalue.prodMk (hu1.prodMk hu2) using 1
  funext z
  rw [costaWeightedSourceValueContinuousOperator_apply,
    localWeightedHolderScalarMultiplier_apply, smul_eq_mul]

/-- A bounded continuous map on the fixed lifted ball recording all three
actual jet components at once. -/
def costaActualLocalJetMap
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℝ) (hε : 0 < ε)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (a : ℂ) (r : ℝ) [CompactSpace (CostaActualLocalLiftBall a r)]
    (hinside : ∀ z : CostaActualLocalLiftBall a r,
      z.val ∈ costaPhysicalHoleInteriorLift ε) :
    CostaActualLocalLiftBall a r →ᵇ CostaWeightScaleJet :=
  BoundedContinuousFunction.mkOfCompact
    ⟨costaActualLocalJetField hHM α ε hε u a r hinside,
      costaActualLocalJetField_continuous hHM α ε hε u a r hinside⟩

def costaActualLocalJetLimitValue (a : ℂ) (r : ℝ)
    (limit : CostaActualLocalLiftBall a r →ᵇ CostaWeightScaleJet) : ℂ → ℝ := by
  classical
  exact fun x => if hx : x ∈ Metric.ball a r then
    (limit ⟨x, Metric.ball_subset_closedBall hx⟩).1 else 0

def costaActualLocalJetLimitGradient (a : ℂ) (r : ℝ)
    (limit : CostaActualLocalLiftBall a r →ᵇ CostaWeightScaleJet) :
    ℂ → CostaRescaledGradientCLM := by
  classical
  exact fun x => if hx : x ∈ Metric.ball a r then
    (limit ⟨x, Metric.ball_subset_closedBall hx⟩).2.1 else 0

def costaActualLocalJetLimitHessian (a : ℂ) (r : ℝ)
    (limit : CostaActualLocalLiftBall a r →ᵇ CostaWeightScaleJet) :
    ℂ → CostaRescaledHessianCLM := by
  classical
  exact fun x => if hx : x ∈ Metric.ball a r then
    (limit ⟨x, Metric.ball_subset_closedBall hx⟩).2.2 else 0

/-- A positive limiting article weight supplies one fixed lifted ball on
which the actual weight stays uniformly positive and the ball eventually lies
inside every shrinking physical-hole domain. This is the geometric adapter
needed before applying local actual-jet compactness to the away-from-saddle
branch. -/
theorem costa_positive_away_limit_has_uniform_lifted_ball
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (qLimit : CostaParameterTorus)
    (hqLimit : qLimit ≠ costaTorusProjection omega)
    (hscale : 0 < costaInvariantTorusSaddleScale qLimit)
    (ε : ℕ → ℝ) (hεlim : Tendsto ε atTop (𝓝 0)) :
    ∃ a : ℂ, ∃ r c : ℝ,
      costaTorusProjection a = qLimit ∧ 0 < r ∧ r ≤ 1 / 8 ∧ 0 < c ∧
      (∀ᶠ n in atTop, ∀ z : CostaActualLocalLiftBall a r,
        z.val ∈ costaPhysicalHoleInteriorLift (ε n)) ∧
      (∀ z : CostaActualLocalLiftBall a r,
        c ≤ costaArticleSaddleWeight hHM (costaTorusProjection z.val)) := by
  classical
  let a : ℂ := Quotient.out qLimit
  have ha : costaTorusProjection a = qLimit := by
    simpa [a, costaTorusProjection] using Quotient.out_eq qLimit
  let c : ℝ := costaArticleSaddleWeight hHM qLimit / 2
  let d : ℝ := costaInvariantTorusSaddleScale qLimit / 2
  have hc : 0 < c := by
    dsimp [c]
    exact half_pos (costaArticleSaddleWeight_pos hHM qLimit hqLimit)
  have hd : 0 < d := by
    dsimp [d]
    exact half_pos hscale
  let U : Set ℂ := {z | d < costaInvariantTorusSaddleScale (costaTorusProjection z) ∧
    c < costaArticleSaddleWeight hHM (costaTorusProjection z)}
  have hscaleCont : Continuous (fun z : ℂ =>
      costaInvariantTorusSaddleScale (costaTorusProjection z)) :=
    costaInvariantTorusSaddleScale_continuous.comp
      isCoveringMap_costaTorusProjection.continuous
  have hweightCont : Continuous (fun z : ℂ =>
      costaArticleSaddleWeight hHM (costaTorusProjection z)) :=
    (costaArticleSaddleWeight_continuous hHM).comp
      isCoveringMap_costaTorusProjection.continuous
  have hUopen : IsOpen U := by
    dsimp [U]
    exact (isOpen_lt continuous_const hscaleCont).inter
      (isOpen_lt continuous_const hweightCont)
  have haU : a ∈ U := by
    change d < costaInvariantTorusSaddleScale (costaTorusProjection a) ∧
      c < costaArticleSaddleWeight hHM (costaTorusProjection a)
    rw [ha]
    constructor
    · dsimp [d]
      linarith
    · dsimp [c]
      linarith [costaArticleSaddleWeight_pos hHM qLimit hqLimit]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hUopen.mem_nhds haU)
  let r : ℝ := min (δ / 2) (1 / 8)
  have hr : 0 < r := by
    dsimp [r]
    exact lt_min (half_pos hδ) (by norm_num)
  have hrle : r ≤ 1 / 8 := by
    dsimp [r]
    exact min_le_right _ _
  have hrδ : r < δ := by
    dsimp [r]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hclosed : Metric.closedBall a r ⊆ Metric.ball a δ :=
    Metric.closedBall_subset_ball hrδ
  have heps : ∀ᶠ n in atTop, ε n < d :=
    hεlim.eventually (Iio_mem_nhds hd)
  have hinside : ∀ᶠ n in atTop, ∀ z : CostaActualLocalLiftBall a r,
      z.val ∈ costaPhysicalHoleInteriorLift (ε n) := by
    filter_upwards [heps] with n hn
    intro z
    change costaTorusProjection z.val ∈ interior (costaPhysicalHoleDomain (ε n))
    have hU := hball (hclosed z.property)
    have hεscale : ε n < costaInvariantTorusSaddleScale (costaTorusProjection z.val) :=
      hn.trans hU.1
    have hstrictOpen : IsOpen {q : CostaParameterTorus |
        ε n < costaInvariantTorusSaddleScale q} :=
      isOpen_lt continuous_const costaInvariantTorusSaddleScale_continuous
    have hsubset : {q : CostaParameterTorus |
        ε n < costaInvariantTorusSaddleScale q} ⊆ costaPhysicalHoleDomain (ε n) := by
      intro q hq
      change ε n < costaInvariantTorusSaddleScale q at hq
      exact hq.le
    have hsubsetInterior := hstrictOpen.subset_interior_iff.mpr hsubset
    exact hsubsetInterior hεscale
  have hweight : ∀ z : CostaActualLocalLiftBall a r,
      c ≤ costaArticleSaddleWeight hHM (costaTorusProjection z.val) := by
    intro z
    have hU := hball (hclosed z.property)
    exact le_of_lt hU.2
  exact ⟨a, r, c, ha, hr, hrle, hc, hinside, hweight⟩

lemma costaActualLocalJetField_norm_bound
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℝ) (hε : 0 < ε)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (a : ℂ) (r : ℝ)
    (hinside : ∀ z : CostaActualLocalLiftBall a r,
      z.val ∈ costaPhysicalHoleInteriorLift ε)
    (hu : ‖u‖ ≤ 1)
    (c : ℝ) (hc : 0 < c)
    (hweight : ∀ z : CostaActualLocalLiftBall a r,
      c ≤ costaArticleSaddleWeight hHM (costaTorusProjection z.val)) :
    ∀ z, ‖costaActualLocalJetField hHM α ε hε u a r hinside z‖ ≤
      3 * costaArticleScaleRadius hHM + 1 + 1 / c := by
  intro z
  let q := costaPhysicalHoleInteriorReading ε ⟨z.val, hinside z⟩
  have hgraph := (weightedOpenC2Graph_norm_iff α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε)
    (costaPhysicalHoleInteriorLift ε) (costaPhysicalHoleInteriorReading ε)
    u 1 (by norm_num)).1 hu
  have hwpos := costaPhysicalHoleWeight_pos hHM ε hε q
  have hwlow : c ≤ costaPhysicalHoleWeight hHM ε q := by
    have hz := hweight z
    change c ≤ costaArticleSaddleWeight hHM q.val
    change c ≤ costaArticleSaddleWeight hHM (costaTorusProjection z.val) at hz
    exact hz
  have hwupper := costaPhysicalHoleWeight_upper_bound hHM ε q
  have hcoord : ‖u.val.1 q‖ ≤ 1 := hgraph.1 q
  have hvalue : ‖costaWeightedSourceValueContinuousOperator hHM ε hε α u q‖ ≤
      3 * costaArticleScaleRadius hHM := by
    rw [costaWeightedSourceValueContinuousOperator_apply,
      localWeightedHolderScalarMultiplier_apply, smul_eq_mul, norm_mul,
      Real.norm_of_nonneg hwpos.le]
    calc
      costaPhysicalHoleWeight hHM ε q * ‖u.val.1 q‖ ≤
          costaPhysicalHoleWeight hHM ε q * 1 := mul_le_mul_of_nonneg_left hcoord hwpos.le
      _ ≤ 3 * costaArticleScaleRadius hHM := by nlinarith [hwupper]
  have hderivative : ‖u.val.2.1 q‖ ≤ 1 := hgraph.2.1 q
  have hweightedHessian : costaPhysicalHoleWeight hHM ε q *
      ‖scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 q‖ ≤ 1 := hgraph.2.2.1 q
  have hhessian : ‖scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
      (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 q‖ ≤ 1 / c := by
    apply (le_div_iff₀ hc).2
    calc
      ‖scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
          (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 q‖ * c ≤
          ‖scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
            (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 q‖ *
            costaPhysicalHoleWeight hHM ε q :=
        mul_le_mul_of_nonneg_left hwlow
          (norm_nonneg (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
            (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 q))
      _ ≤ 1 := by nlinarith [hweightedHessian]
  change ‖(costaWeightedSourceValueContinuousOperator hHM ε hε α u q,
    (u.val.2.1 q, scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
      (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 q))‖ ≤ _
  change max ‖costaWeightedSourceValueContinuousOperator hHM ε hε α u q‖
      (max ‖u.val.2.1 q‖
        ‖scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
          (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 q‖) ≤
      3 * costaArticleScaleRadius hHM + 1 + 1 / c
  apply max_le_iff.mpr
  constructor
  · have hCpos : 0 < 1 / c := one_div_pos.mpr hc
    exact hvalue.trans (by nlinarith [costaArticleScaleRadius_pos hHM, hCpos])
  · apply max_le_iff.mpr
    constructor
    · have hCpos : 0 < 1 / c := one_div_pos.mpr hc
      exact hderivative.trans (by nlinarith [costaArticleScaleRadius_pos hHM, hCpos])
    · exact hhessian.trans (by
        have hR : 0 ≤ 3 * costaArticleScaleRadius hHM := by
          positivity [costaArticleScaleRadius_pos hHM]
        linarith)

/-- The actual value-gradient-Hessian fields of normalized sources are
equicontinuous on a fixed lifted ball when it lies in every physical-hole
interior and the article weight has a uniform positive lower bound there. -/
theorem costa_actual_local_jet_fields_equicontinuous
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hα : 0 < (α : ℝ)) (a : ℂ) (r : ℝ) (hr : 0 < r) (hchart : r ≤ 1 / 8)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1) (c : ℝ) (hc : 0 < c)
    (hinside : ∀ n, ∀ z : CostaActualLocalLiftBall a r,
      z.val ∈ costaPhysicalHoleInteriorLift (ε n))
    (hweight : ∀ z : CostaActualLocalLiftBall a r,
      c ≤ costaArticleSaddleWeight hHM (costaTorusProjection z.val)) :
    Equicontinuous (fun n z =>
      costaActualLocalJetField hHM α (ε n) (hε n) (u n) a r (hinside n) z) := by
  let w0 := 3 * costaArticleScaleRadius hHM
  let C := 1 / c
  let δ := c / (8 * Real.pi)
  let D := 1 / c ^ (1 + (α : ℝ))
  let modulus : ℝ → ℝ := fun d =>
    if d < δ then (1 + C) * d + D * d ^ (α : ℝ)
    else 2 * (w0 + 1 + C)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hC : 0 < C := by dsimp [C]; positivity [hc]
  have hD : 0 < D := by dsimp [D]; positivity [hc]
  have hpow : Tendsto (fun d : ℝ => d ^ (α : ℝ)) (𝓝 0) (𝓝 0) := by
    have hcont := Real.continuousAt_rpow_of_pos (0, (α : ℝ)) hα
    have harg : ContinuousAt (fun d : ℝ => (d, (α : ℝ))) 0 :=
      continuousAt_id.prodMk continuousAt_const
    have htarg : Tendsto (fun d : ℝ => (d, (α : ℝ))) (𝓝 0) (𝓝 (0, (α : ℝ))) := by
      simpa using harg.tendsto
    have ht := hcont.tendsto.comp htarg
    change Tendsto (fun d : ℝ => d ^ (α : ℝ)) (𝓝 0)
      (𝓝 ((0 : ℝ) ^ (α : ℝ))) at ht
    rw [Real.zero_rpow (ne_of_gt hα)] at ht
    exact ht
  have hmodNear : modulus =ᶠ[𝓝 0] fun d => (1 + C) * d + D * d ^ (α : ℝ) := by
    filter_upwards [Iio_mem_nhds hδ] with d hd
    have hdl : d < δ := hd
    simp [modulus, hdl]
  have hmod : Tendsto modulus (𝓝 0) (𝓝 0) := by
    apply Tendsto.congr' hmodNear.symm
    have hlinear : Tendsto (fun d : ℝ => (1 + C) * d) (𝓝 0) (𝓝 0) := by
      have hconst : Tendsto (fun _ : ℝ => (1 + C)) (𝓝 0) (𝓝 (1 + C)) :=
        tendsto_const_nhds
      simpa using hconst.mul tendsto_id
    simpa using hlinear.add (tendsto_const_nhds.mul hpow)
  refine Metric.equicontinuous_of_continuity_modulus modulus hmod
    (fun n z => costaActualLocalJetField hHM α (ε n) (hε n) (u n) a r (hinside n) z) ?_
  intro x y n
  let K := CostaActualLocalLiftBall a r
  let S := costaPhysicalHoleInteriorLift (ε n)
  let π := costaPhysicalHoleInteriorReading (ε n)
  let w := costaPhysicalHoleWeight hHM (ε n)
  let H := scaledLocalHolderToContinuous α w (costaPhysicalHoleWeight_pos hHM (ε n) (hε n))
    (u n).val.2.2
  let f : ℂ → ℝ := openLiftReading S π
    (localWeightedHolderScalarMultiplier w (u n).val.1)
  let g : ℂ → CostaRescaledGradientCLM := openLiftReading S π (u n).val.2.1
  let h : ℂ → CostaRescaledHessianCLM := openLiftReading S π H
  have hgraph := (weightedOpenC2Graph_norm_iff α w
    (costaPhysicalHoleWeight_pos hHM (ε n) (hε n)) S π (u n) 1 (by norm_num)).1 (hu n)
  have hweightAt (z : K) : c ≤ w (π ⟨z.val, hinside n z⟩) := by
    have hz := hweight z
    change c ≤ costaArticleSaddleWeight hHM
      (costaPhysicalHoleInteriorReading (ε n) ⟨z.val, hinside n z⟩).val
    change c ≤ costaArticleSaddleWeight hHM (costaTorusProjection z.val) at hz
    exact hz
  have hfirst (z : K) : HasFDerivAt f
      ((u n).val.2.1 (π ⟨z.val, hinside n z⟩)) z.val := by
    simpa [f, S, π] using weightedOpenC2Graph_first_derivative α w
      (costaPhysicalHoleWeight_pos hHM (ε n) (hε n)) S π (u n)
      ⟨z.val, hinside n z⟩
  have hsecond (z : K) : HasFDerivAt g
      (H (π ⟨z.val, hinside n z⟩)) z.val := by
    simpa [g, h, H, S, π, w] using weightedOpenC2Graph_second_derivative α w
      (costaPhysicalHoleWeight_pos hHM (ε n) (hε n)) S π (u n)
      ⟨z.val, hinside n z⟩
  have hderivBound (z : K) : ‖fderiv ℝ f z.val‖ ≤ 1 := by
    rw [(hfirst z).fderiv]
    exact hgraph.2.1 (π ⟨z.val, hinside n z⟩)
  have hhessBound (z : K) : ‖h z.val‖ ≤ C := by
    have hweighted := hgraph.2.2.1 (π ⟨z.val, hinside n z⟩)
    have hwlow := hweightAt z
    have hwpos : 0 < w (π ⟨z.val, hinside n z⟩) :=
      costaPhysicalHoleWeight_pos hHM (ε n) (hε n) _
    have hmul : ‖H (π ⟨z.val, hinside n z⟩)‖ * c ≤ 1 := by
      calc
        _ ≤ ‖H (π ⟨z.val, hinside n z⟩)‖ *
            w (π ⟨z.val, hinside n z⟩) :=
          mul_le_mul_of_nonneg_left hwlow
            (norm_nonneg (H (π ⟨z.val, hinside n z⟩)))
        _ ≤ 1 := by nlinarith [hweighted]
    have hh : ‖H (π ⟨z.val, hinside n z⟩)‖ ≤ C := by
      dsimp [C]
      exact (le_div_iff₀ hc).2 hmul
    have heq : h z.val = H (π ⟨z.val, hinside n z⟩) :=
      openLiftReading_mem S π H ⟨z.val, hinside n z⟩
    rw [heq]
    exact hh
  have hgradDerivBound (z : K) : ‖fderiv ℝ g z.val‖ ≤ C := by
    rw [(hsecond z).fderiv]
    have heq : h z.val = H (π ⟨z.val, hinside n z⟩) :=
      openLiftReading_mem S π H ⟨z.val, hinside n z⟩
    rw [← heq]
    exact hhessBound z
  have hmodulus (x y : K) (hclose : dist x y < δ) :
      dist (costaActualLocalJetField hHM α (ε n) (hε n) (u n) a r (hinside n) x)
        (costaActualLocalJetField hHM α (ε n) (hε n) (u n) a r (hinside n) y) ≤
        (1 + C) * dist x y + D * dist x y ^ (α : ℝ) := by
    let hseg : Convex ℝ (Metric.closedBall a r) := convex_closedBall a r
    have hdistNorm : dist x y = ‖x.val-y.val‖ := by
      calc
        dist x y = dist x.val y.val := rfl
        _ = ‖x.val-y.val‖ := by rw [dist_eq_norm]
    have hprojDist : dist (costaTorusProjection x.val) (costaTorusProjection y.val) = dist x y := by
      rw [costaTorusProjection_dist_eq_on_quarter_ball a]
      · simpa only [dist_eq_norm] using hdistNorm.symm
      · have hxball : dist x.val a ≤ r := by
          simpa only [Metric.mem_closedBall, dist_comm] using x.property
        exact Metric.mem_ball.mpr (lt_of_le_of_lt hxball (by linarith : r < 1 / 4))
      · have hyball : dist y.val a ≤ r := by
          simpa only [Metric.mem_closedBall, dist_comm] using y.property
        exact Metric.mem_ball.mpr (lt_of_le_of_lt hyball (by linarith : r < 1 / 4))
    have hinsideX : x.val ∈ S := hinside n x
    have hinsideY : y.val ∈ S := hinside n y
    have hmvF := hseg.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hfirst ⟨z, hz⟩).differentiableAt)
      (fun z hz => hderivBound ⟨z, hz⟩) x.property y.property
    have hmvG := hseg.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hsecond ⟨z, hz⟩).differentiableAt)
      (fun z hz => hgradDerivBound ⟨z, hz⟩) x.property y.property
    have hjetEq (z : K) : costaActualLocalJetField hHM α (ε n) (hε n)
        (u n) a r (hinside n) z = (f z.val, (g z.val, h z.val)) := by
      change (costaWeightedSourceValueContinuousOperator hHM (ε n) (hε n) α (u n)
          (π ⟨z.val, hinside n z⟩),
        ((u n).val.2.1 (π ⟨z.val, hinside n z⟩),
          H (π ⟨z.val, hinside n z⟩))) = _
      apply Prod.ext
      · change costaWeightedSourceValueContinuousOperator hHM (ε n) (hε n) α (u n)
          (π ⟨z.val, hinside n z⟩) =
            openLiftReading S π
              (localWeightedHolderScalarMultiplier w (u n).val.1) z.val
        rw [costaWeightedSourceValueContinuousOperator_apply,
          localWeightedHolderScalarMultiplier_apply,
          openLiftReading_mem S π _ ⟨z.val, hinside n z⟩]
        rfl
      · apply Prod.ext
        · change (u n).val.2.1 (π ⟨z.val, hinside n z⟩) =
            openLiftReading S π (u n).val.2.1 z.val
          exact (openLiftReading_mem S π (u n).val.2.1
            ⟨z.val, hinside n z⟩).symm
        · change H (π ⟨z.val, hinside n z⟩) = openLiftReading S π H z.val
          exact (openLiftReading_mem S π H ⟨z.val, hinside n z⟩).symm
    have hvalueDist : dist (costaActualLocalJetField hHM α (ε n) (hε n) (u n) a r (hinside n) x).1
        (costaActualLocalJetField hHM α (ε n) (hε n) (u n) a r (hinside n) y).1 ≤ dist x y := by
      rw [hjetEq x, hjetEq y]
      change dist (f x.val) (f y.val) ≤ dist x y
      rw [dist_eq_norm]
      calc
        ‖f x.val-f y.val‖ = ‖f y.val-f x.val‖ := by rw [norm_sub_rev]
        _ ≤ 1 * ‖y.val-x.val‖ := hmvF
        _ = dist x y := by rw [one_mul, norm_sub_rev, hdistNorm]
    have hgradDist : dist
        (costaActualLocalJetField hHM α (ε n) (hε n) (u n) a r (hinside n) x).2.1
        (costaActualLocalJetField hHM α (ε n) (hε n) (u n) a r (hinside n) y).2.1 ≤
        C * dist x y := by
      rw [hjetEq x, hjetEq y]
      change dist (g x.val) (g y.val) ≤ C * dist x y
      rw [dist_eq_norm]
      calc
        ‖g x.val-g y.val‖ = ‖g y.val-g x.val‖ := by rw [norm_sub_rev]
        _ ≤ C * ‖y.val-x.val‖ := hmvG
        _ = C * dist x y := by rw [norm_sub_rev, hdistNorm]
    have hhessDist : dist
        (costaActualLocalJetField hHM α (ε n) (hε n) (u n) a r (hinside n) x).2.2
        (costaActualLocalJetField hHM α (ε n) (hε n) (u n) a r (hinside n) y).2.2 ≤
        D * dist x y ^ (α : ℝ) := by
      by_cases hxy : x.val = y.val
      · have hxy' : x = y := Subtype.ext hxy
        subst y
        simp [Real.zero_rpow (ne_of_gt hα)]
      · have htorusNe :
            costaTorusProjection x.val ≠ costaTorusProjection y.val := by
          intro he
          have hzero : dist x.val y.val = 0 := by
            calc
              dist x.val y.val = dist x y := by rw [dist_eq_norm, hdistNorm]
              _ = dist (costaTorusProjection x.val) (costaTorusProjection y.val) := hprojDist.symm
              _ = 0 := by rw [he, dist_self]
          exact hxy (dist_eq_zero.mp hzero)
        let qx : CostaPhysicalHoleCarrier (ε n) :=
          π ⟨x.val, hinside n x⟩
        let qy : CostaPhysicalHoleCarrier (ε n) :=
          π ⟨y.val, hinside n y⟩
        have hpairfirst : dist qx qx < w qx / (8 * Real.pi) := by
          rw [dist_self]
          have hw := costaPhysicalHoleWeight_pos hHM (ε n) (hε n) qx
          positivity
        have hpairsecond : dist qy qx < w qx / (8 * Real.pi) := by
          have hdist : dist qy qx = dist x y := by
            change dist (costaTorusProjection y.val) (costaTorusProjection x.val) = _
            calc
              dist (costaTorusProjection y.val) (costaTorusProjection x.val) =
                  dist y.val x.val := costaTorusProjection_dist_eq_on_quarter_ball a (by
                    have hyball : dist y.val a ≤ r := by
                      simpa only [Metric.mem_closedBall, dist_comm] using y.property
                    exact Metric.mem_ball.mpr (lt_of_le_of_lt hyball (by linarith : r < 1 / 4))) (by
                    have hxball : dist x.val a ≤ r := by
                      simpa only [Metric.mem_closedBall, dist_comm] using x.property
                    exact Metric.mem_ball.mpr (lt_of_le_of_lt hxball (by linarith : r < 1 / 4)))
              _ = dist x.val y.val := dist_comm _ _
              _ = dist x y := by rfl
          have hcweight : c ≤ w qx := by
            change c ≤ w (π ⟨x.val, hinside n x⟩)
            exact hweightAt x
          rw [hdist]
          have hclose' : dist x y < c / (8 * Real.pi) := hclose
          have hden : 0 < 8 * Real.pi := by positivity
          exact lt_of_lt_of_le hclose'
            (div_le_div_of_nonneg_right hcweight (le_of_lt hden))
        let p : LocalWeightedHolderPairs (CostaPhysicalHoleCarrier (ε n))
            (fun q => w q / (8 * Real.pi)) :=
          ⟨(qx, (qx, qy)), ⟨(by
            intro he
            apply htorusNe
            exact congrArg Subtype.val he),
            by simpa using hpairfirst, by simpa using hpairsecond⟩⟩
        have hsourceNorm := hu n
        have hscaledHolderNorm : ‖(u n).val.2.2‖ ≤ 1 := by
          change max ‖(u n).val.1‖ (max ‖(u n).val.2.1‖ ‖(u n).val.2.2‖) ≤ 1 at hsourceNorm
          exact (max_le_iff.mp (max_le_iff.mp hsourceNorm).2).2
        have hholderNorm : ‖((u n).val.2.2).val.2‖ ≤ 1 := by
          rw [localWeightedHolderSpace_norm_eq] at hscaledHolderNorm
          change max ‖((u n).val.2.2).val.1‖ ‖((u n).val.2.2).val.2‖ ≤ 1 at hscaledHolderNorm
          exact (max_le_iff.mp hscaledHolderNorm).2
        have hholder := scaledLocalHolderSpace_pair_bound α w
          (costaPhysicalHoleWeight_pos hHM (ε n) (hε n))
          (u n).val.2.2 p
        have hholder' : w qx ^ (1 + (α : ℝ)) * ‖H qx-H qy‖ ≤
            ‖((u n).val.2.2).val.2‖ * dist qx qy ^ (α : ℝ) := by
          dsimp [p] at hholder
          simpa only [H] using hholder
        have hcweight : c ≤ w qx := by
          change c ≤ w (π ⟨x.val, hinside n x⟩)
          exact hweightAt x
        have hbase : w qx ^ (1 + (α : ℝ)) *
            ‖H qx - H qy‖ ≤ dist qx qy ^ (α : ℝ) := by
          calc
            _ ≤ ‖((u n).val.2.2).val.2‖ * dist qx qy ^ (α : ℝ) := hholder'
            _ ≤ 1 * dist qx qy ^ (α : ℝ) :=
              mul_le_mul_of_nonneg_right hholderNorm
                (Real.rpow_nonneg (dist_nonneg) _)
            _ = _ := one_mul _
        have hcPow : c ^ (1 + (α : ℝ)) ≤ w qx ^ (1 + (α : ℝ)) :=
          Real.rpow_le_rpow hc.le hcweight (by positivity)
        have hcPowPos : 0 < c ^ (1 + (α : ℝ)) := Real.rpow_pos_of_pos hc _
        have hdiff : ‖H qx-H qy‖ ≤ D * dist qx qy ^ (α : ℝ) := by
          calc
            ‖H qx-H qy‖ ≤ dist qx qy ^ (α : ℝ) /
                c ^ (1 + (α : ℝ)) := (le_div_iff₀ hcPowPos).2 (by
                  calc
                    _ ≤ ‖H qx-H qy‖ * w qx ^ (1 + (α : ℝ)) :=
                      mul_le_mul_of_nonneg_left hcPow (norm_nonneg (H qx-H qy))
                    _ ≤ dist qx qy ^ (α : ℝ) := by nlinarith [hbase])
            _ = D * dist qx qy ^ (α : ℝ) := by dsimp [D]; ring
        have hdistq : dist qx qy = dist x y := by
          change dist (costaTorusProjection x.val) (costaTorusProjection y.val) = _
          exact hprojDist
        rw [hjetEq x, hjetEq y]
        have hxH : h x.val = H qx :=
          openLiftReading_mem S π H ⟨x.val, hinside n x⟩
        have hyH : h y.val = H qy :=
          openLiftReading_mem S π H ⟨y.val, hinside n y⟩
        change dist (h x.val) (h y.val) ≤ D * dist x y ^ (α : ℝ)
        rw [hxH, hyH]
        calc
          dist (H qx) (H qy) = ‖H qx-H qy‖ :=
            costa_rescaled_hessian_dist_eq_norm_sub _ _
          _ ≤ D * dist qx qy ^ (α : ℝ) := hdiff
          _ = D * dist x y ^ (α : ℝ) := by rw [hdistq]
    change max
      (dist (costaActualLocalJetField hHM α (ε n) (hε n) (u n) a r (hinside n) x).1
        (costaActualLocalJetField hHM α (ε n) (hε n) (u n) a r (hinside n) y).1)
      (max
        (dist (costaActualLocalJetField hHM α (ε n) (hε n) (u n) a r (hinside n) x).2.1
          (costaActualLocalJetField hHM α (ε n) (hε n) (u n) a r (hinside n) y).2.1)
        (dist (costaActualLocalJetField hHM α (ε n) (hε n) (u n) a r (hinside n) x).2.2
          (costaActualLocalJetField hHM α (ε n) (hε n) (u n) a r (hinside n) y).2.2)) ≤
      (1 + C) * dist x y + D * dist x y ^ (α : ℝ)
    have hd0 : 0 ≤ dist x y := dist_nonneg
    have hp0 : 0 ≤ dist x y ^ (α : ℝ) := Real.rpow_nonneg hd0 _
    have hsum1 : dist x y ≤ (1 + C) * dist x y + D * dist x y ^ (α : ℝ) := by
      nlinarith [hC, hd0, hp0, hD]
    have hsum2 : C * dist x y ≤ (1 + C) * dist x y + D * dist x y ^ (α : ℝ) := by
      nlinarith [hC, hd0, hp0, hD]
    have hsum3 : D * dist x y ^ (α : ℝ) ≤
        (1 + C) * dist x y + D * dist x y ^ (α : ℝ) := by
      nlinarith [hC, hd0, hp0, hD]
    exact max_le_iff.mpr ⟨hvalueDist.trans hsum1,
      max_le_iff.mpr ⟨hgradDist.trans hsum2, hhessDist.trans hsum3⟩⟩
  by_cases hclose : dist x y < δ
  · simpa [modulus, hclose] using hmodulus x y hclose
  · have hboundX := costaActualLocalJetField_norm_bound hHM α (ε n) (hε n)
      (u n) a r (hinside n) (hu n) c hc hweight x
    have hboundY := costaActualLocalJetField_norm_bound hHM α (ε n) (hε n)
      (u n) a r (hinside n) (hu n) c hc hweight y
    let Jx := costaActualLocalJetField hHM α (ε n) (hε n) (u n) a r (hinside n) x
    let Jy := costaActualLocalJetField hHM α (ε n) (hε n) (u n) a r (hinside n) y
    have hnormX : max ‖Jx.1‖ (max ‖Jx.2.1‖ ‖Jx.2.2‖) ≤ w0 + 1 + C := by
      change max ‖Jx.1‖ (max ‖Jx.2.1‖ ‖Jx.2.2‖) ≤ w0 + 1 + C at hboundX
      exact hboundX
    have hnormY : max ‖Jy.1‖ (max ‖Jy.2.1‖ ‖Jy.2.2‖) ≤ w0 + 1 + C := by
      change max ‖Jy.1‖ (max ‖Jy.2.1‖ ‖Jy.2.2‖) ≤ w0 + 1 + C at hboundY
      exact hboundY
    have hvalueX : ‖Jx.1‖ ≤ w0 + 1 + C := (max_le_iff.mp hnormX).1
    have hvalueY : ‖Jy.1‖ ≤ w0 + 1 + C := (max_le_iff.mp hnormY).1
    have hgradX : ‖Jx.2.1‖ ≤ w0 + 1 + C := (max_le_iff.mp (max_le_iff.mp hnormX).2).1
    have hgradY : ‖Jy.2.1‖ ≤ w0 + 1 + C := (max_le_iff.mp (max_le_iff.mp hnormY).2).1
    have hhessX : ‖Jx.2.2‖ ≤ w0 + 1 + C := (max_le_iff.mp (max_le_iff.mp hnormX).2).2
    have hhessY : ‖Jy.2.2‖ ≤ w0 + 1 + C := (max_le_iff.mp (max_le_iff.mp hnormY).2).2
    have hvalueDist : dist Jx.1 Jy.1 ≤ 2 * (w0 + 1 + C) := by
      calc
        dist Jx.1 Jy.1 = ‖Jx.1 - Jy.1‖ := dist_eq_norm_sub _ _
        _ ≤ ‖Jx.1‖ + ‖Jy.1‖ := norm_sub_le _ _
        _ ≤ (w0 + 1 + C) + (w0 + 1 + C) := add_le_add hvalueX hvalueY
        _ = 2 * (w0 + 1 + C) := by ring
    have hgradDist : dist Jx.2.1 Jy.2.1 ≤ 2 * (w0 + 1 + C) := by
      calc
        dist Jx.2.1 Jy.2.1 = ‖Jx.2.1 - Jy.2.1‖ :=
          costa_rescaled_gradient_dist_eq_norm_sub _ _
        _ ≤ ‖Jx.2.1‖ + ‖Jy.2.1‖ := norm_sub_le (Jx.2.1) (Jy.2.1)
        _ ≤ (w0 + 1 + C) + (w0 + 1 + C) := add_le_add hgradX hgradY
        _ = 2 * (w0 + 1 + C) := by ring
    have hhessDist : dist Jx.2.2 Jy.2.2 ≤ 2 * (w0 + 1 + C) := by
      calc
        dist Jx.2.2 Jy.2.2 = ‖Jx.2.2 - Jy.2.2‖ :=
          costa_rescaled_hessian_dist_eq_norm_sub _ _
        _ ≤ ‖Jx.2.2‖ + ‖Jy.2.2‖ := norm_sub_le (Jx.2.2) (Jy.2.2)
        _ ≤ (w0 + 1 + C) + (w0 + 1 + C) := add_le_add hhessX hhessY
        _ = 2 * (w0 + 1 + C) := by ring
    simp only [modulus, ite_eq_right hclose]
    change max (dist Jx.1 Jy.1) (max (dist Jx.2.1 Jy.2.1) (dist Jx.2.2 Jy.2.2)) ≤
      2 * (w0 + 1 + C)
    exact max_le_iff.mpr ⟨hvalueDist, max_le_iff.mpr ⟨hgradDist, hhessDist⟩⟩

/-- Arzela--Ascoli extraction for the actual local jet fields, with all
three components converging together in the uniform norm. -/
theorem costa_actual_local_jet_uniform_subsequence_of_inside
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hα : 0 < (α : ℝ)) (a : ℂ) (r : ℝ) (hr : 0 < r) (hchart : r ≤ 1 / 8)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1) (c : ℝ) (hc : 0 < c)
    (hinside : ∀ n, ∀ z : CostaActualLocalLiftBall a r,
      z.val ∈ costaPhysicalHoleInteriorLift (ε n))
    (hweight : ∀ z : CostaActualLocalLiftBall a r,
      c ≤ costaArticleSaddleWeight hHM (costaTorusProjection z.val)) :
    ∃ limit : CostaActualLocalLiftBall a r →ᵇ CostaWeightScaleJet,
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Tendsto (fun n => costaActualLocalJetMap hHM α (ε (ψ n))
          (hε (ψ n)) (u (ψ n)) a r (hinside (ψ n))) atTop (𝓝 limit) := by
  have hclosed : IsCompact (closedBall a r) := isCompact_closedBall _ _
  letI : CompactSpace (CostaActualLocalLiftBall a r) := isCompact_iff_compactSpace.mp hclosed
  have hEquicont : Equicontinuous (fun n z =>
      costaActualLocalJetField hHM α (ε n) (hε n) (u n) a r (hinside n) z) :=
    costa_actual_local_jet_fields_equicontinuous hHM α hα a r hr hchart ε hε u hu c hc
      hinside hweight
  have hcontinuous (n : ℕ) : Continuous (costaActualLocalJetField hHM α
      (ε n) (hε n) (u n) a r (hinside n)) :=
    costaActualLocalJetField_continuous hHM α (ε n) (hε n) (u n) a r (hinside n)
  let toBCF (n : ℕ) : CostaActualLocalLiftBall a r →ᵇ CostaWeightScaleJet :=
    costaActualLocalJetMap hHM α (ε n) (hε n) (u n) a r (hinside n)
  let A : Set (CostaActualLocalLiftBall a r →ᵇ CostaWeightScaleJet) := Set.range toBCF
  have hAequicont : Equicontinuous ((↑) : A → CostaActualLocalLiftBall a r → CostaWeightScaleJet) := by
    have hBCFequicont : Equicontinuous (fun n z => toBCF n z) := by
      simpa [toBCF, costaActualLocalJetMap] using hEquicont
    let preimage : A → ℕ := fun f => Classical.choose (Set.mem_range.mp f.property)
    have hpreimage (f : A) : toBCF (preimage f) = f.val :=
      Classical.choose_spec (Set.mem_range.mp f.property)
    have hAequicont' : Equicontinuous (fun f : A => fun z => toBCF (preimage f) z) :=
      hBCFequicont.comp preimage
    have heq : (fun f : A => fun z => toBCF (preimage f) z) = fun f z => f.val z := by
      funext f z
      exact congrArg (fun g : CostaActualLocalLiftBall a r →ᵇ CostaWeightScaleJet => g z)
        (hpreimage f)
    rw [← heq]
    exact hAequicont'
  let W : ℝ := 3 * costaArticleScaleRadius hHM
  let C : ℝ := 1 / c
  let M : ℝ := W + 1 + C
  have hW : 0 ≤ W := by dsimp [W]; positivity [costaArticleScaleRadius_pos hHM]
  have hC : 0 ≤ C := by dsimp [C]; positivity [hc]
  have hrange : ∀ (f : CostaActualLocalLiftBall a r →ᵇ CostaWeightScaleJet)
      (z : CostaActualLocalLiftBall a r), f ∈ A →
        f z ∈ Metric.closedBall (0 : CostaWeightScaleJet) M := by
    intro f z hf
    rcases Set.mem_range.mp hf with ⟨n, rfl⟩
    have hbound := costaActualLocalJetField_norm_bound hHM α (ε n) (hε n) (u n)
      a r (hinside n) (hu n) c hc hweight z
    change dist (costaActualLocalJetField hHM α (ε n) (hε n)
      (u n) a r (hinside n) z) 0 ≤ M
    calc
      dist (costaActualLocalJetField hHM α (ε n) (hε n)
          (u n) a r (hinside n) z) 0 =
          ‖costaActualLocalJetField hHM α (ε n) (hε n)
            (u n) a r (hinside n) z‖ := by
              calc
                _ = ‖costaActualLocalJetField hHM α (ε n) (hε n)
                    (u n) a r (hinside n) z - 0‖ :=
                      dist_eq_norm (costaActualLocalJetField hHM α (ε n) (hε n)
                        (u n) a r (hinside n) z) (0 : CostaWeightScaleJet)
                _ = _ := congrArg norm (sub_zero
                  (costaActualLocalJetField hHM α (ε n) (hε n) (u n) a r (hinside n) z))
      _ ≤ 3 * costaArticleScaleRadius hHM + 1 + 1 / c := hbound
      _ = M := by simp [M, W, C]
  letI : ProperSpace CostaWeightScaleJet := FiniteDimensional.proper ℝ CostaWeightScaleJet
  have hballCompact : IsCompact (Metric.closedBall (0 : CostaWeightScaleJet) M) :=
    isCompact_closedBall _ _
  have hclosure : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : CostaWeightScaleJet) M)
      hballCompact A hrange hAequicont
  have hmem (n : ℕ) : toBCF n ∈ closure (Set.range toBCF) :=
    subset_closure ⟨n, rfl⟩
  obtain ⟨limit, _, ψ, hψ, hlim⟩ :=
    hclosure.tendsto_subseq (x := fun n => toBCF n) hmem
  refine ⟨limit, ψ, hψ, ?_⟩
  simpa only [Function.comp_def, toBCF] using hlim

/-- On the interior of the fixed ball, the uniform subsequential limit of actual
value-gradient-Hessian jets has the displayed gradient and Hessian as its
actual first and second derivatives. -/
theorem costa_actual_local_jet_limit_has_derivatives
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hα : 0 < (α : ℝ)) (a : ℂ) (r : ℝ) (hr : 0 < r) (hchart : r ≤ 1 / 8)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1) (c : ℝ) (hc : 0 < c)
    (hinside : ∀ n, ∀ z : CostaActualLocalLiftBall a r,
      z.val ∈ costaPhysicalHoleInteriorLift (ε n))
    (hweight : ∀ z : CostaActualLocalLiftBall a r,
      c ≤ costaArticleSaddleWeight hHM (costaTorusProjection z.val)) :
    ∃ limit : CostaActualLocalLiftBall a r →ᵇ CostaWeightScaleJet,
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Tendsto (fun n => costaActualLocalJetMap hHM α (ε (ψ n))
          (hε (ψ n)) (u (ψ n)) a r (hinside (ψ n))) atTop (𝓝 limit) ∧
        (∀ x ∈ Metric.ball a r,
          HasFDerivAt (costaActualLocalJetLimitValue a r limit)
            (costaActualLocalJetLimitGradient a r limit x) x) ∧
        (∀ x ∈ Metric.ball a r,
          HasFDerivAt (costaActualLocalJetLimitGradient a r limit)
            (costaActualLocalJetLimitHessian a r limit x) x) := by
  obtain ⟨limit, ψ, hψ, hlim⟩ :=
    costa_actual_local_jet_uniform_subsequence_of_inside hHM α hα a r hr hchart
      ε hε u hu c hc hinside hweight
  let K := CostaActualLocalLiftBall a r
  let s : Set ℂ := Metric.ball a r
  let embed : s → K := fun x => ⟨x.val, Metric.ball_subset_closedBall x.property⟩
  let toBCF (n : ℕ) : K →ᵇ CostaWeightScaleJet :=
    costaActualLocalJetMap hHM α (ε (ψ n)) (hε (ψ n)) (u (ψ n)) a r
      (hinside (ψ n))
  have hlim' : Tendsto toBCF atTop (𝓝 limit) := by
    simpa only [toBCF] using hlim
  have hjetUniform : TendstoUniformly (fun n z => toBCF n z)
      (fun z => limit z) atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim'
  have hvalueK : TendstoUniformly (fun n z => (toBCF n z).1)
      (fun z => (limit z).1) atTop :=
    uniformContinuous_fst.comp_tendstoUniformly hjetUniform
  have hgradientK : TendstoUniformly (fun n z => (toBCF n z).2.1)
      (fun z => (limit z).2.1) atTop :=
    (uniformContinuous_fst.comp uniformContinuous_snd).comp_tendstoUniformly hjetUniform
  have hhessianK : TendstoUniformly (fun n z => (toBCF n z).2.2)
      (fun z => (limit z).2.2) atTop :=
    (uniformContinuous_snd.comp uniformContinuous_snd).comp_tendstoUniformly hjetUniform
  let S (n : ℕ) := costaPhysicalHoleInteriorLift (ε (ψ n))
  let π (n : ℕ) := costaPhysicalHoleInteriorReading (ε (ψ n))
  let w (n : ℕ) := costaPhysicalHoleWeight hHM (ε (ψ n))
  let H (n : ℕ) := scaledLocalHolderToContinuous α (w n)
    (costaPhysicalHoleWeight_pos hHM (ε (ψ n)) (hε (ψ n))) (u (ψ n)).val.2.2
  let q (n : ℕ) (x : s) : CostaPhysicalHoleCarrier (ε (ψ n)) :=
    π n ⟨x.val, hinside (ψ n) (embed x)⟩
  let value (n : ℕ) : ℂ → ℝ := openLiftReading (S n) (π n)
    (localWeightedHolderScalarMultiplier (w n) (u (ψ n)).val.1)
  let gradient (n : ℕ) : ℂ → CostaRescaledGradientCLM :=
    openLiftReading (S n) (π n) (u (ψ n)).val.2.1
  let hessian (n : ℕ) : ℂ → CostaRescaledHessianCLM :=
    openLiftReading (S n) (π n) (H n)
  have hfield (n : ℕ) (x : s) :
      costaActualLocalJetField hHM α (ε (ψ n)) (hε (ψ n)) (u (ψ n)) a r
          (hinside (ψ n)) (embed x) =
        (value n x.val, (gradient n x.val, hessian n x.val)) := by
    change (costaWeightedSourceValueContinuousOperator hHM (ε (ψ n))
        (hε (ψ n)) α (u (ψ n)) (q n x),
      ((u (ψ n)).val.2.1 (q n x), H n (q n x))) = _
    apply Prod.ext
    · change costaWeightedSourceValueContinuousOperator hHM (ε (ψ n))
        (hε (ψ n)) α (u (ψ n)) (q n x) = value n x.val
      rw [costaWeightedSourceValueContinuousOperator_apply,
        localWeightedHolderScalarMultiplier_apply, smul_eq_mul]
      exact (openLiftReading_mem (S n) (π n)
        (localWeightedHolderScalarMultiplier (w n) (u (ψ n)).val.1)
        ⟨x.val, hinside (ψ n) (embed x)⟩).symm
    · apply Prod.ext
      · change (u (ψ n)).val.2.1 (q n x) = gradient n x.val
        exact (openLiftReading_mem (S n) (π n) (u (ψ n)).val.2.1
          ⟨x.val, hinside (ψ n) (embed x)⟩).symm
      · change H n (q n x) = hessian n x.val
        exact (openLiftReading_mem (S n) (π n) (H n)
          ⟨x.val, hinside (ψ n) (embed x)⟩).symm
  have hvalueSeqEq : (fun (n : ℕ) (x : s) => value n x.val) =
      (fun n x => (toBCF n (embed x)).1) := by
    funext n x
    change value n x.val =
      (costaActualLocalJetField hHM α (ε (ψ n)) (hε (ψ n)) (u (ψ n)) a r
        (hinside (ψ n)) (embed x)).1
    exact (congrArg Prod.fst (hfield n x)).symm
  have hgradientSeqEq : (fun (n : ℕ) (x : s) => gradient n x.val) =
      (fun n x => (toBCF n (embed x)).2.1) := by
    funext n x
    change gradient n x.val =
      (costaActualLocalJetField hHM α (ε (ψ n)) (hε (ψ n)) (u (ψ n)) a r
        (hinside (ψ n)) (embed x)).2.1
    exact (congrArg (fun z : CostaWeightScaleJet => z.2.1) (hfield n x)).symm
  have hhessianSeqEq : (fun (n : ℕ) (x : s) => hessian n x.val) =
      (fun n x => (toBCF n (embed x)).2.2) := by
    funext n x
    change hessian n x.val =
      (costaActualLocalJetField hHM α (ε (ψ n)) (hε (ψ n)) (u (ψ n)) a r
        (hinside (ψ n)) (embed x)).2.2
    exact (congrArg (fun z : CostaWeightScaleJet => z.2.2) (hfield n x)).symm
  have hvalueLimEq : (fun x : s => costaActualLocalJetLimitValue a r limit x.val) =
      (fun x => (limit (embed x)).1) := by
    funext x
    simp [costaActualLocalJetLimitValue, embed]
  have hgradientLimEq :
    (fun x : s => costaActualLocalJetLimitGradient a r limit x.val) =
        (fun x => (limit (embed x)).2.1) := by
    funext x
    simp [costaActualLocalJetLimitGradient, embed]
  have hhessianLimEq :
    (fun x : s => costaActualLocalJetLimitHessian a r limit x.val) =
        (fun x => (limit (embed x)).2.2) := by
    funext x
    simp [costaActualLocalJetLimitHessian, embed]
  have hvalueActual : TendstoUniformly (fun (n : ℕ) (x : s) => value n x.val)
      (fun x => costaActualLocalJetLimitValue a r limit x.val) atTop := by
    rw [hvalueSeqEq, hvalueLimEq]
    exact hvalueK.comp embed
  have hgradientActual : TendstoUniformly (fun (n : ℕ) (x : s) => gradient n x.val)
      (fun x => costaActualLocalJetLimitGradient a r limit x.val) atTop := by
    rw [hgradientSeqEq, hgradientLimEq]
    exact hgradientK.comp embed
  have hhessianActual : TendstoUniformly (fun (n : ℕ) (x : s) => hessian n x.val)
      (fun x => costaActualLocalJetLimitHessian a r limit x.val) atTop := by
    rw [hhessianSeqEq, hhessianLimEq]
    exact hhessianK.comp embed
  have hs : IsOpen s := by
    dsimp [s]
    exact isOpen_ball
  have hvalueOn : TendstoUniformlyOn value
      (costaActualLocalJetLimitValue a r limit) atTop s :=
    (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe).2 hvalueActual
  have hgradientOn : TendstoUniformlyOn gradient
      (costaActualLocalJetLimitGradient a r limit) atTop s :=
    (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe).2 hgradientActual
  have hhessianOn : TendstoUniformlyOn hessian
      (costaActualLocalJetLimitHessian a r limit) atTop s :=
    (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe).2 hhessianActual
  have hfirst (n : ℕ) (x : ℂ) (hx : x ∈ s) :
      HasFDerivAt (value n) (gradient n x) x := by
    have hxinside : x ∈ S n := hinside (ψ n) (embed ⟨x, hx⟩)
    have hderiv := weightedOpenC2Graph_first_derivative α (w n)
      (costaPhysicalHoleWeight_pos hHM (ε (ψ n)) (hε (ψ n))) (S n) (π n)
      (u (ψ n)) ⟨x, hxinside⟩
    have hread := openLiftReading_mem (S n) (π n) (u (ψ n)).val.2.1
      ⟨x, hxinside⟩
    change HasFDerivAt
      (openLiftReading (S n) (π n)
        (localWeightedHolderScalarMultiplier (w n) (u (ψ n)).val.1))
      (openLiftReading (S n) (π n) (u (ψ n)).val.2.1 x) x
    rw [hread]
    exact hderiv
  have hsecond (n : ℕ) (x : ℂ) (hx : x ∈ s) :
      HasFDerivAt (gradient n) (hessian n x) x := by
    have hxinside : x ∈ S n := hinside (ψ n) (embed ⟨x, hx⟩)
    have hderiv := weightedOpenC2Graph_second_derivative α (w n)
      (costaPhysicalHoleWeight_pos hHM (ε (ψ n)) (hε (ψ n))) (S n) (π n)
      (u (ψ n)) ⟨x, hxinside⟩
    have hread := openLiftReading_mem (S n) (π n) (H n) ⟨x, hxinside⟩
    change HasFDerivAt (openLiftReading (S n) (π n) (u (ψ n)).val.2.1)
      (openLiftReading (S n) (π n) (H n) x) x
    rw [hread]
    exact hderiv
  have hvaluePoint (x : ℂ) (hx : x ∈ s) :
      Tendsto (fun n => value n x) atTop
        (𝓝 (costaActualLocalJetLimitValue a r limit x)) :=
    hvalueOn.tendsto_at hx
  have hgradientPoint (x : ℂ) (hx : x ∈ s) :
      Tendsto (fun n => gradient n x) atTop
        (𝓝 (costaActualLocalJetLimitGradient a r limit x)) :=
    hgradientOn.tendsto_at hx
  refine ⟨limit, ψ, hψ, hlim, ?_, ?_⟩
  · intro x hx
    exact hasFDerivAt_of_tendstoUniformlyOn hs hgradientOn hfirst hvaluePoint hx
  · intro x hx
    exact hasFDerivAt_of_tendstoUniformlyOn hs hhessianOn hsecond hgradientPoint hx

/-- On the tail supplied by a positive-weight away limit, every normalized
actual Costa source sequence has a subsequence converging locally in its full
value-gradient-Hessian jet, with the limit retaining both derivative
identities. The tail shift discharges the eventual moving-domain containment
without changing the source or the hole parameter. -/
theorem costa_positive_away_limit_actual_sources_have_local_C2_limit
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hα : 0 < (α : ℝ))
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hεlim : Tendsto ε atTop (𝓝 0))
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (qLimit : CostaParameterTorus)
    (hqLimit : qLimit ≠ costaTorusProjection omega)
    (hscale : 0 < costaInvariantTorusSaddleScale qLimit) :
    ∃ a : ℂ, ∃ r c : ℝ, ∃ N : ℕ,
      costaTorusProjection a = qLimit ∧ 0 < r ∧ r ≤ 1 / 8 ∧ 0 < c ∧
      (∀ z : CostaActualLocalLiftBall a r,
        c ≤ costaArticleSaddleWeight hHM (costaTorusProjection z.val)) ∧
      ∃ hinside : ∀ n, ∀ z : CostaActualLocalLiftBall a r,
        z.val ∈ costaPhysicalHoleInteriorLift (ε (n + N)),
      ∃ limit : CostaActualLocalLiftBall a r →ᵇ CostaWeightScaleJet,
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Tendsto (fun n => costaActualLocalJetMap hHM α
          (ε (ψ n + N)) (hε (ψ n + N)) (u (ψ n + N)) a r
          (hinside (ψ n))) atTop (𝓝 limit) ∧
        (∀ x ∈ Metric.ball a r,
          HasFDerivAt (costaActualLocalJetLimitValue a r limit)
            (costaActualLocalJetLimitGradient a r limit x) x) ∧
        (∀ x ∈ Metric.ball a r,
          HasFDerivAt (costaActualLocalJetLimitGradient a r limit)
            (costaActualLocalJetLimitHessian a r limit x) x) := by
  obtain ⟨a, r, c, ha, hr, hrle, hc, hinsideEventual, hweight⟩ :=
    costa_positive_away_limit_has_uniform_lifted_ball hHM qLimit hqLimit hscale ε hεlim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hinsideEventual
  let hinside : ∀ n, ∀ z : CostaActualLocalLiftBall a r,
      z.val ∈ costaPhysicalHoleInteriorLift (ε (n + N)) := by
    intro n z
    exact hN (n + N) (by omega) z
  let ε' : ℕ → ℝ := fun n => ε (n + N)
  have hε' : ∀ n, 0 < ε' n := fun n => hε (n + N)
  let u' : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε' n) (hε' n) α :=
    fun n => u (n + N)
  have hu' : ∀ n, ‖u' n‖ ≤ 1 := fun n => hu (n + N)
  obtain ⟨limit, ψ, hψ, hlim, hfirst, hsecond⟩ :=
    costa_actual_local_jet_limit_has_derivatives hHM α hα a r hr hrle
      ε' hε' u' hu' c hc hinside hweight
  refine ⟨a, r, c, N, ha, hr, hrle, hc, hweight, hinside, limit, ψ, hψ,
    ?_, hfirst, hsecond⟩
  simpa [ε', u'] using hlim

end SteklovLean.Costa
