module

public import SteklovLean.Costa.RescaledExteriorBoundaryGradientTrace
public import SteklovLean.Costa.SaddleAngularProfile

@[expose] public section

/-! One-sided radial C¹ regularity of the limiting exterior value at the
unit circle, derived from the actual exterior value and gradient limits. -/

noncomputable section
set_option maxHeartbeats 10000000

namespace SteklovLean.Costa

open Filter Topology
open Set
open scoped BoundedContinuousFunction NNReal

def costaRescaledExteriorValueAtRadius
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (y : ℂ) (hy : ‖y‖ = 1) (r : ℝ) (hr : 1 < r) : ℝ :=
  costaRescaledExteriorLimitValue Lv ⟨r • y, by
    change 1 < ‖(r : ℂ) * y‖
    have hrpos : 0 < r := by linarith
    have hrNorm : ‖(r : ℂ)‖ = r := RCLike.norm_of_nonneg hrpos.le
    rw [norm_mul, hrNorm, hy, mul_one]
    exact hr⟩

def costaRescaledExteriorBoundaryGradientAtRadius
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (y : ℂ) (hy : ‖y‖ = 1) (r : ℝ) (hr : 1 < r) : CostaRescaledGradientCLM :=
  costaRescaledExteriorLimitGradient Lg ⟨r • y, by
    change 1 < ‖(r : ℂ) * y‖
    have hrpos : 0 < r := by linarith
    have hrNorm : ‖(r : ℂ)‖ = r := RCLike.norm_of_nonneg hrpos.le
    rw [norm_mul, hrNorm, hy, mul_one]
    exact hr⟩

theorem costaRescaledExteriorLimitValue_segment_bound
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (hderivExterior : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitValue Lv ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitGradient Lg ⟨z, hz⟩) z)
    (C : ℝ) (hbound : ∀ z,
      ‖costaRescaledExteriorLimitGradient Lg z‖ ≤ C)
    (x₀ x₁ : ℂ) (hsegment : ∀ z ∈ segment ℝ x₀ x₁, 1 < ‖z‖) :
    ‖costaRescaledExteriorLimitValue Lv
        ⟨x₁, hsegment x₁ (right_mem_segment ℝ x₀ x₁)⟩ -
      costaRescaledExteriorLimitValue Lv
        ⟨x₀, hsegment x₀ (left_mem_segment ℝ x₀ x₁)⟩‖ ≤ C * ‖x₁ - x₀‖ := by
  let f : ℂ → ℝ := fun z => if hz : 1 < ‖z‖ then
    costaRescaledExteriorLimitValue Lv ⟨z, hz⟩ else 0
  have hderiv (z : ℂ) (hz : z ∈ segment ℝ x₀ x₁) : DifferentiableAt ℝ f z := by
    have h := hderivExterior z (hsegment z hz)
    simpa [f] using h.differentiableAt
  have hderivBound (z : ℂ) (hz : z ∈ segment ℝ x₀ x₁) : ‖fderiv ℝ f z‖ ≤ C := by
    have hexterior := hsegment z hz
    have h := hderivExterior z hexterior
    have hfd : fderiv ℝ f z = costaRescaledExteriorLimitGradient Lg ⟨z, hexterior⟩ := by
      simpa [f] using h.fderiv
    rw [hfd]
    exact hbound ⟨z, hexterior⟩
  have hmv := (convex_segment x₀ x₁).norm_image_sub_le_of_norm_fderiv_le
    hderiv hderivBound (left_mem_segment ℝ x₀ x₁)
      (right_mem_segment ℝ x₀ x₁)
  have hvalue₁ : f x₁ =
      costaRescaledExteriorLimitValue Lv
        ⟨x₁, hsegment x₁ (right_mem_segment ℝ x₀ x₁)⟩ := by
    change (if hz : 1 < ‖x₁‖ then _ else 0) = _
    rw [dite_eq_left (hsegment x₁ (right_mem_segment ℝ x₀ x₁))]
  have hvalue₀ : f x₀ =
      costaRescaledExteriorLimitValue Lv
        ⟨x₀, hsegment x₀ (left_mem_segment ℝ x₀ x₁)⟩ := by
    change (if hz : 1 < ‖x₀‖ then _ else 0) = _
    rw [dite_eq_left (hsegment x₀ (left_mem_segment ℝ x₀ x₁))]
  calc
    _ = ‖f x₁ - f x₀‖ := by rw [← hvalue₁, ← hvalue₀]
    _ ≤ C * ‖x₁ - x₀‖ := hmv

noncomputable def costaRescaledExteriorBoundaryValueTrace
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (hderivExterior : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitValue Lv ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitGradient Lg ⟨z, hz⟩) z)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z,
      ‖costaRescaledExteriorLimitGradient Lg z‖ ≤ C)
    (y : {z : ℂ // ‖z‖ = 1}) : ℝ :=
  Classical.choose (costaRescaledExteriorLimitValue_radial_trace_dist_le
    Lv Lg hderivExterior C hC hbound y.val y.property)

/-- A global linear-growth bound on the exterior limit passes to its actual
radial boundary trace. The value estimate is taken at radii tending down to
one, while the gradient trace controls the distance to the selected boundary
value. -/
theorem costaRescaledExteriorBoundaryValueTrace_abs_le
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (hderivExterior : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitValue Lv ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitGradient Lg ⟨z, hz⟩) z)
    (Cgrad : ℝ) (hCgrad : 0 ≤ Cgrad)
    (hgradientBound : ∀ z,
      ‖costaRescaledExteriorLimitGradient Lg z‖ ≤ Cgrad)
    (Cvalue : ℝ)
    (hvalueGrowth : ∀ z,
      |costaRescaledExteriorLimitValue Lv z| ≤ Cvalue * ‖z.1‖)
    (y : {z : ℂ // ‖z‖ = 1}) :
    |costaRescaledExteriorBoundaryValueTrace
      Lv Lg hderivExterior Cgrad hCgrad hgradientBound y| ≤ Cvalue := by
  let htraceExists := costaRescaledExteriorLimitValue_radial_trace_dist_le
    Lv Lg hderivExterior Cgrad hCgrad hgradientBound y.val y.property
  let trace : ℝ := Classical.choose htraceExists
  have htraceEq : costaRescaledExteriorBoundaryValueTrace
      Lv Lg hderivExterior Cgrad hCgrad hgradientBound y = trace := rfl
  have htraceSpec := Classical.choose_spec htraceExists
  let radii : ℕ → ℝ := costaExteriorTraceRadius
  have hradii : Tendsto radii atTop (𝓝 1) := by
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
      tendsto_const_nhds
    have hinv := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    change Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1)
    simpa using hconst.add hinv
  have hdelta : Tendsto (fun n => radii n - 1) atTop (𝓝 0) := by
    have h := hradii.sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    simpa using h
  have hradiusPos (n : ℕ) : 0 < radii n :=
    lt_trans zero_lt_one (costaExteriorTraceRadius_gt_one n)
  have hradiusNorm (n : ℕ) : ‖(radii n : ℂ)‖ = radii n :=
    RCLike.norm_of_nonneg (hradiusPos n).le
  have hradiusPointNorm (n : ℕ) : ‖(radii n : ℂ) * y.val‖ = radii n := by
    rw [norm_mul, hradiusNorm n, y.property, mul_one]
  have hradiusPointExterior (n : ℕ) : 1 < ‖(radii n : ℂ) * y.val‖ := by
    rw [hradiusPointNorm n]
    exact costaExteriorTraceRadius_gt_one n
  let radiusPoint : ℕ → CostaRescaledExteriorPoint := fun n =>
    ⟨radii n • y.val, by
      change 1 < ‖(radii n : ℂ) * y.val‖
      exact hradiusPointExterior n⟩
  have hradiusPointValue (n : ℕ) :
      costaRescaledExteriorLimitValue Lv (radiusPoint n) =
        costaRescaledExteriorLimitValue Lv
          ⟨radii n • y.val, hradiusPointExterior n⟩ := rfl
  have hvalues : Tendsto
      (fun n => costaRescaledExteriorLimitValue Lv (radiusPoint n))
      atTop (𝓝 trace) := by
    change Tendsto (fun n => costaRescaledExteriorLimitValue Lv
      ⟨radii n • y.val, by
        change 1 < ‖(radii n : ℂ) * y.val‖
        exact hradiusPointExterior n⟩) atTop (𝓝 trace)
    exact htraceSpec.1
  have habsValues : Tendsto
      (fun n => |costaRescaledExteriorLimitValue Lv (radiusPoint n)|)
      atTop (𝓝 |trace|) :=
    continuous_abs.continuousAt.tendsto.comp hvalues
  have hvalueBound : ∀ n,
      |costaRescaledExteriorLimitValue Lv (radiusPoint n)| ≤ Cvalue * radii n := by
    intro n
    have h := hvalueGrowth (radiusPoint n)
    have hnorm : ‖(radiusPoint n).1‖ = radii n := by
      change ‖(radii n : ℂ) * y.val‖ = radii n
      exact hradiusPointNorm n
    simpa [hnorm] using h
  have htraceDistance : ∀ n,
      dist (costaRescaledExteriorLimitValue Lv (radiusPoint n)) trace ≤
        Cgrad * (radii n - 1) := by
    intro n
    have h := htraceSpec.2 (radii n) (costaExteriorTraceRadius_gt_one n)
    simpa [radiusPoint] using h
  have hpointwise : ∀ n,
      |trace| ≤ Cvalue * radii n + Cgrad * (radii n - 1) := by
    intro n
    let value := costaRescaledExteriorLimitValue Lv
      (radiusPoint n)
    have htriangle : |trace| ≤ |value| + dist value trace := by
      calc
        |trace| = |(trace - value) + value| := by congr 1 <;> ring
        _ ≤ |trace - value| + |value| := abs_add_le _ _
        _ = |value - trace| + |value| := by rw [abs_sub_comm]
        _ = |value| + dist value trace := by
          rw [Real.dist_eq]
          ring
    calc
      |trace| ≤ |value| + dist value trace := htriangle
      _ ≤ Cvalue * radii n + Cgrad * (radii n - 1) :=
        add_le_add (by simpa [value] using hvalueBound n)
          (by simpa [value] using htraceDistance n)
  have hright : Tendsto
      (fun n => Cvalue * radii n + Cgrad * (radii n - 1))
      atTop (𝓝 Cvalue) := by
    simpa using (tendsto_const_nhds.mul hradii).add
      (tendsto_const_nhds.mul hdelta)
  have hleft : Tendsto (fun _ : ℕ => |trace|) atTop (𝓝 |trace|) :=
    tendsto_const_nhds
  have hbound : |trace| ≤ Cvalue :=
    le_of_tendsto_of_tendsto' hleft hright hpointwise
  simpa [htraceEq] using hbound

/-- The canonical radial boundary trace inherits the article character from
the glued exterior value field. The proof compares both traces along the same
canonical radii above the unit circle, where the exact exterior action holds. -/
theorem costaRescaledExteriorBoundaryValueTrace_article_action
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (hderivExterior : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitValue Lv ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitGradient Lg ⟨z, hz⟩) z)
    (C : ℝ) (hC : 0 ≤ C)
    (hgradientBound : ∀ z,
      ‖costaRescaledExteriorLimitGradient Lg z‖ ≤ C)
    (harticle : ∀ e z, costaRescaledExteriorLimitValue Lv
      ⟨costaPhysicalHolePlaneIsometry e z.1, by
        rw [(costaPhysicalHolePlaneIsometry e).norm_map]
        exact z.2⟩ = costaArticleCharacter e *
          costaRescaledExteriorLimitValue Lv z) :
    ∀ e y, costaRescaledExteriorBoundaryValueTrace
      Lv Lg hderivExterior C hC hgradientBound
      ⟨costaPhysicalHolePlaneIsometry e y.val, by
        rw [(costaPhysicalHolePlaneIsometry e).norm_map]
        exact y.property⟩ = costaArticleCharacter e *
          costaRescaledExteriorBoundaryValueTrace
            Lv Lg hderivExterior C hC hgradientBound y := by
  intro e y
  let A := costaPhysicalHolePlaneIsometry e
  let yA : {z : ℂ // ‖z‖ = 1} := ⟨A y.val, by
    rw [A.norm_map]
    exact y.property⟩
  let traceY := costaRescaledExteriorBoundaryValueTrace
    Lv Lg hderivExterior C hC hgradientBound y
  let traceYA := costaRescaledExteriorBoundaryValueTrace
    Lv Lg hderivExterior C hC hgradientBound yA
  have htraceY : ∀ r : ℝ, ∀ hr : 1 < r,
      dist (costaRescaledExteriorLimitValue Lv ⟨r • y.val, by
        change 1 < ‖(r : ℂ) * y.val‖
        have hrpos : 0 < r := by linarith
        have hrNorm : ‖(r : ℂ)‖ = r := RCLike.norm_of_nonneg hrpos.le
        rw [norm_mul, hrNorm, y.property, mul_one]
        exact hr⟩) traceY ≤ C * (r - 1) := by
    intro r hr
    have h := (Classical.choose_spec
      (costaRescaledExteriorLimitValue_radial_trace_dist_le
        Lv Lg hderivExterior C hC hgradientBound y.val y.property)).2 r hr
    simpa [traceY, costaRescaledExteriorBoundaryValueTrace] using h
  have htraceYA : ∀ r : ℝ, ∀ hr : 1 < r,
      dist (costaRescaledExteriorLimitValue Lv ⟨r • yA.val, by
        change 1 < ‖(r : ℂ) * yA.val‖
        have hrpos : 0 < r := by linarith
        have hrNorm : ‖(r : ℂ)‖ = r := RCLike.norm_of_nonneg hrpos.le
        rw [norm_mul, hrNorm, yA.property, mul_one]
        exact hr⟩) traceYA ≤ C * (r - 1) := by
    intro r hr
    have h := (Classical.choose_spec
      (costaRescaledExteriorLimitValue_radial_trace_dist_le
        Lv Lg hderivExterior C hC hgradientBound yA.val yA.property)).2 r hr
    simpa [traceYA, costaRescaledExteriorBoundaryValueTrace] using h
  have hcharMul (v w : ℝ) :
      dist (costaArticleCharacter e * v) (costaArticleCharacter e * w) =
        dist v w := by
    rcases costaArticleCharacter_sign e with hsign | hsign <;> simp [hsign]
  let radii : ℕ → ℝ := costaExteriorTraceRadius
  have hradii : Tendsto radii atTop (𝓝 1) := by
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
      tendsto_const_nhds
    have hinv := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    change Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1)
    simpa using hconst.add hinv
  have hdelta : Tendsto (fun n => radii n - 1) atTop (𝓝 0) := by
    have h := hradii.sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    simpa using h
  have hupper : Tendsto (fun n => 2 * C * (radii n - 1)) atTop (𝓝 0) := by
    simpa [mul_assoc] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 * C : ℝ)) atTop (𝓝 (2 * C))).mul hdelta
  have hdist (n : ℕ) :
      dist traceYA (costaArticleCharacter e * traceY) ≤
        2 * C * (radii n - 1) := by
    let r := radii n
    have hr : 1 < r := costaExteriorTraceRadius_gt_one n
    have hradpos : 0 < r := lt_trans zero_lt_one hr
    have hradnorm : ‖(r : ℂ)‖ = r := RCLike.norm_of_nonneg hradpos.le
    have hpointY : 1 < ‖(r : ℂ) * y.val‖ := by
      rw [norm_mul, hradnorm, y.property, mul_one]
      exact hr
    have hpointYA : 1 < ‖(r : ℂ) * yA.val‖ := by
      rw [norm_mul, hradnorm, yA.property, mul_one]
      exact hr
    have hA_smul : A ((r : ℂ) * y.val) = (r : ℂ) * yA.val := by
      change A (r • y.val) = r • A y.val
      exact map_smul A r y.val
    have hvalueAction : costaRescaledExteriorLimitValue Lv
        ⟨(r : ℂ) * yA.val, hpointYA⟩ =
          costaArticleCharacter e * costaRescaledExteriorLimitValue Lv
            ⟨(r : ℂ) * y.val, hpointY⟩ := by
      let z : CostaRescaledExteriorPoint := ⟨(r : ℂ) * y.val, hpointY⟩
      have h := harticle e z
      change costaRescaledExteriorLimitValue Lv
          ⟨A ((r : ℂ) * y.val), by simpa [A] using hpointY⟩ = _ at h
      have hpointEq :
          (⟨A ((r : ℂ) * y.val), by simpa [A] using hpointY⟩ :
            CostaRescaledExteriorPoint) =
          (⟨(r : ℂ) * yA.val, hpointYA⟩ : CostaRescaledExteriorPoint) := by
        apply Subtype.ext
        exact hA_smul
      rw [hpointEq] at h
      exact h
    have hnearYA := htraceYA r hr
    have hnearY := htraceY r hr
    have hnearYA' : dist traceYA
        (costaRescaledExteriorLimitValue Lv ⟨(r : ℂ) * yA.val, hpointYA⟩) ≤
          C * (r - 1) := by
      simpa [dist_comm] using hnearYA
    have hnearY' : dist (costaArticleCharacter e *
        costaRescaledExteriorLimitValue Lv ⟨(r : ℂ) * y.val, hpointY⟩)
        (costaArticleCharacter e * traceY) ≤ C * (r - 1) := by
      rw [hcharMul]
      simpa [dist_comm] using hnearY
    calc
      dist traceYA (costaArticleCharacter e * traceY) ≤
          dist traceYA (costaRescaledExteriorLimitValue Lv
              ⟨(r : ℂ) * yA.val, hpointYA⟩) +
            dist (costaRescaledExteriorLimitValue Lv
              ⟨(r : ℂ) * yA.val, hpointYA⟩)
              (costaArticleCharacter e * traceY) := dist_triangle _ _ _
      _ ≤ dist traceYA (costaRescaledExteriorLimitValue Lv
              ⟨(r : ℂ) * yA.val, hpointYA⟩) +
            (dist (costaRescaledExteriorLimitValue Lv
                ⟨(r : ℂ) * yA.val, hpointYA⟩)
                (costaArticleCharacter e *
                  costaRescaledExteriorLimitValue Lv ⟨(r : ℂ) * y.val, hpointY⟩) +
             dist (costaArticleCharacter e *
                costaRescaledExteriorLimitValue Lv ⟨(r : ℂ) * y.val, hpointY⟩)
                (costaArticleCharacter e * traceY)) := by
          gcongr
          exact dist_triangle _ _ _
      _ = dist traceYA (costaRescaledExteriorLimitValue Lv
              ⟨(r : ℂ) * yA.val, hpointYA⟩) +
            0 + dist (costaArticleCharacter e *
                costaRescaledExteriorLimitValue Lv ⟨(r : ℂ) * y.val, hpointY⟩)
                (costaArticleCharacter e * traceY) := by rw [hvalueAction]; simp
      _ ≤ C * (r - 1) + C * (r - 1) := by
        simpa using add_le_add hnearYA' hnearY'
      _ = 2 * C * (r - 1) := by ring
  let d := dist traceYA (costaArticleCharacter e * traceY)
  have hconst : Tendsto (fun _ : ℕ => d) atTop (𝓝 d) := tendsto_const_nhds
  have htoZero : Tendsto (fun _ : ℕ => d) atTop (𝓝 0) := by
    apply squeeze_zero'
      (Filter.Eventually.of_forall fun _ => dist_nonneg)
      (Filter.Eventually.of_forall fun n => by simpa [d] using hdist n)
      hupper
  have hd : d = 0 := tendsto_nhds_unique hconst htoZero
  have htraceAction : traceYA = costaArticleCharacter e * traceY :=
    (dist_eq_zero.mp hd)
  simpa [traceY, traceYA,
    costaRescaledExteriorBoundaryValueTrace, A, yA] using htraceAction


def costaRescaledExteriorBoundaryValueRadialExtension
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (hderivExterior : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitValue Lv ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitGradient Lg ⟨z, hz⟩) z)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z,
      ‖costaRescaledExteriorLimitGradient Lg z‖ ≤ C)
    (y : {z : ℂ // ‖z‖ = 1}) (r : ℝ) : ℝ :=
  if hr : 1 < r then
    costaRescaledExteriorValueAtRadius Lv y.val y.property r hr
  else
    costaRescaledExteriorBoundaryValueTrace Lv Lg hderivExterior C hC hbound y

theorem costaRescaledExteriorValueRadialExtension_hasDerivAt
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (hderivExterior : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitValue Lv ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitGradient Lg ⟨z, hz⟩) z)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z,
      ‖costaRescaledExteriorLimitGradient Lg z‖ ≤ C)
    (y : {z : ℂ // ‖z‖ = 1}) (r : ℝ) (hr : 1 < r) :
    HasDerivAt
      (costaRescaledExteriorBoundaryValueRadialExtension
        Lv Lg hderivExterior C hC hbound y)
      ((costaRescaledExteriorBoundaryGradientAtRadius
        Lg y.val y.property r hr) y.val) r := by
  let exteriorValue : ℂ → ℝ := fun z => if hz : 1 < ‖z‖ then
    costaRescaledExteriorLimitValue Lv ⟨z, hz⟩ else 0
  let ray : ℝ → ℂ := fun s => (s : ℂ) * y.val
  have hcast : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 r := by
    convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_id r)
      using 1 <;> rfl
  have hray : HasDerivAt ray y.val r := by
    have h := hcast.mul_const y.val
    simpa [ray] using h
  have hrnorm : 1 < ‖(r : ℂ) * y.val‖ := by
    have hrpos : 0 < r := by linarith
    have hrNorm : ‖(r : ℂ)‖ = r := RCLike.norm_of_nonneg hrpos.le
    rw [norm_mul, hrNorm, y.property, mul_one]
    exact hr
  have hcomp : HasDerivAt (exteriorValue ∘ ray)
      ((costaRescaledExteriorBoundaryGradientAtRadius
        Lg y.val y.property r hr) y.val) r := by
    have h := (hderivExterior (r • y.val) (by simpa using hrnorm)).comp_hasDerivAt r hray
    simpa [exteriorValue, costaRescaledExteriorBoundaryGradientAtRadius] using h
  have hevent :
      (costaRescaledExteriorBoundaryValueRadialExtension
        Lv Lg hderivExterior C hC hbound y) =ᶠ[𝓝 r]
        (exteriorValue ∘ ray) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    change 1 < s at hs
    have hspos : 0 < s := by linarith
    have hsNorm : ‖(s : ℂ)‖ = s := RCLike.norm_of_nonneg hspos.le
    have hsnorm : 1 < ‖(s : ℂ) * y.val‖ := by
      rw [norm_mul, hsNorm, y.property, mul_one]
      exact hs
    change costaRescaledExteriorBoundaryValueRadialExtension
        Lv Lg hderivExterior C hC hbound y s = exteriorValue (ray s)
    change (if hs' : 1 < s then
        costaRescaledExteriorValueAtRadius Lv y.val y.property s hs'
      else costaRescaledExteriorBoundaryValueTrace
        Lv Lg hderivExterior C hC hbound y) = _
    simp only [dite_eq_left hs, exteriorValue, ray, dite_eq_left hsnorm]
    rfl
  exact hcomp.congr_of_eventuallyEq hevent

theorem costaRescaledExteriorBoundaryValueRadialExtension_hasDerivWithinAt
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Lh : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (hderivValue : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitValue Lv ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitGradient Lg ⟨z, hz⟩) z)
    (hderivGradient : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitGradient Lg ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitHessian Lh ⟨z, hz⟩) z)
    (C₀ C₁ : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hgradientBound : ∀ z,
      ‖costaRescaledExteriorLimitGradient Lg z‖ ≤ C₀)
    (hhessianBound : ∀ z,
      ‖costaRescaledExteriorLimitHessian Lh z‖ ≤ C₁)
    (y : {z : ℂ // ‖z‖ = 1}) :
    HasDerivWithinAt
      (costaRescaledExteriorBoundaryValueRadialExtension
        Lv Lg hderivValue C₀ hC₀ hgradientBound y)
      ((costaRescaledExteriorBoundaryGradientTrace
        Lg Lh hderivGradient C₁ hC₁ hhessianBound y) y.val)
      (Ici 1) 1 := by
  let f := costaRescaledExteriorBoundaryValueRadialExtension
    Lv Lg hderivValue C₀ hC₀ hgradientBound y
  let vtrace := costaRescaledExteriorBoundaryValueTrace
    Lv Lg hderivValue C₀ hC₀ hgradientBound y
  let gtrace := costaRescaledExteriorBoundaryGradientTrace
    Lg Lh hderivGradient C₁ hC₁ hhessianBound y
  have hvalueSpec := Classical.choose_spec
    (costaRescaledExteriorLimitValue_radial_trace_dist_le
      Lv Lg hderivValue C₀ hC₀ hgradientBound y.val y.property)
  have hvalueTrace :
      costaRescaledExteriorBoundaryValueTrace
        Lv Lg hderivValue C₀ hC₀ hgradientBound y = Classical.choose
        (costaRescaledExteriorLimitValue_radial_trace_dist_le
          Lv Lg hderivValue C₀ hC₀ hgradientBound y.val y.property) := rfl
  have hcont : ContinuousWithinAt f (Ioi 1) 1 := by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let δ : ℝ := ε / (C₀ + 1)
    have hden : 0 < C₀ + 1 := by linarith [hC₀]
    have hδ : 0 < δ := div_pos hε hden
    refine ⟨δ, hδ, ?_⟩
    intro r hr hdist
    change 1 < r at hr
    have hr' : 1 < r := hr
    have hrpos : 0 < r - 1 := by linarith
    have hrDist : dist r 1 = r - 1 := by
      rw [Real.dist_eq, abs_of_pos hrpos]
    have hnear : r - 1 < δ := by rw [← hrDist]; exact hdist
    have hnear' : r - 1 < ε / (C₀ + 1) := by simpa [δ] using hnear
    have hvalueBound : dist (f r) vtrace ≤ C₀ * (r - 1) := by
      have h := hvalueSpec.2 r hr'
      have hfr : f r = costaRescaledExteriorValueAtRadius Lv y.val y.property r hr' := by
        dsimp [f, costaRescaledExteriorBoundaryValueRadialExtension]
        rw [dite_eq_left hr']
      rw [hfr]
      change dist (costaRescaledExteriorValueAtRadius Lv y.val y.property r hr')
        (costaRescaledExteriorBoundaryValueTrace Lv Lg hderivValue C₀ hC₀ hgradientBound y) ≤ _
      rw [hvalueTrace]
      exact h
    have hcoef : C₀ ≤ C₀ + 1 := by linarith [hC₀]
    have hproduct := mul_le_mul_of_nonneg_right hcoef (le_of_lt hrpos)
    have hstrict := (lt_div_iff₀ hden).mp hnear'
    have hprofile1 : f 1 = vtrace := by
      dsimp [f, costaRescaledExteriorBoundaryValueRadialExtension, vtrace]
      rw [dite_eq_right (by norm_num : ¬ 1 < (1 : ℝ))]
    rw [hprofile1]
    calc
      dist (f r) vtrace ≤ C₀ * (r - 1) := hvalueBound
      _ ≤ (C₀ + 1) * (r - 1) := by nlinarith [hproduct]
      _ < ε := by nlinarith [hstrict]
  have hdiff : DifferentiableOn ℝ f (Ioi 1) := by
    intro r hr
    have h := costaRescaledExteriorValueRadialExtension_hasDerivAt
      Lv Lg hderivValue C₀ hC₀ hgradientBound y r hr
    exact h.differentiableAt.differentiableWithinAt
  have hderivLimit : Tendsto (fun r => deriv f r) (𝓝[>] 1) (𝓝 (gtrace y.val)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let δ : ℝ := ε / (C₁ + 1)
    have hden : 0 < C₁ + 1 := by linarith [hC₁]
    have hδ : 0 < δ := div_pos hε hden
    refine ⟨δ, hδ, ?_⟩
    intro r hr hdist
    change 1 < r at hr
    have hrpos : 0 < r - 1 := by linarith
    have hrDist : dist r 1 = r - 1 := by
      rw [Real.dist_eq, abs_of_pos hrpos]
    have hnear : r - 1 < δ := by rw [← hrDist]; exact hdist
    have hnear' : r - 1 < ε / (C₁ + 1) := by simpa [δ] using hnear
    have hradial := costaRescaledExteriorValueRadialExtension_hasDerivAt
      Lv Lg hderivValue C₀ hC₀ hgradientBound y r hr
    have hderivEq : deriv f r =
        costaRescaledExteriorBoundaryGradientAtRadius Lg y.val y.property r hr y.val := by
      exact hradial.deriv
    have hgradientTrace := costaRescaledExteriorLimitGradient_radial_trace_distance
      Lg Lh hderivGradient C₁ hhessianBound y.val y.property gtrace
      (Classical.choose_spec (costaRescaledExteriorLimitGradient_radial_trace_exists
        Lg Lh hderivGradient C₁ hC₁ hhessianBound y.val y.property)) r hr
    have heval :
        dist
          (costaRescaledExteriorBoundaryGradientAtRadius Lg y.val y.property r hr y.val)
          (gtrace y.val) ≤
        dist (costaRescaledExteriorBoundaryGradientAtRadius Lg y.val y.property r hr) gtrace := by
      have h := (ContinuousLinearMap.lipschitzWith_apply y.val).dist_le_mul
        (costaRescaledExteriorBoundaryGradientAtRadius Lg y.val y.property r hr) gtrace
      simpa [y.property] using h
    have hcoef : C₁ ≤ C₁ + 1 := by linarith [hC₁]
    have hproduct := mul_le_mul_of_nonneg_right hcoef (le_of_lt hrpos)
    have hstrict := (lt_div_iff₀ hden).mp hnear'
    rw [hderivEq, Real.dist_eq]
    calc
      dist
          (costaRescaledExteriorBoundaryGradientAtRadius Lg y.val y.property r hr y.val)
          (gtrace y.val) ≤
        dist (costaRescaledExteriorBoundaryGradientAtRadius Lg y.val y.property r hr) gtrace := heval
      _ ≤ C₁ * (r - 1) := hgradientTrace
      _ ≤ (C₁ + 1) * (r - 1) := by nlinarith [hproduct]
      _ < ε := by nlinarith [hstrict]
  exact hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hcont self_mem_nhdsWithin hderivLimit

theorem costaRescaledExteriorBoundaryValueTrace_continuous
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (hderivExterior : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitValue Lv ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitGradient Lg ⟨z, hz⟩) z)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z,
      ‖costaRescaledExteriorLimitGradient Lg z‖ ≤ C) :
    Continuous (costaRescaledExteriorBoundaryValueTrace
      Lv Lg hderivExterior C hC hbound) := by
  rw [continuous_iff_continuousAt]
  intro y
  rw [Metric.continuousAt_iff]
  intro ε hε
  let δ : ℝ := min (1 / 8) (ε / (20 * C + 1))
  have hδpos : 0 < δ := by
    dsimp [δ]
    positivity
  refine ⟨δ, hδpos, ?_⟩
  intro y' hy'
  let d : ℝ := dist (y'.val) (y.val)
  have hd_nonneg : 0 ≤ d := dist_nonneg
  have hd_lt : d < δ := hy'
  have hd_small : d ≤ 1 / 8 := le_of_lt (lt_of_lt_of_le hd_lt (min_le_left _ _))
  have hd_eps : d < ε / (20 * C + 1) := lt_of_lt_of_le hd_lt (min_le_right _ _)
  have htrace_y := Classical.choose_spec (costaRescaledExteriorLimitValue_radial_trace_dist_le
    Lv Lg hderivExterior C hC hbound y.val y.property)
  have htrace_y' := Classical.choose_spec (costaRescaledExteriorLimitValue_radial_trace_dist_le
    Lv Lg hderivExterior C hC hbound y'.val y'.property)
  by_cases hzero : d = 0
  · have hyEq : y' = y := Subtype.ext (dist_eq_zero.mp hzero)
    simpa [hyEq] using hε
  · have hd_pos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hzero)
    let R : ℝ := 1 + 4 * d
    have hRgt : 1 < R := by dsimp [R]; nlinarith
    have hRpos : 0 < R := lt_trans zero_lt_one hRgt
    have hseg : ∀ z ∈ segment ℝ (R • y.val) (R • y'.val), 1 < ‖z‖ := by
      intro z hz
      rw [segment_eq_image_lineMap] at hz
      rcases hz with ⟨t, ht, rfl⟩
      have hline : AffineMap.lineMap (R • y.val) (R • y'.val) t =
          R • ((1 - t) • y.val + t • y'.val) := by
        rw [AffineMap.lineMap_apply_module, smul_add, smul_smul, smul_smul]
        module
      rw [hline]
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ 1 := ht.2
      have hclose : ‖((1 - t) • y.val + t • y'.val) - y.val‖ ≤ d := by
        have hEq : ((1 - t) • y.val + t • y'.val) - y.val = t • (y'.val - y.val) := by
          module
        rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
        calc
          t * ‖y'.val - y.val‖ ≤ 1 * ‖y'.val - y.val‖ := by
            exact mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
          _ = d := by simp [d, dist_eq_norm]
      have hunity_lower : 1 - d ≤ ‖(1 - t) • y.val + t • y'.val‖ := by
        have h := norm_sub_norm_le y.val ((1 - t) • y.val + t • y'.val)
        rw [y.property] at h
        rw [norm_sub_rev] at h
        linarith
      have hscale : ‖(R : ℝ) • ((1 - t) • y.val + t • y'.val)‖ =
          R * ‖(1 - t) • y.val + t • y'.val‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRpos]
      rw [hscale]
      have hprod : 1 < R * (1 - d) := by
        dsimp [R]
        nlinarith [mul_nonneg hd_pos.le (by linarith : 0 ≤ 3 - 4 * d)]
      exact lt_of_lt_of_le hprod (mul_le_mul_of_nonneg_left hunity_lower hRpos.le)
    have hmid := costaRescaledExteriorLimitValue_segment_bound
      Lv Lg hderivExterior C hbound (R • y.val) (R • y'.val) hseg
    have hdistEndpoints : ‖R • y'.val - R • y.val‖ = R * d := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hRpos]
      have hdEq : dist y'.val y.val = ‖y'.val - y.val‖ := by rw [dist_eq_norm]
      change R * ‖y'.val - y.val‖ = R * dist y'.val y.val
      rw [← hdEq]
    have hmid' : dist
        (costaRescaledExteriorValueAtRadius Lv y'.val y'.property R hRgt)
        (costaRescaledExteriorValueAtRadius Lv y.val y.property R hRgt) ≤ C * (R * d) := by
      rw [dist_eq_norm]
      change ‖costaRescaledExteriorValueAtRadius Lv y'.val y'.property R hRgt -
        costaRescaledExteriorValueAtRadius Lv y.val y.property R hRgt‖ ≤ C * (R * d)
      rw [← hdistEndpoints]
      simpa [costaRescaledExteriorValueAtRadius] using hmid
    have hrad2' : dist
        (costaRescaledExteriorBoundaryValueTrace Lv Lg hderivExterior C hC hbound y')
        (costaRescaledExteriorValueAtRadius Lv y'.val y'.property R hRgt) ≤ C * (R - 1) := by
      rw [dist_comm]
      change dist
        (costaRescaledExteriorLimitValue Lv ⟨R • y'.val, _⟩)
        (Classical.choose (costaRescaledExteriorLimitValue_radial_trace_dist_le
          Lv Lg hderivExterior C hC hbound y'.val y'.property)) ≤ _
      exact htrace_y'.2 R hRgt
    have hrad1' : dist
        (costaRescaledExteriorValueAtRadius Lv y.val y.property R hRgt)
        (costaRescaledExteriorBoundaryValueTrace Lv Lg hderivExterior C hC hbound y) ≤ C * (R - 1) :=
      by
        change dist
          (costaRescaledExteriorLimitValue Lv ⟨R • y.val, _⟩)
          (Classical.choose (costaRescaledExteriorLimitValue_radial_trace_dist_le
            Lv Lg hderivExterior C hC hbound y.val y.property)) ≤ _
        exact htrace_y.2 R hRgt
    have htri : dist
        (costaRescaledExteriorBoundaryValueTrace Lv Lg hderivExterior C hC hbound y')
        (costaRescaledExteriorBoundaryValueTrace Lv Lg hderivExterior C hC hbound y) ≤
        C * (R - 1) + C * (R * d) + C * (R - 1) := by
      calc
        _ ≤ dist
              (costaRescaledExteriorBoundaryValueTrace Lv Lg hderivExterior C hC hbound y')
              (costaRescaledExteriorValueAtRadius Lv y'.val y'.property R hRgt) +
            dist (costaRescaledExteriorValueAtRadius Lv y'.val y'.property R hRgt)
              (costaRescaledExteriorBoundaryValueTrace Lv Lg hderivExterior C hC hbound y) :=
          dist_triangle _ _ _
        _ ≤ dist
              (costaRescaledExteriorBoundaryValueTrace Lv Lg hderivExterior C hC hbound y')
                (costaRescaledExteriorValueAtRadius Lv y'.val y'.property R hRgt) +
            (dist (costaRescaledExteriorValueAtRadius Lv y'.val y'.property R hRgt)
                (costaRescaledExteriorValueAtRadius Lv y.val y.property R hRgt) +
             dist (costaRescaledExteriorValueAtRadius Lv y.val y.property R hRgt)
                (costaRescaledExteriorBoundaryValueTrace Lv Lg hderivExterior C hC hbound y)) := by
          exact add_le_add le_rfl (dist_triangle _ _ _)
        _ ≤ C * (R - 1) + (C * (R * d) + C * (R - 1)) := by
          exact add_le_add hrad2' (add_le_add hmid' hrad1')
        _ = C * (R - 1) + C * (R * d) + C * (R - 1) := by ring
    have htri' : dist
        (costaRescaledExteriorBoundaryValueTrace Lv Lg hderivExterior C hC hbound y')
        (costaRescaledExteriorBoundaryValueTrace Lv Lg hderivExterior C hC hbound y) ≤ 10 * C * d := by
      calc
        _ ≤ C * (R - 1) + C * (R * d) + C * (R - 1) := htri
        _ = C * (9 * d + 4 * d ^ 2) := by dsimp [R]; ring
        _ ≤ C * (10 * d) := by
          apply mul_le_mul_of_nonneg_left _ hC
          have hd_le_quarter : d ≤ 1 / 4 := by linarith [hd_small]
          have hprod := mul_nonneg hd_nonneg (by linarith : 0 ≤ 1 / 4 - d)
          nlinarith [hprod]
        _ = 10 * C * d := by ring
    have hboundε : 10 * C * d < ε := by
      have hdenpos : 0 < 20 * C + 1 := by nlinarith [hC]
      have hmul := (lt_div_iff₀ hdenpos).mp hd_eps
      have hcoef : 0 ≤ 10 * C + 1 := by nlinarith [hC]
      have hprod : 0 ≤ d * (10 * C + 1) := mul_nonneg hd_nonneg hcoef
      nlinarith [hmul, hprod]
    exact lt_of_le_of_lt htri' hboundε


noncomputable def costaRescaledExteriorPolarBoundaryValue
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (hderivExterior : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitValue Lv ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitGradient Lg ⟨z, hz⟩) z)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z,
      ‖costaRescaledExteriorLimitGradient Lg z‖ ≤ C)
    (r : ℝ) (y : {z : ℂ // ‖z‖ = 1}) : ℝ :=
  costaRescaledExteriorBoundaryValueRadialExtension
    Lv Lg hderivExterior C hC hbound y r

theorem costaRescaledExteriorPolarBoundaryValue_radial_bound
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (hderivExterior : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitValue Lv ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitGradient Lg ⟨z, hz⟩) z)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z,
      ‖costaRescaledExteriorLimitGradient Lg z‖ ≤ C)
    (r : ℝ) (hr : 1 ≤ r) (y : {z : ℂ // ‖z‖ = 1}) :
    dist (costaRescaledExteriorPolarBoundaryValue
      Lv Lg hderivExterior C hC hbound r y)
      (costaRescaledExteriorBoundaryValueTrace
        Lv Lg hderivExterior C hC hbound y) ≤ C * (r - 1) := by
  by_cases hr' : 1 < r
  · simp only [costaRescaledExteriorPolarBoundaryValue,
      costaRescaledExteriorBoundaryValueRadialExtension, dif_pos hr'] at ⊢
    have hspec := Classical.choose_spec (costaRescaledExteriorLimitValue_radial_trace_dist_le
      Lv Lg hderivExterior C hC hbound y.val y.property)
    have htrace : costaRescaledExteriorBoundaryValueTrace
        Lv Lg hderivExterior C hC hbound y = Classical.choose
          (costaRescaledExteriorLimitValue_radial_trace_dist_le
            Lv Lg hderivExterior C hC hbound y.val y.property) := rfl
    change dist
      (costaRescaledExteriorValueAtRadius Lv y.val y.property r hr')
      (costaRescaledExteriorBoundaryValueTrace Lv Lg hderivExterior C hC hbound y) ≤ _
    rw [htrace]
    exact hspec.2 r hr'
  · have hrEq : r = 1 := le_antisymm (le_of_not_gt hr') hr
    subst r
    simp [costaRescaledExteriorPolarBoundaryValue,
      costaRescaledExteriorBoundaryValueRadialExtension]

theorem costaRescaledExteriorPolarBoundaryValue_continuousOn
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (hderivExterior : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitValue Lv ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitGradient Lg ⟨z, hz⟩) z)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z,
      ‖costaRescaledExteriorLimitGradient Lg z‖ ≤ C) :
    ContinuousOn
      (fun p : ℝ × {z : ℂ // ‖z‖ = 1} =>
        costaRescaledExteriorPolarBoundaryValue
          Lv Lg hderivExterior C hC hbound p.1 p.2)
      (Ici 1 ×ˢ Set.univ) := by
  intro p hp
  rcases hp with ⟨hpRadius, hpUnit⟩
  by_cases hpExterior : 1 < p.1
  · let point : ℝ × {z : ℂ // ‖z‖ = 1} → ℂ := fun q => q.1 • q.2.val
    let exteriorValue : ℂ → ℝ := fun z => if hz : 1 < ‖z‖ then
      costaRescaledExteriorLimitValue Lv ⟨z, hz⟩ else 0
    have hpoint : Continuous point := by
      dsimp [point]
      fun_prop
    have hpNorm : ‖point p‖ = p.1 := by
      have hpPos : 0 ≤ p.1 := by linarith
      dsimp [point]
      rw [norm_mul]
      have hcast : ‖(p.1 : ℂ)‖ = p.1 := RCLike.norm_of_nonneg hpPos
      rw [hcast, p.2.property, mul_one]
    have hpNormExterior : 1 < ‖point p‖ := by rw [hpNorm]; exact hpExterior
    have hext := hderivExterior (point p) hpNormExterior
    have hcontinuousAt : ContinuousAt (exteriorValue ∘ point) p :=
      hext.continuousAt.comp hpoint.continuousAt
    have hrEvent : ∀ᶠ q : ℝ × {z : ℂ // ‖z‖ = 1} in 𝓝 p, 1 < q.1 := by
      exact (continuous_fst.continuousAt.eventually (isOpen_Ioi.mem_nhds hpExterior))
    have hevent :
        (fun q : ℝ × {z : ℂ // ‖z‖ = 1} =>
          costaRescaledExteriorPolarBoundaryValue
            Lv Lg hderivExterior C hC hbound q.1 q.2) =ᶠ[𝓝 p]
        (exteriorValue ∘ point) := by
      filter_upwards [hrEvent] with q hq
      have hqPos : 0 < q.1 := lt_trans zero_lt_one hq
      have hqNorm : ‖point q‖ = q.1 := by
        have hqNonneg : 0 ≤ q.1 := le_of_lt hqPos
        dsimp [point]
        rw [norm_mul]
        have hcast : ‖(q.1 : ℂ)‖ = q.1 := RCLike.norm_of_nonneg hqNonneg
        rw [hcast, q.2.property, mul_one]
      have hqNormExterior : 1 < ‖point q‖ := by rw [hqNorm]; exact hq
      change costaRescaledExteriorBoundaryValueRadialExtension
          Lv Lg hderivExterior C hC hbound q.2 q.1 = exteriorValue (point q)
      simp only [costaRescaledExteriorBoundaryValueRadialExtension, dif_pos hq,
        exteriorValue, dif_pos hqNormExterior]
      rfl
    have hpolar : ContinuousAt
        (fun q : ℝ × {z : ℂ // ‖z‖ = 1} =>
          costaRescaledExteriorPolarBoundaryValue
            Lv Lg hderivExterior C hC hbound q.1 q.2) p :=
      hcontinuousAt.congr_of_eventuallyEq hevent
    exact hpolar.continuousWithinAt
  · change 1 ≤ p.1 at hpRadius
    have hpEq : p.1 = 1 := le_antisymm (le_of_not_gt hpExterior) hpRadius
    have hpPair : p = (1, p.2) := by ext <;> simp [hpEq]
    rw [hpPair]
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let δrad : ℝ := ε / (2 * (C + 1))
    have hden : 0 < 2 * (C + 1) := by positivity
    have hδrad : 0 < δrad := div_pos hε hden
    have htraceContinuous :=
      costaRescaledExteriorBoundaryValueTrace_continuous
        Lv Lg hderivExterior C hC hbound
    have htraceNear : ContinuousAt
        (costaRescaledExteriorBoundaryValueTrace
          Lv Lg hderivExterior C hC hbound) p.2 :=
      htraceContinuous.continuousAt
    rw [Metric.continuousAt_iff] at htraceNear
    have hhalf : 0 < ε / 2 := by positivity
    obtain ⟨δtrace, hδtrace, htraceNear⟩ := htraceNear (ε / 2) hhalf
    let δ : ℝ := min δrad δtrace
    have hδ : 0 < δ := lt_min hδrad hδtrace
    refine ⟨δ, hδ, ?_⟩
    intro q hq hdist
    have hdistProd := hdist
    rw [Prod.dist_eq] at hdistProd
    rcases max_lt_iff.mp hdistProd with ⟨hrClose, hyClose⟩
    have hqRadius : 1 ≤ q.1 := hq.1
    have hrDist : dist q.1 1 = q.1 - 1 := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hqRadius)]
    have hradialClose : q.1 - 1 < δrad := by
      calc
        q.1 - 1 = dist q.1 1 := hrDist.symm
        _ < δ := hrClose
        _ ≤ δrad := min_le_left _ _
    have hradialEstimate := costaRescaledExteriorPolarBoundaryValue_radial_bound
      Lv Lg hderivExterior C hC hbound q.1 hqRadius q.2
    have hcoef : C ≤ C + 1 := by linarith [hC]
    have hcoefmul := mul_le_mul_of_nonneg_right hcoef
      (sub_nonneg.mpr hqRadius)
    have hradialSmall : C * (q.1 - 1) < ε / 2 := by
      have hmul := (lt_div_iff₀ hden).mp hradialClose
      nlinarith [hcoefmul]
    have htraceSmall := @htraceNear q.2
      (lt_of_lt_of_le hyClose (min_le_right _ _))
    have hpolar_eq : costaRescaledExteriorPolarBoundaryValue
        Lv Lg hderivExterior C hC hbound 1 p.2 =
        costaRescaledExteriorBoundaryValueTrace Lv Lg hderivExterior C hC hbound p.2 := by
      simp [costaRescaledExteriorPolarBoundaryValue,
        costaRescaledExteriorBoundaryValueRadialExtension]
    calc
      dist (costaRescaledExteriorPolarBoundaryValue
          Lv Lg hderivExterior C hC hbound q.1 q.2)
          (costaRescaledExteriorPolarBoundaryValue
            Lv Lg hderivExterior C hC hbound 1 p.2) ≤
        dist (costaRescaledExteriorPolarBoundaryValue
          Lv Lg hderivExterior C hC hbound q.1 q.2)
            (costaRescaledExteriorBoundaryValueTrace Lv Lg hderivExterior C hC hbound q.2) +
        dist (costaRescaledExteriorBoundaryValueTrace Lv Lg hderivExterior C hC hbound q.2)
          (costaRescaledExteriorBoundaryValueTrace Lv Lg hderivExterior C hC hbound p.2) := by
        rw [hpolar_eq]
        exact dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
        have hfirst : dist (costaRescaledExteriorPolarBoundaryValue
            Lv Lg hderivExterior C hC hbound q.1 q.2)
            (costaRescaledExteriorBoundaryValueTrace Lv Lg hderivExterior C hC hbound q.2) < ε / 2 :=
          lt_of_le_of_lt hradialEstimate hradialSmall
        exact add_lt_add hfirst htraceSmall
      _ = ε := by ring

noncomputable def costaRescaledExteriorPolarBoundaryGradient
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Lh : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (hderivGradient : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitGradient Lg ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitHessian Lh ⟨z, hz⟩) z)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z,
      ‖costaRescaledExteriorLimitHessian Lh z‖ ≤ C)
    (r : ℝ) (y : {z : ℂ // ‖z‖ = 1}) : CostaRescaledGradientCLM :=
  if hr : 1 < r then
    costaRescaledExteriorBoundaryGradientAtRadius Lg y.val y.property r hr
  else
    costaRescaledExteriorBoundaryGradientTrace Lg Lh hderivGradient C hC hbound y

theorem costaRescaledExteriorPolarBoundaryGradient_radial_bound
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Lh : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (hderivGradient : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitGradient Lg ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitHessian Lh ⟨z, hz⟩) z)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z,
      ‖costaRescaledExteriorLimitHessian Lh z‖ ≤ C)
    (r : ℝ) (hr : 1 ≤ r) (y : {z : ℂ // ‖z‖ = 1}) :
    dist (costaRescaledExteriorPolarBoundaryGradient
      Lg Lh hderivGradient C hC hbound r y)
      (costaRescaledExteriorBoundaryGradientTrace
        Lg Lh hderivGradient C hC hbound y) ≤ C * (r - 1) := by
  by_cases hr' : 1 < r
  · simp only [costaRescaledExteriorPolarBoundaryGradient, dif_pos hr']
    have hexists := costaRescaledExteriorLimitGradient_radial_trace_exists
      Lg Lh hderivGradient C hC hbound y.val y.property
    have htraceSpec := Classical.choose_spec hexists
    have htraceEq : costaRescaledExteriorBoundaryGradientTrace
        Lg Lh hderivGradient C hC hbound y = Classical.choose hexists := rfl
    have htrace : Tendsto (costaRescaledExteriorRayGradient Lg y.val y.property)
        atTop (𝓝 (costaRescaledExteriorBoundaryGradientTrace
          Lg Lh hderivGradient C hC hbound y)) := by
      rw [htraceEq]
      exact htraceSpec
    have hdist := costaRescaledExteriorLimitGradient_radial_trace_distance
      Lg Lh hderivGradient C hbound y.val y.property
      (costaRescaledExteriorBoundaryGradientTrace
        Lg Lh hderivGradient C hC hbound y)
      htrace r hr'
    convert hdist using 1 <;> rfl
  · have hrEq : r = 1 := le_antisymm (le_of_not_gt hr') hr
    subst r
    simp [costaRescaledExteriorPolarBoundaryGradient]

theorem costaRescaledExteriorPolarBoundaryGradient_continuousOn
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Lh : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (hderivGradient : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitGradient Lg ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitHessian Lh ⟨z, hz⟩) z)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z,
      ‖costaRescaledExteriorLimitHessian Lh z‖ ≤ C) :
    ContinuousOn
      (fun p : ℝ × {z : ℂ // ‖z‖ = 1} =>
        costaRescaledExteriorPolarBoundaryGradient
          Lg Lh hderivGradient C hC hbound p.1 p.2)
      (Ici 1 ×ˢ Set.univ) := by
  intro p hp
  rcases hp with ⟨hpRadius, hpUnit⟩
  change 1 ≤ p.1 at hpRadius
  by_cases hpExterior : 1 < p.1
  · let point : ℝ × {z : ℂ // ‖z‖ = 1} → ℂ := fun q => q.1 • q.2.val
    let exteriorGradient : ℂ → CostaRescaledGradientCLM := fun z =>
      if hz : 1 < ‖z‖ then costaRescaledExteriorLimitGradient Lg ⟨z, hz⟩ else 0
    have hpoint : Continuous point := by
      dsimp [point]
      fun_prop
    have hpNorm : ‖point p‖ = p.1 := by
      have hpPos : 0 ≤ p.1 := by linarith
      dsimp [point]
      rw [norm_mul]
      have hcast : ‖(p.1 : ℂ)‖ = p.1 := RCLike.norm_of_nonneg hpPos
      rw [hcast, p.2.property, mul_one]
    have hpNormExterior : 1 < ‖point p‖ := by rw [hpNorm]; exact hpExterior
    have hext := hderivGradient (point p) hpNormExterior
    have hcontinuousAt : ContinuousAt (exteriorGradient ∘ point) p :=
      hext.continuousAt.comp hpoint.continuousAt
    have hrEvent : ∀ᶠ q : ℝ × {z : ℂ // ‖z‖ = 1} in 𝓝 p, 1 < q.1 := by
      exact (continuous_fst.continuousAt.eventually (isOpen_Ioi.mem_nhds hpExterior))
    have hevent :
        (fun q : ℝ × {z : ℂ // ‖z‖ = 1} =>
          costaRescaledExteriorPolarBoundaryGradient
            Lg Lh hderivGradient C hC hbound q.1 q.2) =ᶠ[𝓝 p]
        (exteriorGradient ∘ point) := by
      filter_upwards [hrEvent] with q hq
      have hqPos : 0 < q.1 := lt_trans zero_lt_one hq
      have hqNorm : ‖point q‖ = q.1 := by
        have hqNonneg : 0 ≤ q.1 := le_of_lt hqPos
        dsimp [point]
        rw [norm_mul]
        have hcast : ‖(q.1 : ℂ)‖ = q.1 := RCLike.norm_of_nonneg hqNonneg
        rw [hcast, q.2.property, mul_one]
      have hqNormExterior : 1 < ‖point q‖ := by rw [hqNorm]; exact hq
      change costaRescaledExteriorPolarBoundaryGradient Lg Lh hderivGradient C hC hbound
          q.1 q.2 = exteriorGradient (point q)
      simp only [costaRescaledExteriorPolarBoundaryGradient, dif_pos hq,
        exteriorGradient, dif_pos hqNormExterior]
      rfl
    have hpolar : ContinuousAt
        (fun q : ℝ × {z : ℂ // ‖z‖ = 1} =>
          costaRescaledExteriorPolarBoundaryGradient
            Lg Lh hderivGradient C hC hbound q.1 q.2) p :=
      hcontinuousAt.congr_of_eventuallyEq hevent
    exact hpolar.continuousWithinAt
  · have hpEq : p.1 = 1 := le_antisymm (le_of_not_gt hpExterior) hpRadius
    have hpPair : p = (1, p.2) := by ext <;> simp [hpEq]
    rw [hpPair]
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let δrad : ℝ := ε / (2 * (C + 1))
    have hden : 0 < 2 * (C + 1) := by positivity
    have hδrad : 0 < δrad := div_pos hε hden
    have htraceContinuous := costaRescaledExteriorBoundaryGradientTrace_continuous
      Lg Lh hderivGradient C hC hbound
    have htraceAt : ContinuousAt
        (costaRescaledExteriorBoundaryGradientTrace Lg Lh hderivGradient C hC hbound) p.2 :=
      htraceContinuous.continuousAt
    rw [Metric.continuousAt_iff] at htraceAt
    have hhalf : 0 < ε / 2 := by positivity
    obtain ⟨δtrace, hδtrace, htraceNear⟩ := htraceAt (ε / 2) hhalf
    let δ : ℝ := min δrad δtrace
    have hδ : 0 < δ := lt_min hδrad hδtrace
    refine ⟨δ, hδ, ?_⟩
    intro q hq hdist
    have hdistProd := hdist
    rw [Prod.dist_eq] at hdistProd
    rcases max_lt_iff.mp hdistProd with ⟨hrClose, hyClose⟩
    have hqRadius : 1 ≤ q.1 := hq.1
    have hrDist : dist q.1 1 = q.1 - 1 := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hqRadius)]
    have hradialClose : q.1 - 1 < δrad := by
      calc
        q.1 - 1 = dist q.1 1 := hrDist.symm
        _ < δ := hrClose
        _ ≤ δrad := min_le_left _ _
    have hradialEstimate := costaRescaledExteriorPolarBoundaryGradient_radial_bound
      Lg Lh hderivGradient C hC hbound q.1 hqRadius q.2
    have hcoef : C ≤ C + 1 := by linarith [hC]
    have hcoefmul := mul_le_mul_of_nonneg_right hcoef
      (sub_nonneg.mpr hqRadius)
    have hradialSmall : C * (q.1 - 1) < ε / 2 := by
      have hmul := (lt_div_iff₀ hden).mp hradialClose
      nlinarith [hcoefmul]
    have htraceSmall := @htraceNear q.2
      (lt_of_lt_of_le hyClose (min_le_right _ _))
    have hpolar_eq : costaRescaledExteriorPolarBoundaryGradient
        Lg Lh hderivGradient C hC hbound 1 p.2 =
        costaRescaledExteriorBoundaryGradientTrace Lg Lh hderivGradient C hC hbound p.2 := by
      simp [costaRescaledExteriorPolarBoundaryGradient]
    calc
      dist (costaRescaledExteriorPolarBoundaryGradient
          Lg Lh hderivGradient C hC hbound q.1 q.2)
          (costaRescaledExteriorPolarBoundaryGradient
            Lg Lh hderivGradient C hC hbound 1 p.2) ≤
        dist (costaRescaledExteriorPolarBoundaryGradient
          Lg Lh hderivGradient C hC hbound q.1 q.2)
            (costaRescaledExteriorBoundaryGradientTrace Lg Lh hderivGradient C hC hbound q.2) +
        dist (costaRescaledExteriorBoundaryGradientTrace Lg Lh hderivGradient C hC hbound q.2)
          (costaRescaledExteriorBoundaryGradientTrace Lg Lh hderivGradient C hC hbound p.2) := by
        rw [hpolar_eq]
        exact dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
        have hfirst : dist (costaRescaledExteriorPolarBoundaryGradient
            Lg Lh hderivGradient C hC hbound q.1 q.2)
            (costaRescaledExteriorBoundaryGradientTrace Lg Lh hderivGradient C hC hbound q.2) < ε / 2 :=
          lt_of_le_of_lt hradialEstimate hradialSmall
        exact add_lt_add hfirst htraceSmall
      _ = ε := by ring

def costaRescaledExteriorUnitDirection (θ : AddCircle (1 : ℝ)) :
    {z : ℂ // ‖z‖ = 1} :=
  ⟨planeCirclePoint 1 θ, by simp [norm_planeCirclePoint]⟩

noncomputable def costaRescaledExteriorPlanarReadout
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (hderivExterior : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitValue Lv ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitGradient Lg ⟨z, hz⟩) z)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z,
      ‖costaRescaledExteriorLimitGradient Lg z‖ ≤ C)
    (s : ℝ) (θ : AddCircle (1 : ℝ)) : ℝ :=
  costaRescaledExteriorPolarBoundaryValue Lv Lg hderivExterior C hC hbound
    (Real.exp s) (costaRescaledExteriorUnitDirection θ)

noncomputable def costaRescaledExteriorPlanarRadialJet
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Lh : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (hderivGradient : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitGradient Lg ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitHessian Lh ⟨z, hz⟩) z)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z,
      ‖costaRescaledExteriorLimitHessian Lh z‖ ≤ C)
    (s : ℝ) (θ : AddCircle (1 : ℝ)) : ℝ :=
  (costaRescaledExteriorPolarBoundaryGradient
    Lg Lh hderivGradient C hC hbound (Real.exp s)
    (costaRescaledExteriorUnitDirection θ))
    ((Real.exp s) • (costaRescaledExteriorUnitDirection θ).val)

theorem costaRescaledExteriorPlanarRadialJet_continuousOn
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Lh : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (hderivGradient : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitGradient Lg ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitHessian Lh ⟨z, hz⟩) z)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z,
      ‖costaRescaledExteriorLimitHessian Lh z‖ ≤ C) :
    ContinuousOn
      (fun p : ℝ × AddCircle (1 : ℝ) =>
        ((costaRescaledExteriorPlanarRadialJet
          Lg Lh hderivGradient C hC hbound p.1 p.2 : ℝ) : ℂ))
      (Ici 0 ×ˢ Set.univ) := by
  let S : Set (ℝ × AddCircle (1 : ℝ)) := Ici 0 ×ˢ Set.univ
  let polarMap : ℝ × AddCircle (1 : ℝ) → ℝ × {z : ℂ // ‖z‖ = 1} :=
    fun p => (Real.exp p.1, costaRescaledExteriorUnitDirection p.2)
  let ray : ℝ × AddCircle (1 : ℝ) → ℂ := fun p =>
    (Real.exp p.1) • (costaRescaledExteriorUnitDirection p.2).val
  have hunit : Continuous costaRescaledExteriorUnitDirection := by
    apply Continuous.subtype_mk
    exact continuous_planeCirclePoint 1
  have hpolarMap : Continuous polarMap := by
    dsimp [polarMap]
    fun_prop
  have hpolarMapMaps : MapsTo polarMap S (Ici 1 ×ˢ Set.univ) := by
    intro p hp
    rcases hp with ⟨hs, hθ⟩
    exact ⟨Real.one_le_exp_iff.mpr hs, Set.mem_univ _⟩
  have hpolarContinuous := costaRescaledExteriorPolarBoundaryGradient_continuousOn
    Lg Lh hderivGradient C hC hbound
  have hgradient : ContinuousOn
      (fun p : ℝ × AddCircle (1 : ℝ) =>
        costaRescaledExteriorPolarBoundaryGradient
          Lg Lh hderivGradient C hC hbound (polarMap p).1 (polarMap p).2) S := by
    exact hpolarContinuous.comp hpolarMap.continuousOn hpolarMapMaps
  have hunitVal : Continuous
      (fun p : ℝ × AddCircle (1 : ℝ) =>
        (costaRescaledExteriorUnitDirection p.2).val) :=
    continuous_subtype_val.comp (hunit.comp continuous_snd)
  have hray : Continuous ray := by
    dsimp [ray]
    exact (Real.continuous_exp.comp continuous_fst).smul hunitVal
  have hreal : ContinuousOn
      (fun p : ℝ × AddCircle (1 : ℝ) =>
        costaRescaledExteriorPlanarRadialJet
          Lg Lh hderivGradient C hC hbound p.1 p.2) S := by
    change ContinuousOn
      (fun p : ℝ × AddCircle (1 : ℝ) =>
        (costaRescaledExteriorPolarBoundaryGradient
          Lg Lh hderivGradient C hC hbound (polarMap p).1 (polarMap p).2)
          (ray p)) S
    exact hgradient.clm_apply hray.continuousOn
  have hcomplex : ContinuousOn
      (fun p : ℝ × AddCircle (1 : ℝ) =>
        ((costaRescaledExteriorPlanarRadialJet
          Lg Lh hderivGradient C hC hbound p.1 p.2 : ℝ) : ℂ)) S := by
    exact Complex.continuous_ofReal.continuousOn.comp hreal
      (by intro p hp; exact Set.mem_univ _)
  simpa [S] using hcomplex

theorem costaRescaledExteriorPlanarReadout_continuousOn
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (hderivExterior : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitValue Lv ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitGradient Lg ⟨z, hz⟩) z)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z,
      ‖costaRescaledExteriorLimitGradient Lg z‖ ≤ C) :
    ContinuousOn
      (fun p : ℝ × AddCircle (1 : ℝ) =>
        ((costaRescaledExteriorPlanarReadout
          Lv Lg hderivExterior C hC hbound p.1 p.2 : ℝ) : ℂ))
      (Ici 0 ×ˢ Set.univ) := by
  let S : Set (ℝ × AddCircle (1 : ℝ)) := Ici 0 ×ˢ Set.univ
  let polarMap : ℝ × AddCircle (1 : ℝ) → ℝ × {z : ℂ // ‖z‖ = 1} :=
    fun p => (Real.exp p.1, costaRescaledExteriorUnitDirection p.2)
  have hunit : Continuous costaRescaledExteriorUnitDirection := by
    apply Continuous.subtype_mk
    exact continuous_planeCirclePoint 1
  have hpolarMap : Continuous polarMap := by
    dsimp [polarMap]
    fun_prop
  have hpolarMapMaps : MapsTo polarMap S (Ici 1 ×ˢ Set.univ) := by
    intro p hp
    rcases hp with ⟨hs, hθ⟩
    refine ⟨Real.one_le_exp_iff.mpr hs, Set.mem_univ _⟩
  have hpolarContinuous := costaRescaledExteriorPolarBoundaryValue_continuousOn
    Lv Lg hderivExterior C hC hbound
  have hreal : ContinuousOn
      (fun p : ℝ × AddCircle (1 : ℝ) =>
        costaRescaledExteriorPlanarReadout
          Lv Lg hderivExterior C hC hbound p.1 p.2) S := by
    change ContinuousOn
      ((fun q : ℝ × {z : ℂ // ‖z‖ = 1} =>
        costaRescaledExteriorPolarBoundaryValue Lv Lg hderivExterior C hC hbound
          q.1 q.2) ∘ polarMap) S
    exact hpolarContinuous.comp hpolarMap.continuousOn hpolarMapMaps
  have hcomplex : ContinuousOn
      (fun p : ℝ × AddCircle (1 : ℝ) =>
        ((costaRescaledExteriorPlanarReadout
          Lv Lg hderivExterior C hC hbound p.1 p.2 : ℝ) : ℂ)) S := by
    exact Complex.continuous_ofReal.continuousOn.comp hreal
      (by intro p hp; exact Set.mem_univ _)
  simpa [S] using hcomplex

theorem costaRescaledExteriorPlanarReadout_hasDerivWithinAt_zero
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Lh : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (hderivValue : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitValue Lv ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitGradient Lg ⟨z, hz⟩) z)
    (hderivGradient : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitGradient Lg ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitHessian Lh ⟨z, hz⟩) z)
    (C₀ C₁ : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hgradientBound : ∀ z,
      ‖costaRescaledExteriorLimitGradient Lg z‖ ≤ C₀)
    (hhessianBound : ∀ z,
      ‖costaRescaledExteriorLimitHessian Lh z‖ ≤ C₁)
    (θ : AddCircle (1 : ℝ)) :
    HasDerivWithinAt
      (fun s => ((costaRescaledExteriorPlanarReadout
        Lv Lg hderivValue C₀ hC₀ hgradientBound s θ : ℝ) : ℂ))
      (((costaRescaledExteriorBoundaryGradientTrace
        Lg Lh hderivGradient C₁ hC₁ hhessianBound
        (costaRescaledExteriorUnitDirection θ))
        (planeCirclePoint 1 θ) : ℝ) : ℂ)
      (Ici 0) 0 := by
  let y := costaRescaledExteriorUnitDirection θ
  let radial : ℝ → ℝ := fun r => costaRescaledExteriorPolarBoundaryValue
    Lv Lg hderivValue C₀ hC₀ hgradientBound r y
  have hradial := costaRescaledExteriorBoundaryValueRadialExtension_hasDerivWithinAt
    Lv Lg Lh hderivValue hderivGradient C₀ C₁ hC₀ hC₁
    hgradientBound hhessianBound y
  have hexp : HasDerivWithinAt Real.exp 1 (Ici 0) 0 := by
    simpa using (Real.hasDerivAt_exp 0).hasDerivWithinAt
  have hexpMaps : MapsTo Real.exp (Ici 0) (Ici 1) := by
    intro s hs
    exact Real.one_le_exp_iff.mpr hs
  have hcomp := HasDerivWithinAt.comp_of_eq 0 hradial hexp hexpMaps (by simp)
  have hreadoutReal : HasDerivWithinAt
      (fun s => costaRescaledExteriorPlanarReadout
        Lv Lg hderivValue C₀ hC₀ hgradientBound s θ)
      ((costaRescaledExteriorBoundaryGradientTrace
        Lg Lh hderivGradient C₁ hC₁ hhessianBound y) y.val)
      (Ici 0) 0 := by
    simpa [Function.comp_def, costaRescaledExteriorPlanarReadout,
      costaRescaledExteriorUnitDirection, costaRescaledExteriorPolarBoundaryValue,
      radial, y] using hcomp
  have hcomplex := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt 0 hreadoutReal
  convert hcomplex using 1 <;> rfl

/-- The full log-radius derivative field of the exterior readout is continuous
on the closed half-cylinder and is its one-sided derivative at every point of
that half-cylinder. At the boundary this uses the exterior gradient trace;
away from the boundary it is the actual exterior gradient. -/
theorem costaRescaledExteriorPlanarReadout_hasDerivWithinAt
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Lh : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (hderivValue : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitValue Lv ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitGradient Lg ⟨z, hz⟩) z)
    (hderivGradient : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitGradient Lg ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitHessian Lh ⟨z, hz⟩) z)
    (C₀ C₁ : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hgradientBound : ∀ z,
      ‖costaRescaledExteriorLimitGradient Lg z‖ ≤ C₀)
    (hhessianBound : ∀ z,
      ‖costaRescaledExteriorLimitHessian Lh z‖ ≤ C₁)
    (s : ℝ) (hs : 0 ≤ s) (θ : AddCircle (1 : ℝ)) :
    HasDerivWithinAt
      (fun t => ((costaRescaledExteriorPlanarReadout
        Lv Lg hderivValue C₀ hC₀ hgradientBound t θ : ℝ) : ℂ))
      (((costaRescaledExteriorPlanarRadialJet
        Lg Lh hderivGradient C₁ hC₁ hhessianBound s θ : ℝ) : ℂ))
      (Ici 0) s := by
  by_cases hs0 : s = 0
  · subst s
    have hzero := costaRescaledExteriorPlanarReadout_hasDerivWithinAt_zero
      Lv Lg Lh hderivValue hderivGradient C₀ C₁ hC₀ hC₁
      hgradientBound hhessianBound θ
    convert hzero using 1 <;>
      simp [costaRescaledExteriorPlanarRadialJet,
        costaRescaledExteriorPolarBoundaryGradient, costaRescaledExteriorUnitDirection]
  · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    let y := costaRescaledExteriorUnitDirection θ
    let radial : ℝ → ℝ := fun r =>
      costaRescaledExteriorBoundaryValueRadialExtension
        Lv Lg hderivValue C₀ hC₀ hgradientBound y r
    have hr : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hspos
    have hradial := costaRescaledExteriorValueRadialExtension_hasDerivAt
      Lv Lg hderivValue C₀ hC₀ hgradientBound y (Real.exp s) hr
    have hexp : HasDerivAt Real.exp (Real.exp s) s := Real.hasDerivAt_exp s
    have hcomp : HasDerivAt (fun t => radial (Real.exp t))
        ((costaRescaledExteriorBoundaryGradientAtRadius
          Lg y.val y.property (Real.exp s) hr y.val) * Real.exp s) s := by
      simpa [radial, Function.comp_def] using hradial.comp s hexp
    have hvalueEq : (fun t => costaRescaledExteriorPlanarReadout
        Lv Lg hderivValue C₀ hC₀ hgradientBound t θ) =
        (fun t => radial (Real.exp t)) := by
      funext t
      simp [radial, costaRescaledExteriorPlanarReadout,
        y,
        costaRescaledExteriorUnitDirection, costaRescaledExteriorPolarBoundaryValue,
        costaRescaledExteriorBoundaryValueRadialExtension,
        costaRescaledExteriorValueAtRadius]
    have hjetEq : (costaRescaledExteriorBoundaryGradientAtRadius
          Lg y.val y.property (Real.exp s) hr y.val) * Real.exp s =
        costaRescaledExteriorPlanarRadialJet
          Lg Lh hderivGradient C₁ hC₁ hhessianBound s θ := by
      let G := costaRescaledExteriorBoundaryGradientAtRadius
        Lg y.val y.property (Real.exp s) hr
      have hGjet : costaRescaledExteriorPlanarRadialJet
          Lg Lh hderivGradient C₁ hC₁ hhessianBound s θ =
          G ((Real.exp s) • y.val) := by
        simp [costaRescaledExteriorPlanarRadialJet,
          costaRescaledExteriorPolarBoundaryGradient,
          costaRescaledExteriorUnitDirection,
          costaRescaledExteriorBoundaryGradientAtRadius, y, G, dif_pos hr]
      calc
        G y.val * Real.exp s = Real.exp s * G y.val := by ring
        _ = G ((Real.exp s) • y.val) := by
          rw [G.map_smul]
          simp only [smul_eq_mul]
        _ = costaRescaledExteriorPlanarRadialJet
            Lg Lh hderivGradient C₁ hC₁ hhessianBound s θ := hGjet.symm
    have hreadout : HasDerivAt
        (fun t => costaRescaledExteriorPlanarReadout
          Lv Lg hderivValue C₀ hC₀ hgradientBound t θ)
        (costaRescaledExteriorPlanarRadialJet
          Lg Lh hderivGradient C₁ hC₁ hhessianBound s θ) s := by
      rw [hvalueEq]
      convert hcomp using 1
      exact hjetEq.symm
    have hwithin : HasDerivWithinAt
        (fun t => costaRescaledExteriorPlanarReadout
          Lv Lg hderivValue C₀ hC₀ hgradientBound t θ)
        (costaRescaledExteriorPlanarRadialJet
          Lg Lh hderivGradient C₁ hC₁ hhessianBound s θ) (Ici 0) s :=
      hreadout.hasDerivWithinAt
    have hcomplex := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt s hwithin
    convert hcomplex using 1 <;> rfl


end SteklovLean.Costa
