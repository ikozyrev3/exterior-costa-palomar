module

public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.Costa.RescaledMovingHoleBounds
public import SteklovLean.Costa.RescaledMovingHoleHolder

@[expose] public section

/-! Uniform local compactness data for scalar coordinates of the Hessians of
the actual moving-hole blow-ups on fixed exterior annuli. -/
noncomputable section
set_option maxHeartbeats 5000000
namespace SteklovLean.Costa

open Filter Topology
open scoped NNReal BoundedContinuousFunction

/-- A normalized actual source field at a scale small enough for a fixed
annulus. -/
structure CostaRescaledHessianDatum
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (ε₀ : ℝ) where
  ε : ℝ
  hε : 0 < ε
  hεscale : ε < costaArticleScaleRadius hHM
  hε₀ : ε < ε₀
  u : CostaPhysicalHoleWeightedSource hHM ε hε α
  hu : ‖u‖ ≤ 1


/-- The closed rescaled annulus strictly outside the limiting unit circle. -/
abbrev CostaRescaledAnnulus (a b : ℝ) :=
  {y : ℂ // a ≤ ‖y‖ ∧ ‖y‖ ≤ b}

def costaRescaledHessianField
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (ε₀ : ℝ)
    (d : CostaRescaledHessianDatum hHM α ε₀) (y : ℂ) :
    CostaRescaledHessianCLM :=
  fderiv ℝ (fun t => fderiv ℝ
    (costaPhysicalHoleRescaledJacobiReadout hHM d.ε d.hε α d.u) t) y

/-- A scalar coordinate of the actual rescaled Hessian. -/
def costaRescaledHessianComponentFamily
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ) (α : ℝ≥0)
    (ε₀ : ℝ) (v w : ℂ) (d : CostaRescaledHessianDatum hHM α ε₀)
    (y : CostaRescaledAnnulus a b) : ℝ :=
  (costaRescaledHessianField hHM α ε₀ d y.val v) w

/-- The full operator-valued Hessian field on a fixed annulus. This target
retains all directions at once, so compactness for this family synchronizes
the scalar Hessian coordinates. -/
def costaRescaledHessianFieldFamily
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ) (α : ℝ≥0)
    (ε₀ : ℝ) (d : CostaRescaledHessianDatum hHM α ε₀)
    (y : CostaRescaledAnnulus a b) : CostaRescaledHessianCLM :=
  costaRescaledHessianField hHM α ε₀ d y.val

/-- The full first derivative of an actual rescaled source field on a fixed
annulus. -/
def costaRescaledGradientFieldFamily
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ) (α : ℝ≥0)
    (ε₀ : ℝ) (d : CostaRescaledHessianDatum hHM α ε₀)
    (y : CostaRescaledAnnulus a b) : CostaRescaledGradientCLM :=
  fderiv ℝ (costaPhysicalHoleRescaledJacobiReadout hHM d.ε d.hε α d.u) y.val

lemma costaPhysicalHoleRescaledJacobiReadout_contDiffAt_of_inside
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε₀ : ℝ) (d : CostaRescaledHessianDatum hHM α ε₀) (y : ℂ)
    (hy : omega + (d.ε / Real.pi) • y ∈ costaPhysicalHoleInteriorLift d.ε) :
    ContDiffAt ℝ 2 (costaPhysicalHoleRescaledJacobiReadout
      hHM d.ε d.hε α d.u) y := by
  let S := costaPhysicalHoleInteriorLift d.ε
  let F := openLiftReading S (costaPhysicalHoleInteriorReading d.ε)
    (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM d.ε) d.u.val.1)
  let c : ℝ := d.ε / Real.pi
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
  have hread : costaPhysicalHoleRescaledJacobiReadout hHM d.ε d.hε α d.u =
      fun z => d.ε⁻¹ * F (A z) := by
    funext z
    rfl
  rw [hread]
  exact contDiffAt_const.mul hcomp

lemma costaRescaledHessianComponent_dist_le
    (H K : CostaRescaledHessianCLM) (v w : ℂ)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    dist (H v w) (K v w) ≤ ‖H-K‖ := by
  have hvw : ‖v‖ * ‖w‖ ≤ 1 := by
    calc
      ‖v‖ * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg w)
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hw (by norm_num)
      _ = 1 := by ring
  have houter : ‖(H-K) v‖ ≤ ‖H-K‖ * ‖v‖ := (H-K).le_opNorm v
  have hinner : ‖((H-K) v) w‖ ≤ ‖(H-K) v‖ * ‖w‖ := ((H-K) v).le_opNorm w
  rw [dist_eq_norm]
  calc
    ‖H v w - K v w‖ = ‖((H-K) v) w‖ := by simp
    _ ≤ ‖(H-K) v‖ * ‖w‖ := hinner
    _ ≤ (‖H-K‖ * ‖v‖) * ‖w‖ :=
      mul_le_mul_of_nonneg_right houter (norm_nonneg w)
    _ = ‖H-K‖ * (‖v‖ * ‖w‖) := by ring
    _ ≤ ‖H-K‖ * 1 := mul_le_mul_of_nonneg_left hvw (norm_nonneg (H-K))
    _ = ‖H-K‖ := by ring

lemma costaRescaledHessianComponent_norm_le
    (H : CostaRescaledHessianCLM) (v w : ℂ)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖H v w‖ ≤ ‖H‖ := by
  have hvw : ‖v‖ * ‖w‖ ≤ 1 := by
    calc
      ‖v‖ * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg w)
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hw (by norm_num)
      _ = 1 := by ring
  calc
    ‖H v w‖ ≤ ‖H v‖ * ‖w‖ := (H v).le_opNorm w
    _ ≤ (‖H‖ * ‖v‖) * ‖w‖ := mul_le_mul_of_nonneg_right (H.le_opNorm v) (norm_nonneg w)
    _ = ‖H‖ * (‖v‖ * ‖w‖) := by ring
    _ ≤ ‖H‖ * 1 := mul_le_mul_of_nonneg_left hvw (norm_nonneg H)
    _ = ‖H‖ := by ring

/-- On every fixed annulus strictly outside the unit circle, each scalar
coordinate of the actual rescaled Hessians is uniformly equicontinuous over
all unit-X-norm sources and sufficiently small scales. The modulus is
independent of the scale, the source, and the two unit-bounded directions. -/
theorem costaPhysicalHoleRescaledHessian_components_equicontinuous_on_annulus
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (ha : 1 < a) (hab : a ≤ b) (α : ℝ≥0) (hα : 0 < (α : ℝ)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      (∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ,
        a ≤ ‖y‖ → ‖y‖ ≤ b →
          omega + (ε / Real.pi) • y ∈ costaPhysicalHoleInteriorLift ε) ∧
      ∀ v w : ℂ, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
        Equicontinuous
          (costaRescaledHessianComponentFamily hHM a b α ε₀ v w) := by
  obtain ⟨ε₀, hε₀, hann⟩ :=
    costaPhysicalHoleInteriorLift_contains_rescaled_annulus_eventually hHM a b ha hab
  let modulus : ℝ → ℝ := fun d =>
    if d < (1 / 8 : ℝ) then
      (1 / Real.pi ^ 2) * (d / Real.pi) ^ (α : ℝ)
    else 2 / Real.pi ^ 2
  have hpow : Tendsto (fun d : ℝ => (d / Real.pi) ^ (α : ℝ))
      (𝓝 0) (𝓝 0) := by
    have hcont := Real.continuousAt_rpow_of_pos (0, (α : ℝ)) hα
    have harg : ContinuousAt (fun d : ℝ => (d / Real.pi, (α : ℝ))) 0 :=
      (continuousAt_id.div_const Real.pi).prodMk continuousAt_const
    have htarg : Tendsto (fun d : ℝ => (d / Real.pi, (α : ℝ)))
        (𝓝 0) (𝓝 (0, (α : ℝ))) := by
      simpa using harg.tendsto
    have ht := hcont.tendsto.comp htarg
    change Tendsto (fun d : ℝ => (d / Real.pi) ^ (α : ℝ))
      (𝓝 0) (𝓝 ((0 : ℝ) ^ (α : ℝ))) at ht
    rw [Real.zero_rpow (ne_of_gt hα)] at ht
    exact ht
  have hmodNear : (fun d : ℝ => modulus d) =ᶠ[𝓝 0]
      fun d => (1 / Real.pi ^ 2) * (d / Real.pi) ^ (α : ℝ) := by
    filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)] with d hd
    change d < (1 / 8 : ℝ) at hd
    dsimp [modulus]
    rw [if_pos hd]
  have hmod : Tendsto modulus (𝓝 0) (𝓝 0) := by
    apply Tendsto.congr' hmodNear.symm
    simpa using tendsto_const_nhds.mul hpow
  refine ⟨ε₀, hε₀, hann, fun v w hv hw => ?_⟩
  refine Metric.equicontinuous_of_continuity_modulus modulus hmod
    (costaRescaledHessianComponentFamily hHM a b α ε₀ v w) ?_
  intro y z d
  have hy := hann d.ε d.hε d.hε₀ y.val y.property.1 y.property.2
  have hz := hann d.ε d.hε d.hε₀ z.val z.property.1 z.property.2
  have hdistval : dist y.val z.val = dist y z := rfl
  have hdistNorm : ‖y.val - z.val‖ = dist y z := by
    calc
      ‖y.val-z.val‖ = dist y.val z.val := by rw [dist_eq_norm]
      _ = dist y z := hdistval
  by_cases hclose : dist y z < (1 / 8 : ℝ)
  · have hcloseNorm : ‖y.val-z.val‖ < 1/8 := by
      rw [hdistNorm]
      exact hclose
    have hlocal := costaPhysicalHoleRescaledJacobiReadout_hessian_holder_close
      hHM d.ε d.hε d.hεscale α d.u y.val z.val hy hz hcloseNorm
    have hcoord := costaRescaledHessianComponent_dist_le
      (costaRescaledHessianField hHM α ε₀ d y.val)
      (costaRescaledHessianField hHM α ε₀ d z.val) v w hv hw
    calc
      dist (costaRescaledHessianComponentFamily hHM a b α ε₀ v w d y)
          (costaRescaledHessianComponentFamily hHM a b α ε₀ v w d z) ≤
        ‖costaRescaledHessianField hHM α ε₀ d y.val -
          costaRescaledHessianField hHM α ε₀ d z.val‖ := by
            simpa [costaRescaledHessianComponentFamily] using hcoord
      _ ≤ (‖d.u‖ / Real.pi ^ 2) *
          (‖y.val-z.val‖ / Real.pi) ^ (α : ℝ) := by
        simpa [costaRescaledHessianField] using hlocal
      _ ≤ (1 / Real.pi ^ 2) * (dist y z / Real.pi) ^ (α : ℝ) := by
        rw [← hdistNorm]
        apply mul_le_mul_of_nonneg_right
        · exact div_le_div_of_nonneg_right d.hu (sq_nonneg Real.pi)
        · exact Real.rpow_nonneg
            (div_nonneg (norm_nonneg (y.val-z.val)) Real.pi_pos.le) _
      _ = modulus (dist y z) := by
        dsimp [modulus]
        rw [if_pos hclose]
  · have hnot : ¬ dist y z < (1 / 8 : ℝ) := hclose
    have hybound :
        ‖costaRescaledHessianComponentFamily hHM a b α ε₀ v w d y‖ ≤
          1 / Real.pi ^ 2 := by
      have h := costaPhysicalHoleRescaledJacobiReadout_second_fderiv_norm_le
        hHM d.ε d.hε d.hεscale α d.u y.val hy
      have hcoord := costaRescaledHessianComponent_norm_le
        (costaRescaledHessianField hHM α ε₀ d y.val) v w hv hw
      calc
        ‖costaRescaledHessianComponentFamily hHM a b α ε₀ v w d y‖ ≤
            ‖costaRescaledHessianField hHM α ε₀ d y.val‖ := by
              simpa [costaRescaledHessianComponentFamily] using hcoord
        _ ≤ ‖d.u‖ / Real.pi ^ 2 := by
              simpa [costaRescaledHessianField] using h
        _ ≤ 1 / Real.pi ^ 2 :=
              div_le_div_of_nonneg_right d.hu (sq_nonneg Real.pi)
    have hzbound :
        ‖costaRescaledHessianComponentFamily hHM a b α ε₀ v w d z‖ ≤
          1 / Real.pi ^ 2 := by
      have h := costaPhysicalHoleRescaledJacobiReadout_second_fderiv_norm_le
        hHM d.ε d.hε d.hεscale α d.u z.val hz
      have hcoord := costaRescaledHessianComponent_norm_le
        (costaRescaledHessianField hHM α ε₀ d z.val) v w hv hw
      calc
        ‖costaRescaledHessianComponentFamily hHM a b α ε₀ v w d z‖ ≤
            ‖costaRescaledHessianField hHM α ε₀ d z.val‖ := by
              simpa [costaRescaledHessianComponentFamily] using hcoord
        _ ≤ ‖d.u‖ / Real.pi ^ 2 := by
              simpa [costaRescaledHessianField] using h
        _ ≤ 1 / Real.pi ^ 2 :=
              div_le_div_of_nonneg_right d.hu (sq_nonneg Real.pi)
    calc
      dist (costaRescaledHessianComponentFamily hHM a b α ε₀ v w d y)
          (costaRescaledHessianComponentFamily hHM a b α ε₀ v w d z) =
        ‖costaRescaledHessianComponentFamily hHM a b α ε₀ v w d y -
          costaRescaledHessianComponentFamily hHM a b α ε₀ v w d z‖ :=
            dist_eq_norm _ _
      _ ≤ ‖costaRescaledHessianComponentFamily hHM a b α ε₀ v w d y‖ +
          ‖costaRescaledHessianComponentFamily hHM a b α ε₀ v w d z‖ :=
            norm_sub_le _ _
      _ ≤ 1 / Real.pi ^ 2 + 1 / Real.pi ^ 2 := add_le_add hybound hzbound
      _ = modulus (dist y z) := by
        dsimp [modulus]
        rw [if_neg hnot]
        ring


/-- The actual operator-valued rescaled Hessians are uniformly equicontinuous
on each fixed exterior annulus for all unit-X-norm sources below a common
scale threshold. The operator norm controls every pair of directions
simultaneously. -/
theorem costaPhysicalHoleRescaledHessian_fields_equicontinuous_on_annulus
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (ha : 1 < a) (hab : a ≤ b) (α : ℝ≥0) (hα : 0 < (α : ℝ)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      (∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ,
        a ≤ ‖y‖ → ‖y‖ ≤ b →
          omega + (ε / Real.pi) • y ∈ costaPhysicalHoleInteriorLift ε) ∧
      Equicontinuous (costaRescaledHessianFieldFamily hHM a b α ε₀) := by
  obtain ⟨ε₀, hε₀, hann, _⟩ :=
    costaPhysicalHoleRescaledHessian_components_equicontinuous_on_annulus
      hHM a b ha hab α hα
  let modulus : ℝ → ℝ := fun d =>
    if d < (1 / 8 : ℝ) then
      (1 / Real.pi ^ 2) * (d / Real.pi) ^ (α : ℝ)
    else 2 / Real.pi ^ 2
  have hpow : Tendsto (fun d : ℝ => (d / Real.pi) ^ (α : ℝ))
      (𝓝 0) (𝓝 0) := by
    have hcont := Real.continuousAt_rpow_of_pos (0, (α : ℝ)) hα
    have harg : ContinuousAt (fun d : ℝ => (d / Real.pi, (α : ℝ))) 0 :=
      (continuousAt_id.div_const Real.pi).prodMk continuousAt_const
    have htarg : Tendsto (fun d : ℝ => (d / Real.pi, (α : ℝ)))
        (𝓝 0) (𝓝 (0, (α : ℝ))) := by
      simpa using harg.tendsto
    have ht := hcont.tendsto.comp htarg
    change Tendsto (fun d : ℝ => (d / Real.pi) ^ (α : ℝ))
      (𝓝 0) (𝓝 ((0 : ℝ) ^ (α : ℝ))) at ht
    rw [Real.zero_rpow (ne_of_gt hα)] at ht
    exact ht
  have hmodNear : (fun d : ℝ => modulus d) =ᶠ[𝓝 0]
      fun d => (1 / Real.pi ^ 2) * (d / Real.pi) ^ (α : ℝ) := by
    filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)] with d hd
    change d < (1 / 8 : ℝ) at hd
    dsimp [modulus]
    rw [if_pos hd]
  have hmod : Tendsto modulus (𝓝 0) (𝓝 0) := by
    apply Tendsto.congr' hmodNear.symm
    simpa using tendsto_const_nhds.mul hpow
  refine ⟨ε₀, hε₀, hann, ?_⟩
  refine Metric.equicontinuous_of_continuity_modulus modulus hmod
    (costaRescaledHessianFieldFamily hHM a b α ε₀) ?_
  intro y z d
  have hy := hann d.ε d.hε d.hε₀ y.val y.property.1 y.property.2
  have hz := hann d.ε d.hε d.hε₀ z.val z.property.1 z.property.2
  have hdistNorm : ‖y.val - z.val‖ = dist y z := by
    calc
      ‖y.val-z.val‖ = dist y.val z.val := by rw [dist_eq_norm]
      _ = dist y z := rfl
  by_cases hclose : dist y z < (1 / 8 : ℝ)
  · have hcloseNorm : ‖y.val-z.val‖ < 1/8 := by
      rw [hdistNorm]
      exact hclose
    have hlocal := costaPhysicalHoleRescaledJacobiReadout_hessian_holder_close
      hHM d.ε d.hε d.hεscale α d.u y.val z.val hy hz hcloseNorm
    calc
      dist (costaRescaledHessianFieldFamily hHM a b α ε₀ d y)
          (costaRescaledHessianFieldFamily hHM a b α ε₀ d z) =
        ‖costaRescaledHessianFieldFamily hHM a b α ε₀ d y -
          costaRescaledHessianFieldFamily hHM a b α ε₀ d z‖ := by
            exact dist_eq_norm
              (costaRescaledHessianFieldFamily hHM a b α ε₀ d y)
              (costaRescaledHessianFieldFamily hHM a b α ε₀ d z)
      _ ≤
        (‖d.u‖ / Real.pi ^ 2) *
          (‖y.val-z.val‖ / Real.pi) ^ (α : ℝ) := by
            simpa [costaRescaledHessianFieldFamily, costaRescaledHessianField] using hlocal
      _ ≤ (1 / Real.pi ^ 2) * (dist y z / Real.pi) ^ (α : ℝ) := by
        rw [← hdistNorm]
        apply mul_le_mul_of_nonneg_right
        · exact div_le_div_of_nonneg_right d.hu (sq_nonneg Real.pi)
        · exact Real.rpow_nonneg
            (div_nonneg (norm_nonneg (y.val-z.val)) Real.pi_pos.le) _
      _ = modulus (dist y z) := by
        dsimp [modulus]
        rw [if_pos hclose]
  · have hnot : ¬ dist y z < (1 / 8 : ℝ) := hclose
    have hybound :
        ‖costaRescaledHessianFieldFamily hHM a b α ε₀ d y‖ ≤
          1 / Real.pi ^ 2 := by
      have h := costaPhysicalHoleRescaledJacobiReadout_second_fderiv_norm_le
        hHM d.ε d.hε d.hεscale α d.u y.val hy
      calc
        ‖costaRescaledHessianFieldFamily hHM a b α ε₀ d y‖ ≤
            ‖d.u‖ / Real.pi ^ 2 := by
              simpa [costaRescaledHessianFieldFamily, costaRescaledHessianField] using h
        _ ≤ 1 / Real.pi ^ 2 :=
              div_le_div_of_nonneg_right d.hu (sq_nonneg Real.pi)
    have hzbound :
        ‖costaRescaledHessianFieldFamily hHM a b α ε₀ d z‖ ≤
          1 / Real.pi ^ 2 := by
      have h := costaPhysicalHoleRescaledJacobiReadout_second_fderiv_norm_le
        hHM d.ε d.hε d.hεscale α d.u z.val hz
      calc
        ‖costaRescaledHessianFieldFamily hHM a b α ε₀ d z‖ ≤
            ‖d.u‖ / Real.pi ^ 2 := by
              simpa [costaRescaledHessianFieldFamily, costaRescaledHessianField] using h
        _ ≤ 1 / Real.pi ^ 2 :=
              div_le_div_of_nonneg_right d.hu (sq_nonneg Real.pi)
    calc
      dist (costaRescaledHessianFieldFamily hHM a b α ε₀ d y)
          (costaRescaledHessianFieldFamily hHM a b α ε₀ d z) =
        ‖costaRescaledHessianFieldFamily hHM a b α ε₀ d y -
          costaRescaledHessianFieldFamily hHM a b α ε₀ d z‖ := by
            exact dist_eq_norm
              (costaRescaledHessianFieldFamily hHM a b α ε₀ d y)
              (costaRescaledHessianFieldFamily hHM a b α ε₀ d z)
      _ ≤
        ‖costaRescaledHessianFieldFamily hHM a b α ε₀ d y‖ +
          ‖costaRescaledHessianFieldFamily hHM a b α ε₀ d z‖ :=
            norm_sub_le (costaRescaledHessianFieldFamily hHM a b α ε₀ d y)
              (costaRescaledHessianFieldFamily hHM a b α ε₀ d z)
      _ ≤ 1 / Real.pi ^ 2 + 1 / Real.pi ^ 2 := add_le_add hybound hzbound
      _ = modulus (dist y z) := by
        dsimp [modulus]
        rw [if_neg hnot]
        ring

/-- Arzelà–Ascoli compactness for the full operator-valued rescaled Hessian
on a fixed exterior annulus. The compact target is a closed operator-norm
ball, so this result synchronizes all Hessian directions at once. -/
theorem costaPhysicalHoleRescaledHessian_field_closure_compact_on_annulus
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (ha : 1 < a) (hab : a ≤ b) (α : ℝ≥0) (hα : 0 < (α : ℝ)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∃ B : CostaRescaledHessianDatum hHM α ε₀ →
          CostaRescaledAnnulus a b →ᵇ CostaRescaledHessianCLM,
          (∀ d y, B d y = costaRescaledHessianFieldFamily hHM a b α ε₀ d y) ∧
          IsCompact (closure (Set.range B)) := by
  obtain ⟨ε₀, hε₀, hann, hEquicont⟩ :=
    costaPhysicalHoleRescaledHessian_fields_equicontinuous_on_annulus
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
  have hcontinuous (d : CostaRescaledHessianDatum hHM α ε₀) :
      Continuous (costaRescaledHessianFieldFamily hHM a b α ε₀ d) := by
    have hsingle : Equicontinuous (fun _ : Unit =>
        costaRescaledHessianFieldFamily hHM a b α ε₀ d) :=
      hEquicont.comp (fun _ : Unit => d)
    exact (equicontinuous_unique).mp hsingle
  let toBCF (d : CostaRescaledHessianDatum hHM α ε₀) :
      CostaRescaledAnnulus a b →ᵇ CostaRescaledHessianCLM :=
    BoundedContinuousFunction.mkOfCompact
      ⟨costaRescaledHessianFieldFamily hHM a b α ε₀ d, hcontinuous d⟩
  let A : Set (CostaRescaledAnnulus a b →ᵇ CostaRescaledHessianCLM) :=
    Set.range toBCF
  have hAequicont : Equicontinuous ((↑) : A → CostaRescaledAnnulus a b →
      CostaRescaledHessianCLM) := by
    have hBCFequicont : Equicontinuous (fun d y => toBCF d y) := by
      simpa [toBCF] using hEquicont
    let preimage : A → CostaRescaledHessianDatum hHM α ε₀ := fun f =>
      Classical.choose (Set.mem_range.mp f.property)
    have hpreimage (f : A) : toBCF (preimage f) = f.val :=
      Classical.choose_spec (Set.mem_range.mp f.property)
    have hAequicont' : Equicontinuous (fun f : A =>
        fun y => toBCF (preimage f) y) := hBCFequicont.comp preimage
    have heq : (fun f : A => fun y => toBCF (preimage f) y) = fun f y => f.val y := by
      funext f y
      exact congrArg (fun g : CostaRescaledAnnulus a b →ᵇ CostaRescaledHessianCLM => g y)
        (hpreimage f)
    rw [← heq]
    exact hAequicont'
  let R : ℝ := 1 / Real.pi ^ 2
  have hrange : ∀ (f : CostaRescaledAnnulus a b →ᵇ CostaRescaledHessianCLM)
      (y : CostaRescaledAnnulus a b), f ∈ A →
        f y ∈ Metric.closedBall (0 : CostaRescaledHessianCLM) R := by
    intro f y hf
    rcases Set.mem_range.mp hf with ⟨d, rfl⟩
    have hy := hann d.ε d.hε d.hε₀ y.val y.property.1 y.property.2
    have hsecond := costaPhysicalHoleRescaledJacobiReadout_second_fderiv_norm_le
      hHM d.ε d.hε d.hεscale α d.u y.val hy
    have hbound :
        ‖costaRescaledHessianFieldFamily hHM a b α ε₀ d y‖ ≤ R := by
      calc
        ‖costaRescaledHessianFieldFamily hHM a b α ε₀ d y‖ ≤
            ‖d.u‖ / Real.pi ^ 2 := by
              simpa [costaRescaledHessianFieldFamily, costaRescaledHessianField] using hsecond
        _ ≤ R := div_le_div_of_nonneg_right d.hu (sq_nonneg Real.pi)
    change dist (costaRescaledHessianFieldFamily hHM a b α ε₀ d y) 0 ≤ R
    calc
      dist (costaRescaledHessianFieldFamily hHM a b α ε₀ d y) 0 =
          ‖costaRescaledHessianFieldFamily hHM a b α ε₀ d y - 0‖ := by
            exact dist_eq_norm (costaRescaledHessianFieldFamily hHM a b α ε₀ d y) 0
      _ = ‖costaRescaledHessianFieldFamily hHM a b α ε₀ d y‖ := by
        exact congrArg norm (sub_zero (costaRescaledHessianFieldFamily hHM a b α ε₀ d y))
      _ ≤ R := hbound
  letI : ProperSpace CostaRescaledHessianCLM :=
    FiniteDimensional.proper ℝ CostaRescaledHessianCLM
  have hcompactRange : IsCompact (Metric.closedBall (0 : CostaRescaledHessianCLM) R) :=
    isCompact_closedBall _ _
  have hclosure : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli
      (Metric.closedBall (0 : CostaRescaledHessianCLM) R) hcompactRange A hrange hAequicont
  refine ⟨ε₀, hε₀, toBCF, ?_, hclosure⟩
  intro d y
  rfl


/-- The full rescaled gradients are equicontinuous on every fixed exterior
annulus. For close pairs, the line segment lies in a slightly larger fixed
annulus and the actual Hessian bound gives a uniform Lipschitz estimate. -/
theorem costaPhysicalHoleRescaledGradient_fields_equicontinuous_on_annulus
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (ha : 1 < a) (hab : a ≤ b) (α : ℝ≥0) (hα : 0 < (α : ℝ)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      (∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ,
        a ≤ ‖y‖ → ‖y‖ ≤ b →
          omega + (ε / Real.pi) • y ∈ costaPhysicalHoleInteriorLift ε) ∧
      Equicontinuous (costaRescaledGradientFieldFamily hHM a b α ε₀) := by
  let r : ℝ := (a - 1) / 4
  let a' : ℝ := a - r
  let b' : ℝ := b + r
  have hr : 0 < r := by dsimp [r]; positivity
  have ha' : 1 < a' := by dsimp [a', r]; nlinarith [ha]
  have ha'a : a' ≤ a := by dsimp [a']; linarith
  have hbb' : b ≤ b' := by dsimp [b']; linarith
  have hab' : a' ≤ b' := le_trans ha'a (le_trans hab hbb')
  obtain ⟨ε₀, hε₀, hann⟩ :=
    costaPhysicalHoleInteriorLift_contains_rescaled_annulus_eventually
      hHM a' b' ha' hab'
  let modulus : ℝ → ℝ := fun d =>
    if d < r then (1 / Real.pi ^ 2) * d else 2 / Real.pi
  have hmodNear : (fun d : ℝ => modulus d) =ᶠ[𝓝 0]
      fun d => (1 / Real.pi ^ 2) * d := by
    filter_upwards [Iio_mem_nhds hr] with d hd
    change d < r at hd
    dsimp [modulus]
    rw [if_pos hd]
  have hmod : Tendsto modulus (𝓝 0) (𝓝 0) := by
    apply Tendsto.congr' hmodNear.symm
    have hconst : Tendsto (fun _ : ℝ => (1 / Real.pi ^ 2 : ℝ))
        (𝓝 0) (𝓝 (1 / Real.pi ^ 2)) := tendsto_const_nhds
    simpa using hconst.mul tendsto_id
  refine ⟨ε₀, hε₀, ?_, ?_⟩
  · intro ε hε hε₀' y hylo hyhi
    exact hann ε hε hε₀' y (le_trans ha'a hylo) (le_trans hyhi hbb')
  · refine Metric.equicontinuous_of_continuity_modulus modulus hmod
      (costaRescaledGradientFieldFamily hHM a b α ε₀) ?_
    intro y z d
    have hylo := le_trans ha'a y.property.1
    have hyhi := le_trans y.property.2 hbb'
    have hzlo := le_trans ha'a z.property.1
    have hzhi := le_trans z.property.2 hbb'
    have hy := hann d.ε d.hε d.hε₀ y.val hylo hyhi
    have hz := hann d.ε d.hε d.hε₀ z.val hzlo hzhi
    have hdistNorm : ‖y.val-z.val‖ = dist y z := by
      calc
        ‖y.val-z.val‖ = dist y.val z.val := by rw [dist_eq_norm]
        _ = dist y z := rfl
    by_cases hclose : dist y z < r
    · let s : Set ℂ := Metric.ball y.val r
      have hyin : y.val ∈ s := by
        simp [s, Metric.mem_ball, hr]
      have hzin : z.val ∈ s := by
        change dist z.val y.val < r
        rw [dist_comm]
        exact hclose
      have hsegment : Convex ℝ s := convex_ball y.val r
      let hgrad : ℂ → CostaRescaledGradientCLM := fun x =>
        fderiv ℝ (costaPhysicalHoleRescaledJacobiReadout hHM d.ε d.hε α d.u) x
      have hderiv (x : ℂ) (hx : x ∈ s) :
          DifferentiableAt ℝ hgrad x := by
        have hxball : dist x y.val < r := by simpa [s, Metric.mem_ball] using hx
        have hnormDiff : ‖x-y.val‖ < r := by
          rw [← dist_eq_norm]
          exact hxball
        have hnormSymm : ‖y.val-x‖ = ‖x-y.val‖ := norm_sub_rev y.val x
        have htriangle : ‖y.val‖ ≤ ‖x‖ + ‖x-y.val‖ := by
          calc
            ‖y.val‖ = ‖(y.val-x)+x‖ := by congr 1 <;> abel
            _ ≤ ‖y.val-x‖ + ‖x‖ := norm_add_le _ _
            _ = ‖x‖ + ‖y.val-x‖ := by ac_rfl
            _ = ‖x‖ + ‖x-y.val‖ := by rw [hnormSymm]
        have hxlo : a' ≤ ‖x‖ := by
          change a-r ≤ ‖x‖
          linarith [y.property.1, htriangle, hnormDiff]
        have hxhi : ‖x‖ ≤ b' := by
          have htriangle' : ‖x‖ ≤ ‖x-y.val‖ + ‖y.val‖ := by
            calc
              ‖x‖ = ‖(x-y.val)+y.val‖ := by congr 1 <;> abel
              _ ≤ ‖x-y.val‖ + ‖y.val‖ := norm_add_le _ _
          change ‖x‖ ≤ b+r
          linarith [y.property.2, htriangle', hnormDiff]
        have hxMoving := hann d.ε d.hε d.hε₀ x hxlo hxhi
        have hC2 := costaPhysicalHoleRescaledJacobiReadout_contDiffAt_of_inside
          hHM α ε₀ d x hxMoving
        have hC1 : ContDiffAt ℝ 1 hgrad x := by
          dsimp [hgrad]
          exact hC2.fderiv_right (by norm_num)
        exact hC1.differentiableAt (by norm_num)
      have hderivBound (x : ℂ) (hx : x ∈ s) : ‖fderiv ℝ hgrad x‖ ≤
          1 / Real.pi ^ 2 := by
        have hxball : dist x y.val < r := by simpa [s, Metric.mem_ball] using hx
        have hnormDiff : ‖x-y.val‖ < r := by
          rw [← dist_eq_norm]
          exact hxball
        have hnormSymm : ‖y.val-x‖ = ‖x-y.val‖ := norm_sub_rev y.val x
        have htriangle : ‖y.val‖ ≤ ‖x‖ + ‖x-y.val‖ := by
          calc
            ‖y.val‖ = ‖(y.val-x)+x‖ := by congr 1 <;> abel
            _ ≤ ‖y.val-x‖ + ‖x‖ := norm_add_le _ _
            _ = ‖x‖ + ‖y.val-x‖ := by ac_rfl
            _ = ‖x‖ + ‖x-y.val‖ := by rw [hnormSymm]
        have hxlo : a' ≤ ‖x‖ := by
          change a-r ≤ ‖x‖
          linarith [y.property.1, htriangle, hnormDiff]
        have hxhi : ‖x‖ ≤ b' := by
          have htriangle' : ‖x‖ ≤ ‖x-y.val‖ + ‖y.val‖ := by
            calc
              ‖x‖ = ‖(x-y.val)+y.val‖ := by congr 1 <;> abel
              _ ≤ ‖x-y.val‖ + ‖y.val‖ := norm_add_le _ _
          change ‖x‖ ≤ b+r
          linarith [y.property.2, htriangle', hnormDiff]
        have hxMoving := hann d.ε d.hε d.hε₀ x hxlo hxhi
        have hsecond := costaPhysicalHoleRescaledJacobiReadout_second_fderiv_norm_le
          hHM d.ε d.hε d.hεscale α d.u x hxMoving
        calc
          ‖fderiv ℝ hgrad x‖ ≤ ‖d.u‖ / Real.pi ^ 2 := by
            simpa [hgrad] using hsecond
          _ ≤ 1 / Real.pi ^ 2 :=
            div_le_div_of_nonneg_right d.hu (sq_nonneg Real.pi)
      have hmv := hsegment.norm_image_sub_le_of_norm_fderiv_le
        (fun x hx => hderiv x hx) (fun x hx => hderivBound x hx) hyin hzin
      have hdistCLM :
          dist (hgrad y.val) (hgrad z.val) = ‖hgrad y.val-hgrad z.val‖ :=
        dist_eq_norm (hgrad y.val) (hgrad z.val)
      calc
        dist (costaRescaledGradientFieldFamily hHM a b α ε₀ d y)
            (costaRescaledGradientFieldFamily hHM a b α ε₀ d z) =
          dist (hgrad y.val) (hgrad z.val) := rfl
        _ = ‖hgrad y.val-hgrad z.val‖ := hdistCLM
        _ = ‖hgrad z.val-hgrad y.val‖ := by rw [norm_sub_rev]
        _ ≤ (1 / Real.pi ^ 2) * ‖z.val-y.val‖ := hmv
        _ = (1 / Real.pi ^ 2) * dist y z := by
          rw [norm_sub_rev, hdistNorm]
        _ = modulus (dist y z) := by
          dsimp [modulus]
          rw [if_pos hclose]
    · have hyBound : ‖costaRescaledGradientFieldFamily hHM a b α ε₀ d y‖ ≤
          1 / Real.pi := by
        calc
          ‖costaRescaledGradientFieldFamily hHM a b α ε₀ d y‖ ≤ ‖d.u‖ / Real.pi :=
            costaPhysicalHoleRescaledJacobiReadout_fderiv_norm_le
              hHM d.ε d.hε α d.u y.val hy
          _ ≤ 1 / Real.pi := div_le_div_of_nonneg_right d.hu Real.pi_pos.le
      have hzBound : ‖costaRescaledGradientFieldFamily hHM a b α ε₀ d z‖ ≤
          1 / Real.pi := by
        calc
          ‖costaRescaledGradientFieldFamily hHM a b α ε₀ d z‖ ≤ ‖d.u‖ / Real.pi :=
            costaPhysicalHoleRescaledJacobiReadout_fderiv_norm_le
              hHM d.ε d.hε α d.u z.val hz
          _ ≤ 1 / Real.pi := div_le_div_of_nonneg_right d.hu Real.pi_pos.le
      calc
        dist (costaRescaledGradientFieldFamily hHM a b α ε₀ d y)
            (costaRescaledGradientFieldFamily hHM a b α ε₀ d z) =
          ‖costaRescaledGradientFieldFamily hHM a b α ε₀ d y -
            costaRescaledGradientFieldFamily hHM a b α ε₀ d z‖ :=
              dist_eq_norm _ _
        _ ≤ ‖costaRescaledGradientFieldFamily hHM a b α ε₀ d y‖ +
            ‖costaRescaledGradientFieldFamily hHM a b α ε₀ d z‖ :=
              norm_sub_le _ _
        _ ≤ 1 / Real.pi + 1 / Real.pi := add_le_add hyBound hzBound
        _ = modulus (dist y z) := by
          dsimp [modulus]
          rw [if_neg hclose]
          ring

/-- Arzelà–Ascoli compactness for the full rescaled gradient on a fixed
exterior annulus. -/
theorem costaPhysicalHoleRescaledGradient_field_closure_compact_on_annulus
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (ha : 1 < a) (hab : a ≤ b) (α : ℝ≥0) (hα : 0 < (α : ℝ)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∃ B : CostaRescaledHessianDatum hHM α ε₀ →
          CostaRescaledAnnulus a b →ᵇ CostaRescaledGradientCLM,
          (∀ d y, B d y = costaRescaledGradientFieldFamily hHM a b α ε₀ d y) ∧
          IsCompact (closure (Set.range B)) := by
  obtain ⟨ε₀, hε₀, hann, hEquicont⟩ :=
    costaPhysicalHoleRescaledGradient_fields_equicontinuous_on_annulus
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
  have hcontinuous (d : CostaRescaledHessianDatum hHM α ε₀) :
      Continuous (costaRescaledGradientFieldFamily hHM a b α ε₀ d) := by
    have hsingle : Equicontinuous (fun _ : Unit =>
        costaRescaledGradientFieldFamily hHM a b α ε₀ d) :=
      hEquicont.comp (fun _ : Unit => d)
    exact (equicontinuous_unique).mp hsingle
  let toBCF (d : CostaRescaledHessianDatum hHM α ε₀) :
      CostaRescaledAnnulus a b →ᵇ CostaRescaledGradientCLM :=
    BoundedContinuousFunction.mkOfCompact
      ⟨costaRescaledGradientFieldFamily hHM a b α ε₀ d, hcontinuous d⟩
  let A : Set (CostaRescaledAnnulus a b →ᵇ CostaRescaledGradientCLM) :=
    Set.range toBCF
  have hAequicont : Equicontinuous ((↑) : A → CostaRescaledAnnulus a b →
      CostaRescaledGradientCLM) := by
    have hBCFequicont : Equicontinuous (fun d y => toBCF d y) := by
      simpa [toBCF] using hEquicont
    let preimage : A → CostaRescaledHessianDatum hHM α ε₀ := fun f =>
      Classical.choose (Set.mem_range.mp f.property)
    have hpreimage (f : A) : toBCF (preimage f) = f.val :=
      Classical.choose_spec (Set.mem_range.mp f.property)
    have hAequicont' : Equicontinuous (fun f : A =>
        fun y => toBCF (preimage f) y) := hBCFequicont.comp preimage
    have heq : (fun f : A => fun y => toBCF (preimage f) y) = fun f y => f.val y := by
      funext f y
      exact congrArg (fun g : CostaRescaledAnnulus a b →ᵇ CostaRescaledGradientCLM => g y)
        (hpreimage f)
    rw [← heq]
    exact hAequicont'
  let R : ℝ := 1 / Real.pi
  have hrange : ∀ (f : CostaRescaledAnnulus a b →ᵇ CostaRescaledGradientCLM)
      (y : CostaRescaledAnnulus a b), f ∈ A →
        f y ∈ Metric.closedBall (0 : CostaRescaledGradientCLM) R := by
    intro f y hf
    rcases Set.mem_range.mp hf with ⟨d, rfl⟩
    have hy := hann d.ε d.hε d.hε₀ y.val y.property.1 y.property.2
    have hgrad := costaPhysicalHoleRescaledJacobiReadout_fderiv_norm_le
      hHM d.ε d.hε α d.u y.val hy
    have hbound : ‖costaRescaledGradientFieldFamily hHM a b α ε₀ d y‖ ≤ R := by
      calc
        ‖costaRescaledGradientFieldFamily hHM a b α ε₀ d y‖ ≤ ‖d.u‖ / Real.pi := by
          simpa [costaRescaledGradientFieldFamily] using hgrad
        _ ≤ R := div_le_div_of_nonneg_right d.hu Real.pi_pos.le
    change dist (costaRescaledGradientFieldFamily hHM a b α ε₀ d y) 0 ≤ R
    calc
      dist (costaRescaledGradientFieldFamily hHM a b α ε₀ d y) 0 =
          ‖costaRescaledGradientFieldFamily hHM a b α ε₀ d y - 0‖ := by
            exact dist_eq_norm (costaRescaledGradientFieldFamily hHM a b α ε₀ d y) 0
      _ = ‖costaRescaledGradientFieldFamily hHM a b α ε₀ d y‖ := by
        exact congrArg norm (sub_zero (costaRescaledGradientFieldFamily hHM a b α ε₀ d y))
      _ ≤ R := hbound
  letI : ProperSpace CostaRescaledGradientCLM :=
    FiniteDimensional.proper ℝ CostaRescaledGradientCLM
  have hcompactRange : IsCompact (Metric.closedBall (0 : CostaRescaledGradientCLM) R) :=
    isCompact_closedBall _ _
  have hclosure : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli
      (Metric.closedBall (0 : CostaRescaledGradientCLM) R) hcompactRange A hrange hAequicont
  refine ⟨ε₀, hε₀, toBCF, ?_, hclosure⟩
  intro d y
  rfl


/-- The actual scalar rescaled source fields on a fixed annulus. -/
def costaRescaledValueFieldFamily
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ) (α : ℝ≥0)
    (ε₀ : ℝ) (d : CostaRescaledHessianDatum hHM α ε₀)
    (y : CostaRescaledAnnulus a b) : ℝ :=
  costaPhysicalHoleRescaledJacobiReadout hHM d.ε d.hε α d.u y.val

/-- The actual rescaled values are equicontinuous on a fixed exterior
annulus. The gradient bound controls close pairs along a segment in an
expanded annulus; the local weight estimate bounds distant pairs. -/
theorem costaPhysicalHoleRescaledValue_fields_equicontinuous_on_annulus
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (ha : 1 < a) (hab : a ≤ b) (α : ℝ≥0) (hα : 0 < (α : ℝ)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      (∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ε * b ≤ costaArticleScaleRadius hHM) ∧
      (∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ,
        a ≤ ‖y‖ → ‖y‖ ≤ b →
          omega + (ε / Real.pi) • y ∈ costaPhysicalHoleInteriorLift ε) ∧
      Equicontinuous (costaRescaledValueFieldFamily hHM a b α ε₀) := by
  let r : ℝ := (a - 1) / 4
  let a' : ℝ := a - r
  let b' : ℝ := b + r
  have hr : 0 < r := by dsimp [r]; positivity
  have ha' : 1 < a' := by dsimp [a', r]; nlinarith [ha]
  have ha'a : a' ≤ a := by dsimp [a']; linarith
  have hbb' : b ≤ b' := by dsimp [b']; linarith
  have hab' : a' ≤ b' := le_trans ha'a (le_trans hab hbb')
  have hb : 0 < b := by linarith [ha, hab]
  obtain ⟨εdom, hεdom, hann⟩ :=
    costaPhysicalHoleInteriorLift_contains_rescaled_annulus_eventually
      hHM a' b' ha' hab'
  let εlocal : ℝ := costaArticleScaleRadius hHM / b
  have hεlocal : 0 < εlocal := by
    dsimp [εlocal]
    exact div_pos (costaArticleScaleRadius_pos hHM) hb
  let ε₀ : ℝ := min εdom εlocal
  have hε₀ : 0 < ε₀ := lt_min hεdom hεlocal
  have hdomain (ε : ℝ) (hε : 0 < ε) (hε₀' : ε < ε₀) : ε < εdom :=
    lt_of_lt_of_le hε₀' (min_le_left _ _)
  have hlocalScale (ε : ℝ) (hε : 0 < ε) (hε₀' : ε < ε₀) :
      ε * b ≤ costaArticleScaleRadius hHM := by
    have hεlocal' : ε < εlocal := lt_of_lt_of_le hε₀' (min_le_right _ _)
    have hmul : ε * b < costaArticleScaleRadius hHM := by
      dsimp [εlocal] at hεlocal'
      exact (lt_div_iff₀ hb).mp hεlocal'
    exact le_of_lt hmul
  let modulus : ℝ → ℝ := fun d =>
    if d < r then d / Real.pi else 3 * b
  have hmodNear : (fun d : ℝ => modulus d) =ᶠ[𝓝 0]
      fun d => d / Real.pi := by
    filter_upwards [Iio_mem_nhds hr] with d hd
    change d < r at hd
    dsimp [modulus]
    rw [if_pos hd]
  have hlinear : Tendsto (fun d : ℝ => d / Real.pi)
      (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_id (x := (0 : ℝ)).div_const Real.pi).tendsto
  have hmod : Tendsto modulus (𝓝 0) (𝓝 0) := by
    apply Tendsto.congr' hmodNear.symm
    exact hlinear
  have hbound (d : CostaRescaledHessianDatum hHM α ε₀)
      (y : CostaRescaledAnnulus a b) :
      ‖costaRescaledValueFieldFamily hHM a b α ε₀ d y‖ ≤ (3 / 2 : ℝ) * b := by
    have hy := hann d.ε d.hε (hdomain d.ε d.hε d.hε₀) y.val
      (le_trans ha'a y.property.1) (le_trans y.property.2 hbb')
    have hlocal : d.ε * ‖y.val‖ ≤ costaArticleScaleRadius hHM := by
      calc
        d.ε * ‖y.val‖ ≤ d.ε * b :=
          mul_le_mul_of_nonneg_left y.property.2 (le_of_lt d.hε)
        _ ≤ costaArticleScaleRadius hHM := hlocalScale d.ε d.hε d.hε₀
    have hval := costaPhysicalHoleRescaledJacobiReadout_norm_le_local
      hHM d.ε d.hε α d.u y.val hy hlocal
    calc
      ‖costaRescaledValueFieldFamily hHM a b α ε₀ d y‖ ≤
          (3 / 2 : ℝ) * ‖y.val‖ * ‖d.u‖ := by
        simpa [costaRescaledValueFieldFamily] using hval
      _ ≤ ((3 / 2 : ℝ) * b) * ‖d.u‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg d.u)
        exact mul_le_mul_of_nonneg_left y.property.2 (by norm_num)
      _ ≤ ((3 / 2 : ℝ) * b) * 1 :=
        mul_le_mul_of_nonneg_left d.hu (by positivity)
      _ = (3 / 2 : ℝ) * b := by ring
  refine ⟨ε₀, hε₀, hlocalScale, ?_, ?_⟩
  · intro ε hε hε₀' y hylo hyhi
    exact hann ε hε (hdomain ε hε hε₀') y (le_trans ha'a hylo)
      (le_trans hyhi hbb')
  · refine Metric.equicontinuous_of_continuity_modulus modulus hmod
      (costaRescaledValueFieldFamily hHM a b α ε₀) ?_
    intro y z d
    have hylo := le_trans ha'a y.property.1
    have hyhi := le_trans y.property.2 hbb'
    have hzlo := le_trans ha'a z.property.1
    have hzhi := le_trans z.property.2 hbb'
    have hy := hann d.ε d.hε (hdomain d.ε d.hε d.hε₀) y.val hylo hyhi
    have hz := hann d.ε d.hε (hdomain d.ε d.hε d.hε₀) z.val hzlo hzhi
    have hdistNorm : ‖y.val-z.val‖ = dist y z := by
      calc
        ‖y.val-z.val‖ = dist y.val z.val := by rw [dist_eq_norm]
        _ = dist y z := rfl
    by_cases hclose : dist y z < r
    · let s : Set ℂ := Metric.ball y.val r
      have hyin : y.val ∈ s := by
        simp [s, Metric.mem_ball, hr]
      have hzin : z.val ∈ s := by
        change dist z.val y.val < r
        rw [dist_comm]
        exact hclose
      have hsegment : Convex ℝ s := convex_ball y.val r
      let f : ℂ → ℝ :=
        costaPhysicalHoleRescaledJacobiReadout hHM d.ε d.hε α d.u
      have hring (x : ℂ) (hx : x ∈ s) : a' ≤ ‖x‖ ∧ ‖x‖ ≤ b' := by
        have hxball : dist x y.val < r := by simpa [s, Metric.mem_ball] using hx
        have hnormDiff : ‖x-y.val‖ < r := by
          rw [← dist_eq_norm]
          exact hxball
        have hnormSymm : ‖y.val-x‖ = ‖x-y.val‖ := norm_sub_rev y.val x
        have htriangle : ‖y.val‖ ≤ ‖x‖ + ‖x-y.val‖ := by
          calc
            ‖y.val‖ = ‖(y.val-x)+x‖ := by congr 1 <;> abel
            _ ≤ ‖y.val-x‖ + ‖x‖ := norm_add_le _ _
            _ = ‖x‖ + ‖y.val-x‖ := by ac_rfl
            _ = ‖x‖ + ‖x-y.val‖ := by rw [hnormSymm]
        have hxlo : a' ≤ ‖x‖ := by
          change a-r ≤ ‖x‖
          linarith [y.property.1, htriangle, hnormDiff]
        have htriangle' : ‖x‖ ≤ ‖x-y.val‖ + ‖y.val‖ := by
          calc
            ‖x‖ = ‖(x-y.val)+y.val‖ := by congr 1 <;> abel
            _ ≤ ‖x-y.val‖ + ‖y.val‖ := norm_add_le _ _
        have hxhi : ‖x‖ ≤ b' := by
          change ‖x‖ ≤ b+r
          linarith [y.property.2, htriangle', hnormDiff]
        exact ⟨hxlo, hxhi⟩
      have hderiv (x : ℂ) (hx : x ∈ s) : DifferentiableAt ℝ f x := by
        have hxMoving := hann d.ε d.hε (hdomain d.ε d.hε d.hε₀) x
          (hring x hx).1 (hring x hx).2
        have hC2 := costaPhysicalHoleRescaledJacobiReadout_contDiffAt_of_inside
          hHM α ε₀ d x hxMoving
        exact hC2.differentiableAt (by norm_num)
      have hderivBound (x : ℂ) (hx : x ∈ s) :
          ‖fderiv ℝ f x‖ ≤ 1 / Real.pi := by
        have hxMoving := hann d.ε d.hε (hdomain d.ε d.hε d.hε₀) x
          (hring x hx).1 (hring x hx).2
        have hgrad := costaPhysicalHoleRescaledJacobiReadout_fderiv_norm_le
          hHM d.ε d.hε α d.u x hxMoving
        calc
          ‖fderiv ℝ f x‖ ≤ ‖d.u‖ / Real.pi := by simpa [f] using hgrad
          _ ≤ 1 / Real.pi := div_le_div_of_nonneg_right d.hu Real.pi_pos.le
      have hmv := hsegment.norm_image_sub_le_of_norm_fderiv_le
        (fun x hx => hderiv x hx) (fun x hx => hderivBound x hx) hyin hzin
      calc
        dist (costaRescaledValueFieldFamily hHM a b α ε₀ d y)
            (costaRescaledValueFieldFamily hHM a b α ε₀ d z) =
          ‖f y.val-f z.val‖ := by
            change dist (f y.val) (f z.val) = ‖f y.val-f z.val‖
            exact dist_eq_norm _ _
        _ = ‖f z.val-f y.val‖ := by rw [norm_sub_rev]
        _ ≤ (1 / Real.pi) * ‖z.val-y.val‖ := hmv
        _ = (1 / Real.pi) * dist y z := by rw [norm_sub_rev, hdistNorm]
        _ = modulus (dist y z) := by
          dsimp [modulus]
          rw [if_pos hclose]
          rw [div_eq_mul_inv]
          ring
    · have hybound := hbound d y
      have hzbound := hbound d z
      calc
        dist (costaRescaledValueFieldFamily hHM a b α ε₀ d y)
            (costaRescaledValueFieldFamily hHM a b α ε₀ d z) =
          ‖costaRescaledValueFieldFamily hHM a b α ε₀ d y -
            costaRescaledValueFieldFamily hHM a b α ε₀ d z‖ :=
              dist_eq_norm _ _
        _ ≤ ‖costaRescaledValueFieldFamily hHM a b α ε₀ d y‖ +
            ‖costaRescaledValueFieldFamily hHM a b α ε₀ d z‖ :=
              norm_sub_le _ _
        _ ≤ (3 / 2 : ℝ) * b + (3 / 2 : ℝ) * b := add_le_add hybound hzbound
        _ = modulus (dist y z) := by
          dsimp [modulus]
          rw [if_neg hclose]
          ring

/-- Arzelà–Ascoli compactness for the actual rescaled value fields on a fixed
exterior annulus. -/
theorem costaPhysicalHoleRescaledValue_field_closure_compact_on_annulus
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (ha : 1 < a) (hab : a ≤ b) (α : ℝ≥0) (hα : 0 < (α : ℝ)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∃ B : CostaRescaledHessianDatum hHM α ε₀ →
          CostaRescaledAnnulus a b →ᵇ ℝ,
          (∀ d y, B d y = costaRescaledValueFieldFamily hHM a b α ε₀ d y) ∧
          IsCompact (closure (Set.range B)) := by
  obtain ⟨ε₀, hε₀, hlocalScale, hann, hEquicont⟩ :=
    costaPhysicalHoleRescaledValue_fields_equicontinuous_on_annulus
      hHM a b ha hab α hα
  have hb : 0 < b := by linarith [ha, hab]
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
  have hcontinuous (d : CostaRescaledHessianDatum hHM α ε₀) :
      Continuous (costaRescaledValueFieldFamily hHM a b α ε₀ d) := by
    have hsingle : Equicontinuous (fun _ : Unit =>
        costaRescaledValueFieldFamily hHM a b α ε₀ d) :=
      hEquicont.comp (fun _ : Unit => d)
    exact (equicontinuous_unique).mp hsingle
  let toBCF (d : CostaRescaledHessianDatum hHM α ε₀) :
      CostaRescaledAnnulus a b →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨costaRescaledValueFieldFamily hHM a b α ε₀ d, hcontinuous d⟩
  let A : Set (CostaRescaledAnnulus a b →ᵇ ℝ) := Set.range toBCF
  have hAequicont : Equicontinuous ((↑) : A → CostaRescaledAnnulus a b → ℝ) := by
    have hBCFequicont : Equicontinuous (fun d y => toBCF d y) := by
      simpa [toBCF] using hEquicont
    let preimage : A → CostaRescaledHessianDatum hHM α ε₀ := fun f =>
      Classical.choose (Set.mem_range.mp f.property)
    have hpreimage (f : A) : toBCF (preimage f) = f.val :=
      Classical.choose_spec (Set.mem_range.mp f.property)
    have hAequicont' : Equicontinuous (fun f : A =>
        fun y => toBCF (preimage f) y) := hBCFequicont.comp preimage
    have heq : (fun f : A => fun y => toBCF (preimage f) y) = fun f y => f.val y := by
      funext f y
      exact congrArg (fun g : CostaRescaledAnnulus a b →ᵇ ℝ => g y) (hpreimage f)
    rw [← heq]
    exact hAequicont'
  let R : ℝ := (3 / 2) * b
  have hrange : ∀ (f : CostaRescaledAnnulus a b →ᵇ ℝ)
      (y : CostaRescaledAnnulus a b), f ∈ A → f y ∈ Set.Icc (-R) R := by
    intro f y hf
    rcases Set.mem_range.mp hf with ⟨d, rfl⟩
    have hy := hann d.ε d.hε d.hε₀ y.val y.property.1 y.property.2
    have hlocal : d.ε * ‖y.val‖ ≤ costaArticleScaleRadius hHM := by
      calc
        d.ε * ‖y.val‖ ≤ d.ε * b :=
          mul_le_mul_of_nonneg_left y.property.2 (le_of_lt d.hε)
        _ ≤ costaArticleScaleRadius hHM :=
          hlocalScale d.ε d.hε d.hε₀
    have hval := costaPhysicalHoleRescaledJacobiReadout_norm_le_local
      hHM d.ε d.hε α d.u y.val hy hlocal
    have hbound :
        ‖costaRescaledValueFieldFamily hHM a b α ε₀ d y‖ ≤ R := by
      calc
        ‖costaRescaledValueFieldFamily hHM a b α ε₀ d y‖ ≤
            (3 / 2 : ℝ) * ‖y.val‖ * ‖d.u‖ := by
          simpa [costaRescaledValueFieldFamily] using hval
        _ ≤ ((3 / 2 : ℝ) * b) * ‖d.u‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg d.u)
          exact mul_le_mul_of_nonneg_left y.property.2 (by norm_num)
        _ ≤ ((3 / 2 : ℝ) * b) * 1 :=
          mul_le_mul_of_nonneg_left d.hu (by positivity)
        _ = R := by simp [R]
    have habs :
        |costaRescaledValueFieldFamily hHM a b α ε₀ d y| ≤ R := by
      simpa [Real.norm_eq_abs] using hbound
    change costaRescaledValueFieldFamily hHM a b α ε₀ d y ∈ Set.Icc (-R) R
    exact abs_le.mp habs
  have hcompactRange : IsCompact (Set.Icc (-R) R) := isCompact_Icc
  have hclosure : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Set.Icc (-R) R) hcompactRange A
      hrange hAequicont
  refine ⟨ε₀, hε₀, toBCF, ?_, hclosure⟩
  intro d y
  simp [toBCF, BoundedContinuousFunction.mkOfCompact_apply]


/-- A synchronized annular value and gradient limit has the expected
Fréchet derivative on the open annulus, provided every moving source is
defined there. The conclusion is local to the open annulus; this does not
assert any boundary trace or compatibility for the Hessian limit. -/
theorem costaPhysicalHoleRescaledValue_limit_has_gradient_on_open_annulus
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (ha : 1 < a) (hab : a ≤ b) (α : ℝ≥0) (ε₀ : ℝ)
    (sequence : ℕ → CostaRescaledHessianDatum hHM α ε₀)
    (Bv : CostaRescaledHessianDatum hHM α ε₀ →
      CostaRescaledAnnulus a b →ᵇ ℝ)
    (Bg : CostaRescaledHessianDatum hHM α ε₀ →
      CostaRescaledAnnulus a b →ᵇ CostaRescaledGradientCLM)
    (hBv : ∀ d y, Bv d y = costaRescaledValueFieldFamily hHM a b α ε₀ d y)
    (hBg : ∀ d y, Bg d y = costaRescaledGradientFieldFamily hHM a b α ε₀ d y)
    (limitV : CostaRescaledAnnulus a b →ᵇ ℝ)
    (limitG : CostaRescaledAnnulus a b →ᵇ CostaRescaledGradientCLM)
    (hlimV : Tendsto (fun n => Bv (sequence n)) atTop (𝓝 limitV))
    (hlimG : Tendsto (fun n => Bg (sequence n)) atTop (𝓝 limitG))
    (hmoving : ∀ n x, a ≤ ‖x‖ → ‖x‖ ≤ b →
      omega + ((sequence n).ε / Real.pi) • x ∈
        costaPhysicalHoleInteriorLift (sequence n).ε) :
    ∀ x : ℂ, a < ‖x‖ → ‖x‖ < b →
      HasFDerivAt
        (fun z : ℂ => if hz : a ≤ ‖z‖ ∧ ‖z‖ ≤ b then limitV ⟨z, hz⟩ else 0)
        ((if hz : a ≤ ‖x‖ ∧ ‖x‖ ≤ b then limitG ⟨x, hz⟩ else 0)) x := by
  let s : Set ℂ := {z | a < ‖z‖ ∧ ‖z‖ < b}
  have hs : IsOpen s := by
    dsimp [s]
    exact (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  let f : ℕ → ℂ → ℝ := fun n z =>
    costaPhysicalHoleRescaledJacobiReadout hHM (sequence n).ε
      (sequence n).hε α (sequence n).u z
  let f' : ℕ → ℂ → CostaRescaledGradientCLM :=
    fun n z => fderiv ℝ (f n) z
  let g : ℂ → ℝ := fun z =>
    if hz : a ≤ ‖z‖ ∧ ‖z‖ ≤ b then limitV ⟨z, hz⟩ else 0
  let g' : ℂ → CostaRescaledGradientCLM := fun z =>
    if hz : a ≤ ‖z‖ ∧ ‖z‖ ≤ b then limitG ⟨z, hz⟩ else 0
  have hvalueUniform : TendstoUniformlyOn f g atTop s := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have hnear := (Metric.tendsto_nhds.mp hlimV) δ hδ
    filter_upwards [hnear] with n hn x hx
    have hxann : a ≤ ‖x‖ ∧ ‖x‖ ≤ b :=
      ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hread : f n x = Bv (sequence n) ⟨x, hxann⟩ := by
      symm
      simpa [f, costaRescaledValueFieldFamily] using hBv (sequence n) ⟨x, hxann⟩
    have hlimit : g x = limitV ⟨x, hxann⟩ := by simp [g, hxann]
    calc
      dist (g x) (f n x) =
          dist (limitV ⟨x, hxann⟩) (Bv (sequence n) ⟨x, hxann⟩) := by
            rw [hread, hlimit]
      _ = dist (Bv (sequence n) ⟨x, hxann⟩) (limitV ⟨x, hxann⟩) :=
        dist_comm _ _
      _ ≤ dist (Bv (sequence n)) limitV :=
        BoundedContinuousFunction.dist_coe_le_dist
          (f := Bv (sequence n)) (g := limitV) ⟨x, hxann⟩
      _ < δ := hn
  have hgradientUniform : TendstoUniformlyOn f' g' atTop s := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have hnear := (Metric.tendsto_nhds.mp hlimG) δ hδ
    filter_upwards [hnear] with n hn x hx
    have hxann : a ≤ ‖x‖ ∧ ‖x‖ ≤ b :=
      ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hread :
        f' n x = Bg (sequence n) ⟨x, hxann⟩ := by
      symm
      simpa [f', f, costaRescaledValueFieldFamily,
        costaRescaledGradientFieldFamily] using hBg (sequence n) ⟨x, hxann⟩
    have hlimit : g' x = limitG ⟨x, hxann⟩ := by simp [g', hxann]
    calc
      dist (g' x) (f' n x) =
          dist (limitG ⟨x, hxann⟩) (Bg (sequence n) ⟨x, hxann⟩) := by
            rw [hread, hlimit]
      _ = dist (Bg (sequence n) ⟨x, hxann⟩) (limitG ⟨x, hxann⟩) :=
        dist_comm _ _
      _ ≤ dist (Bg (sequence n)) limitG :=
        BoundedContinuousFunction.dist_coe_le_dist
          (f := Bg (sequence n)) (g := limitG) ⟨x, hxann⟩
      _ < δ := hn
  have hderiv : ∀ n x, x ∈ s → HasFDerivAt (f n) (f' n x) x := by
    intro n x hx
    have hxann : a ≤ ‖x‖ ∧ ‖x‖ ≤ b :=
      ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hinside := hmoving n x hxann.1 hxann.2
    have hC2 := costaPhysicalHoleRescaledJacobiReadout_contDiffAt_of_inside
      hHM α ε₀ (sequence n) x hinside
    have hdifferentiable := hC2.differentiableAt (by norm_num)
    exact hdifferentiable.hasFDerivAt
  have hpointwise : ∀ x, x ∈ s → Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
    intro x hx
    exact hvalueUniform.tendsto_at hx
  intro x hxa hxb
  have hx : x ∈ s := ⟨hxa, hxb⟩
  exact hasFDerivAt_of_tendstoUniformlyOn hs hgradientUniform hderiv hpointwise hx

/-- The synchronized gradient and Hessian limits satisfy the derivative
identity on the open annulus, provided every moving source is defined there.
Together with the value-gradient adapter, this identifies the full limiting
jet locally; it does not supply boundary regularity. -/
theorem costaPhysicalHoleRescaledGradient_limit_has_hessian_on_open_annulus
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (ha : 1 < a) (hab : a ≤ b) (α : ℝ≥0) (ε₀ : ℝ)
    (sequence : ℕ → CostaRescaledHessianDatum hHM α ε₀)
    (Bg : CostaRescaledHessianDatum hHM α ε₀ →
      CostaRescaledAnnulus a b →ᵇ CostaRescaledGradientCLM)
    (Bh : CostaRescaledHessianDatum hHM α ε₀ →
      CostaRescaledAnnulus a b →ᵇ CostaRescaledHessianCLM)
    (hBg : ∀ d y, Bg d y = costaRescaledGradientFieldFamily hHM a b α ε₀ d y)
    (hBh : ∀ d y, Bh d y = costaRescaledHessianFieldFamily hHM a b α ε₀ d y)
    (limitG : CostaRescaledAnnulus a b →ᵇ CostaRescaledGradientCLM)
    (limitH : CostaRescaledAnnulus a b →ᵇ CostaRescaledHessianCLM)
    (hlimG : Tendsto (fun n => Bg (sequence n)) atTop (𝓝 limitG))
    (hlimH : Tendsto (fun n => Bh (sequence n)) atTop (𝓝 limitH))
    (hmoving : ∀ n x, a ≤ ‖x‖ → ‖x‖ ≤ b →
      omega + ((sequence n).ε / Real.pi) • x ∈
        costaPhysicalHoleInteriorLift (sequence n).ε) :
    ∀ x : ℂ, a < ‖x‖ → ‖x‖ < b →
      HasFDerivAt
        (fun z : ℂ => if hz : a ≤ ‖z‖ ∧ ‖z‖ ≤ b then limitG ⟨z, hz⟩ else 0)
        ((if hz : a ≤ ‖x‖ ∧ ‖x‖ ≤ b then limitH ⟨x, hz⟩ else 0)) x := by
  let s : Set ℂ := {z | a < ‖z‖ ∧ ‖z‖ < b}
  have hs : IsOpen s := by
    dsimp [s]
    exact (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  let f' : ℕ → ℂ → CostaRescaledGradientCLM := fun n z =>
    fderiv ℝ (costaPhysicalHoleRescaledJacobiReadout hHM (sequence n).ε
      (sequence n).hε α (sequence n).u) z
  let f'' : ℕ → ℂ → CostaRescaledHessianCLM :=
    fun n z => fderiv ℝ (f' n) z
  let g' : ℂ → CostaRescaledGradientCLM := fun z =>
    if hz : a ≤ ‖z‖ ∧ ‖z‖ ≤ b then limitG ⟨z, hz⟩ else 0
  let g'' : ℂ → CostaRescaledHessianCLM := fun z =>
    if hz : a ≤ ‖z‖ ∧ ‖z‖ ≤ b then limitH ⟨z, hz⟩ else 0
  have hgradientUniform : TendstoUniformlyOn f' g' atTop s := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have hnear := (Metric.tendsto_nhds.mp hlimG) δ hδ
    filter_upwards [hnear] with n hn x hx
    have hxann : a ≤ ‖x‖ ∧ ‖x‖ ≤ b :=
      ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hread : f' n x = Bg (sequence n) ⟨x, hxann⟩ := by
      symm
      simpa [f', costaRescaledGradientFieldFamily] using hBg (sequence n) ⟨x, hxann⟩
    have hlimit : g' x = limitG ⟨x, hxann⟩ := by simp [g', hxann]
    calc
      dist (g' x) (f' n x) =
          dist (limitG ⟨x, hxann⟩) (Bg (sequence n) ⟨x, hxann⟩) := by
            rw [hread, hlimit]
      _ = dist (Bg (sequence n) ⟨x, hxann⟩) (limitG ⟨x, hxann⟩) :=
        dist_comm _ _
      _ ≤ dist (Bg (sequence n)) limitG :=
        BoundedContinuousFunction.dist_coe_le_dist
          (f := Bg (sequence n)) (g := limitG) ⟨x, hxann⟩
      _ < δ := hn
  have hessianUniform : TendstoUniformlyOn f'' g'' atTop s := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    let embed : s → CostaRescaledAnnulus a b := fun x =>
      ⟨x.val, ⟨le_of_lt x.property.1, le_of_lt x.property.2⟩⟩
    have huniform :
        TendstoUniformly (fun n => Bh (sequence n)) limitH atTop :=
      (BoundedContinuousFunction.tendsto_iff_tendstoUniformly).mp hlimH
    have hcomposed := huniform.comp embed
    have hfamily :
        (fun (n : ℕ) (x : s) => f'' n x.val) =
          (fun (n : ℕ) (x : s) => Bh (sequence n) (embed x)) := by
      funext n x
      have hxann : a ≤ ‖x.val‖ ∧ ‖x.val‖ ≤ b :=
        ⟨le_of_lt x.property.1, le_of_lt x.property.2⟩
      change f'' n x.val = Bh (sequence n) ⟨x.val, hxann⟩
      simpa [f'', f', costaRescaledHessianFieldFamily,
        costaRescaledHessianField] using (hBh (sequence n) ⟨x.val, hxann⟩).symm
    have hlimit :
        (fun x : s => g'' x.val) =
          (fun x : s => limitH (embed x)) := by
      funext x
      have hxann : a ≤ ‖x.val‖ ∧ ‖x.val‖ ≤ b :=
        ⟨le_of_lt x.property.1, le_of_lt x.property.2⟩
      simp [g'', embed, hxann]
    simpa [Function.comp_def, hfamily, hlimit] using hcomposed
  have hderiv :
      ∀ n x, x ∈ s → HasFDerivAt (f' n) (f'' n x) x := by
    intro n x hx
    have hxann : a ≤ ‖x‖ ∧ ‖x‖ ≤ b :=
      ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hinside := hmoving n x hxann.1 hxann.2
    have hC2 := costaPhysicalHoleRescaledJacobiReadout_contDiffAt_of_inside
      hHM α ε₀ (sequence n) x hinside
    have hC1 : ContDiffAt ℝ 1 (f' n) x := by
      simpa [f'] using hC2.fderiv_right (by norm_num)
    exact (hC1.differentiableAt (by norm_num)).hasFDerivAt
  have hpointwise :
      ∀ x, x ∈ s → Tendsto (fun n => f' n x) atTop (𝓝 (g' x)) := by
    intro x hx
    exact hgradientUniform.tendsto_at hx
  intro x hxa hxb
  have hx : x ∈ s := ⟨hxa, hxb⟩
  exact hasFDerivAt_of_tendstoUniformlyOn hs hessianUniform hderiv hpointwise hx

end SteklovLean.Costa
