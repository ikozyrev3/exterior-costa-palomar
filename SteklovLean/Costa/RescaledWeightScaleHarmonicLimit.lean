module

public import SteklovLean.Costa.RescaledWeightScaleGlobalLimit

@[expose] public section

/-! The independent-scale diagonal limit is harmonic away from the collapsing
physical hole when the actual weighted Jacobi residual tends to zero. -/
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 120000

namespace SteklovLean.Costa

open Filter InnerProductSpace Laplacian
open scoped Topology NNReal BoundedContinuousFunction Laplacian

/-- If normalized actual sources are read at a scale tending to zero, their
synchronized independent-scale jet limit is harmonic on every fixed open
annulus with positive inner radius. The moving-domain, chart, and
weighted Jacobi-residual hypotheses refer to the actual physical-hole sources
and retain both the hole radius and observation scale. -/
theorem costaWeightScaleJet_limit_harmonic_on_open_annulus
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (ha : 0 < a) (α : ℝ≥0) (hα : α ≤ 1)
    (ε scale : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hscalePos : ∀ n, 0 < scale n)
    (hερ : ∀ n, ε n < costaWeightedSourceValueHolderRadius hHM)
    (hscale : Tendsto scale atTop (𝓝 0))
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (F : ℕ → CostaRescaledAnnulus a b →ᵇ CostaWeightScaleJet)
    (L : CostaRescaledAnnulus a b →ᵇ CostaWeightScaleJet)
    (hlim : Tendsto F atTop (𝓝 L))
    (hactual : ∀ᶠ n in atTop, ∀ y : CostaRescaledAnnulus a b,
      F n y = costaWeightScaleActualJetField hHM α
        (ε n) (hε n) (u n) (scale n) y.val)
    (hmoving : ∀ (n : ℕ) (y : CostaRescaledAnnulus a b),
      omega + (scale n / Real.pi) • y.val ∈ costaPhysicalHoleInteriorLift (ε n))
    (hchart : ∀ n, scale n * b ≤ costaArticleScaleRadius hHM)
    (hY : Tendsto (fun n =>
      ‖costaWeightedHoleJacobi hHM (ε n) (hε n) (hερ n) α hα (u n)‖)
      atTop (𝓝 0))
    (hvalueDerivative : ∀ x : ℂ, a < ‖x‖ → ‖x‖ < b →
      HasFDerivAt (costaWeightScaleJetLimitValue a b L)
        (costaWeightScaleJetLimitGradient a b L x) x)
    (hgradientDerivative : ∀ x : ℂ, a < ‖x‖ → ‖x‖ < b →
      HasFDerivAt (costaWeightScaleJetLimitGradient a b L)
        (costaWeightScaleJetLimitHessian a b L x) x) :
    ∀ x : ℂ, a < ‖x‖ → ‖x‖ < b →
      Δ (costaWeightScaleJetLimitValue a b L) x = 0 := by
  let s : Set ℂ := {x | a < ‖x‖ ∧ ‖x‖ < b}
  have hs : IsOpen s := by
    dsimp [s]
    exact (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  let f : ℂ → ℝ := costaWeightScaleJetLimitValue a b L
  let g : ℂ → CostaRescaledGradientCLM := costaWeightScaleJetLimitGradient a b L
  let H : ℂ → CostaRescaledHessianCLM := costaWeightScaleJetLimitHessian a b L
  let trace : CostaRescaledHessianCLM → ℝ := fun T => T 1 1 + T Complex.I Complex.I
  have htraceContinuous : Continuous trace := by
    dsimp [trace]
    fun_prop
  intro x hxa hxb
  have hxann : a ≤ ‖x‖ ∧ ‖x‖ ≤ b := ⟨le_of_lt hxa, le_of_lt hxb⟩
  let y : CostaRescaledAnnulus a b := ⟨x, hxann⟩
  have hfg : HasFDerivAt f (g x) x := by
    simpa [f, g] using hvalueDerivative x hxa hxb
  have hgf : HasFDerivAt g (H x) x := by
    simpa [g, H] using hgradientDerivative x hxa hxb
  have hgradEq : fderiv ℝ f =ᶠ[𝓝 x] g := by
    filter_upwards [hs.mem_nhds ⟨hxa, hxb⟩] with z hz
    have h := hvalueDerivative z hz.1 hz.2
    simpa [f, g] using h.fderiv
  have hsecond : HasFDerivAt (fderiv ℝ f) (H x) x :=
    hgf.congr_of_eventuallyEq hgradEq
  have hsecondValue : fderiv ℝ (fderiv ℝ f) x = H x := hsecond.fderiv
  have hlimitLaplacian : Δ f x = trace (H x) := by
    rw [laplacian_eq_iteratedFDeriv_complexPlane]
    simp only [iteratedFDeriv_two_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hsecondValue]

  have hjetAt : Tendsto (fun n => F n y) atTop (𝓝 (L y)) := by
    exact (continuous_eval_const y).continuousAt.tendsto.comp hlim
  have hvalueJet : Tendsto (fun n => (F n y).1) atTop (𝓝 (L y).1) := by
    have hc : Continuous (fun z : CostaWeightScaleJet => z.1) := by fun_prop
    exact hc.continuousAt.tendsto.comp hjetAt
  have htraceJet : Tendsto (fun n => trace (F n y).2.2) atTop
      (𝓝 (trace (L y).2.2)) := by
    have hc : Continuous (fun z : CostaWeightScaleJet => trace z.2.2) := by
      fun_prop
    exact hc.continuousAt.tendsto.comp hjetAt

  let fn : ℕ → ℂ → ℝ := fun n =>
    costaPhysicalHoleWeightScaleJacobiReadout hHM (ε n) (hε n) α (u n) (scale n)
  have hvalueActual : Tendsto (fun n => fn n x) atTop (𝓝 (f x)) := by
    have heq : (fun n => fn n x) =ᶠ[atTop] fun n => (F n y).1 := by
      filter_upwards [hactual] with n hn
      have hjet : F n y = (fn n x, (fderiv ℝ (fn n) x,
          fderiv ℝ (fun t => fderiv ℝ (fn n) t) x)) := by
        simpa [fn, costaWeightScaleActualJetField] using hn y
      exact (congrArg Prod.fst hjet).symm
    have hlimitEq : (L y).1 = f x := by
      simp [f, y, costaWeightScaleJetLimitValue, hxann]
    simpa [hlimitEq] using Filter.Tendsto.congr' heq.symm hvalueJet

  have hscalePi : Tendsto (fun n => scale n / Real.pi) atTop (𝓝 0) := by
    simpa using hscale.div_const Real.pi
  have hscaleSq : Tendsto (fun n => (scale n / Real.pi) ^ 2) atTop (𝓝 0) := by
    simpa using hscalePi.pow 2
  have hz : Tendsto (fun n => omega + (scale n / Real.pi) • x) atTop (𝓝 omega) := by
    have hcont : Continuous (fun r : ℝ => omega + r • x) := by fun_prop
    simpa [Function.comp_def] using hcont.continuousAt.tendsto.comp hscalePi
  have hpotential : Tendsto
      (fun n => costaCompactifiedPotentialCover
        (omega + (scale n / Real.pi) • x)) atTop
      (𝓝 (costaCompactifiedPotentialCover omega)) :=
    (contDiffAt_costaCompactifiedPotentialCover omega).continuousAt.tendsto.comp hz
  have hsmall : Tendsto (fun n => (scale n / Real.pi) ^ 2 *
      costaCompactifiedPotentialCover (omega + (scale n / Real.pi) • x) * fn n x)
      atTop (𝓝 0) := by
    have h := (hscaleSq.mul hpotential).mul hvalueActual
    simpa [fn, mul_assoc] using h

  let q : ∀ n, CostaPhysicalHoleCarrier (ε n) := fun n =>
    costaPhysicalHoleInteriorReading (ε n) ⟨
      omega + (scale n / Real.pi) • x, by
        simpa [y] using hmoving n y⟩
  let κ : ℝ := min 1 (a / 2)
  have hκpos : 0 < κ := by
    dsimp [κ]
    exact lt_min (by norm_num) (by positivity)
  have hκscaleWeight : ∀ n,
      κ * scale n ≤ costaPhysicalHoleWeight hHM (ε n) (q n) := by
    intro n
    have hlocal : scale n * ‖x‖ ≤ costaArticleScaleRadius hHM := by
      calc
        scale n * ‖x‖ ≤ scale n * b :=
          mul_le_mul_of_nonneg_left hxann.2 (hscalePos n).le
        _ ≤ costaArticleScaleRadius hHM := hchart n
    have hweight := costaPhysicalHoleWeight_weightScale_lower_bound
      hHM (ε n) (q n) (scale n) (hscalePos n) x rfl hlocal
    have hκa : κ ≤ a / 2 := by dsimp [κ]; exact min_le_right _ _
    have hrad : a / 2 ≤ ‖x‖ / 2 := by linarith
    calc
      κ * scale n ≤ (a / 2) * scale n :=
        mul_le_mul_of_nonneg_right hκa (hscalePos n).le
      _ ≤ (1 / 2 : ℝ) * scale n * ‖x‖ := by nlinarith [hscalePos n]
      _ ≤ costaPhysicalHoleWeight hHM (ε n) (q n) := hweight
  have hresidual := costaPhysicalHoleWeightScaleJacobiResidual_tendsto_zero_of_ratio
    hHM ε scale hε hscalePos hερ α hα κ hκpos u q
    hκscaleWeight hY
  have hidentity (n : ℕ) :
      Δ (fn n) x + (scale n / Real.pi) ^ 2 *
        costaCompactifiedPotentialCover (omega + (scale n / Real.pi) • x) * fn n x =
      costaPhysicalHoleWeightScaleJacobiResidual hHM (ε n) (hε n) α
        (u n) (scale n) (q n) := by
    have hpoint := costaPhysicalHoleWeightScaleJacobiReadout_identity
      hHM (ε n) (hε n) α (u n) (scale n) (hscalePos n) x (by
        simpa [y] using hmoving n y)
    simpa [fn, q, costaPhysicalHoleWeightScaleJacobiResidual] using hpoint
  have hlap : Tendsto (fun n => Δ (fn n) x) atTop (𝓝 0) := by
    have heq : (fun n => Δ (fn n) x) = fun n =>
        costaPhysicalHoleWeightScaleJacobiResidual hHM (ε n) (hε n) α
          (u n) (scale n) (q n) -
          ((scale n / Real.pi) ^ 2 *
            costaCompactifiedPotentialCover (omega + (scale n / Real.pi) • x) * fn n x) := by
      funext n
      linarith [hidentity n]
    rw [heq]
    simpa using hresidual.sub hsmall

  have hlapJet : Tendsto (fun n => Δ (fn n) x) atTop
      (𝓝 (trace (L y).2.2)) := by
    have heq : (fun n => Δ (fn n) x) =ᶠ[atTop] fun n => trace (F n y).2.2 := by
      filter_upwards [hactual] with n hn
      have hjet : F n y = (fn n x, (fderiv ℝ (fn n) x,
          fderiv ℝ (fun t => fderiv ℝ (fn n) t) x)) := by
        simpa [fn, costaWeightScaleActualJetField] using hn y
      have hHessian := congrArg (fun z : CostaWeightScaleJet => z.2.2) hjet
      have hlapTrace : Δ (fn n) x = trace
          (fderiv ℝ (fun t => fderiv ℝ (fn n) t) x) := by
        rw [laplacian_eq_iteratedFDeriv_complexPlane]
        simp [trace, iteratedFDeriv_two_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc
        Δ (fn n) x = trace
            (fderiv ℝ (fun t => fderiv ℝ (fn n) t) x) := hlapTrace
        _ = trace (F n y).2.2 := by rw [hHessian]
    exact Filter.Tendsto.congr' heq.symm htraceJet
  have htraceZero : trace (L y).2.2 = 0 :=
    tendsto_nhds_unique hlapJet hlap
  calc
    Δ f x = trace (H x) := hlimitLaplacian
    _ = trace (L y).2.2 := by
      simp [H, y, costaWeightScaleJetLimitHessian, hxann]
    _ = 0 := htraceZero


end SteklovLean.Costa
