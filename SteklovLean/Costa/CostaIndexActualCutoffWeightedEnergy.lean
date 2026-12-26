module

public import SteklovLean.Costa.CostaIndexGradientIntegrability
public import SteklovLean.Costa.CostaIndexSourceChartEnergyDecay

@[expose] public section

/-! # Uniformly weighted energy of the actual Costa cutoff

The full-carrier zero-capacity estimate controls the cutoff-gradient term
after multiplication by any scale-dependent bounded family on the actual
regular Costa carrier. This is the gradient-square term in the index
transplant identity.
-/

noncomputable section

open Bundle Filter Manifold MeasureTheory
open scoped ContDiff ENNReal Topology

namespace SteklovLean.Costa

local notation "J" => 𝓘(ℝ, ℂ)

local instance costaActualCutoffWeightedEnergyRiemannianBundle :
    RiemannianBundle (fun q : costaRegularTorusOpen => TangentSpace J q) :=
  costaIntrinsicRiemannianBundle

local instance costaActualCutoffWeightedEnergyContinuousRiemannianBundle :
    IsContinuousRiemannianBundle ℂ
      (fun q : costaRegularTorusOpen => TangentSpace J q) := by
  exact costaIntrinsicContinuousRiemannianBundle

/-- Convert the full-carrier ENNReal estimate to the corresponding finite
real integral bound, keeping the actual Costa area measure. -/
theorem exists_small_costaIndexGlobalSmoothLogCutoff_gradient_energy_integral_bound :
    ∃ K ε : ℝ, 0 ≤ K ∧ 0 < ε ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 → δ ≤ ε →
        (∫ q : costaRegularTorusOpen,
          ‖SteklovLean.ContGrad.grad J
            (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2
          ∂costaInducedAreaMeasure) ≤ K / Real.log (1 / δ) := by
  obtain ⟨K, ε₁, hK, hε₁, hbound⟩ :=
    exists_small_costaIndexGlobalSmoothLogCutoff_lintegral_energy_bound
  obtain ⟨ε₂, hε₂, hintegrable⟩ :=
    exists_small_costaIndexGlobalSmoothLogCutoff_gradient_energy_integrable
  let ε := min ε₁ ε₂
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  refine ⟨K, ε, hK, hε, ?_⟩
  intro δ hδ hδone hδε
  have hδε₁ : δ ≤ ε₁ := le_trans hδε (min_le_left _ _)
  have hδε₂ : δ ≤ ε₂ := le_trans hδε (min_le_right _ _)
  let E : costaRegularTorusOpen → ℝ := fun q =>
    ‖SteklovLean.ContGrad.grad J
      (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2
  have hEint : Integrable E costaInducedAreaMeasure :=
    hintegrable δ hδ hδone hδε₂
  have hE_nonneg : 0 ≤ᵐ[costaInducedAreaMeasure] E :=
    Filter.Eventually.of_forall fun q => sq_nonneg _
  have hEenn : ENNReal.ofReal (∫ q, E q ∂costaInducedAreaMeasure) =
      ∫⁻ q, ENNReal.ofReal (E q) ∂costaInducedAreaMeasure :=
    ofReal_integral_eq_lintegral_ofReal hEint hE_nonneg
  have hboundδ := hbound δ hδ hδone hδε₁
  have hlog : 0 < Real.log (1 / δ) :=
    Real.log_pos ((one_lt_div hδ).2 hδone)
  have hmajorant_nonneg : 0 ≤ K / Real.log (1 / δ) :=
    div_nonneg hK hlog.le
  have hreal : ENNReal.ofReal (∫ q, E q ∂costaInducedAreaMeasure) ≤
      ENNReal.ofReal (K / Real.log (1 / δ)) := by
    rw [hEenn]
    exact hboundδ
  exact (ENNReal.ofReal_le_ofReal_iff hmajorant_nonneg).mp hreal

/-- The real integral of the genuine Costa cutoff-gradient energy tends to
zero on the actual regular carrier. -/
theorem tendsto_costaIndexGlobalSmoothLogCutoff_integral_gradient_energy_zero :
    Tendsto
      (fun δ : ℝ =>
        ∫ q : costaRegularTorusOpen,
          ‖SteklovLean.ContGrad.grad J
            (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2
          ∂costaInducedAreaMeasure)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) := by
  obtain ⟨K, ε, hK, hε, hbound⟩ :=
    exists_small_costaIndexGlobalSmoothLogCutoff_gradient_energy_integral_bound
  have hlog : Tendsto (fun δ : ℝ => Real.log (1 / δ))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) atTop := by
    have hInv : Tendsto (fun δ : ℝ => δ⁻¹)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) atTop := tendsto_inv_nhdsGT_zero
    convert Real.tendsto_log_atTop.comp hInv using 1
    funext δ
    simp [one_div]
  have hinv : Tendsto (fun δ : ℝ => (Real.log (1 / δ))⁻¹)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) := by
    convert hlog.inv_tendsto_atTop using 1
  have hmajorant : Tendsto (fun δ : ℝ => K / Real.log (1 / δ))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul K
  have hsmall : ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), δ ≤ ε := by
    have hsmall' : ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ), δ < ε := Iio_mem_nhds hε
    have hsmall'' : ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), δ < ε :=
      hsmall'.filter_mono nhdsWithin_le_nhds
    exact hsmall''.mono fun _ hδ => hδ.le
  have hltOne : ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), δ < 1 := by
    have hltOne' : ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ), δ < 1 :=
      Iio_mem_nhds (a := (1 : ℝ)) (b := 0) (by norm_num)
    exact hltOne'.filter_mono nhdsWithin_le_nhds
  have hnonneg : ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 ≤ ∫ q : costaRegularTorusOpen,
        ‖SteklovLean.ContGrad.grad J
          (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2
        ∂costaInducedAreaMeasure := by
    filter_upwards with δ
    apply integral_nonneg_of_ae
    filter_upwards with q
    exact sq_nonneg _
  have hupper : ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (∫ q : costaRegularTorusOpen,
        ‖SteklovLean.ContGrad.grad J
          (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2
        ∂costaInducedAreaMeasure) ≤ K / Real.log (1 / δ) := by
    filter_upwards [self_mem_nhdsWithin, hsmall, hltOne]
      with δ hδ hδε hδone
    exact hbound δ hδ hδone hδε
  exact squeeze_zero' hnonneg hupper hmajorant


end SteklovLean.Costa


