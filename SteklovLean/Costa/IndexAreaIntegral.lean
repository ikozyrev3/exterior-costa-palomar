module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

@[expose] public section

/-! Differentiating the local area density under a finite measure. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter Set
open scoped Topology

/-- Joint continuity of the derivative on a compact parameter box gives a
uniform integrable bound for differentiation under the integral. -/
theorem indexArea_hasDerivAt_integral
    {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    [CompactSpace A] [SecondCountableTopology A]
    (μ : Measure A) [IsFiniteMeasure μ]
    (f g : ℝ → A → ℝ)
    (hf : Continuous (fun p : ℝ × A ↦ f p.1 p.2))
    (hg : Continuous (fun p : ℝ × A ↦ g p.1 p.2))
    (hd : ∀ t x, HasDerivAt (fun s ↦ f s x) (g t x) t) (t : ℝ) :
    HasDerivAt (fun t ↦ ∫ x, f t x ∂μ) (∫ x, g t x ∂μ) t := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (s := Icc (t-1) (t+1) ×ˢ (univ : Set A)) hg.continuousOn
  have hf0 : Integrable (f t) μ :=
    (hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg0 : AEStronglyMeasurable (g t) μ :=
    (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (f s) μ := by
    filter_upwards [] with s
    exact (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hb : ∀ᵐ x ∂μ, ∀ s ∈ Icc (t-1) (t+1), ‖g s x‖ ≤ C := by
    filter_upwards [] with x s hs
    exact hC (s, x) ⟨hs, mem_univ _⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Icc_mem_nhds (by linarith) (by linarith)) hm hf0 hg0 hb
    (integrable_const C) (ae_of_all μ (fun x s _ ↦ hd s x))).2


/-- Local version for densities whose time derivatives exist near the base
surface. Compactness bounds the derivative on a smaller time interval. -/
theorem indexArea_hasDerivAt_integral_local
    {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    [CompactSpace A] [SecondCountableTopology A]
    (μ : Measure A) [IsFiniteMeasure μ]
    (f g : ℝ → A → ℝ)
    (hf : Continuous (fun p : ℝ × A ↦ f p.1 p.2))
    (hg : Continuous (fun p : ℝ × A ↦ g p.1 p.2))
    {r : ℝ} (hr : 0 < r)
    (hd : ∀ t ∈ Ioo (-r) r, ∀ x, HasDerivAt (fun s ↦ f s x) (g t x) t)
    {t : ℝ} (ht : t ∈ Ioo (-r) r) :
    HasDerivAt (fun t ↦ ∫ x, f t x ∂μ) (∫ x, g t x ∂μ) t := by
  let d : ℝ := min (t+r) (r-t) / 2
  have hdpos : 0 < d := by dsimp [d]; exact div_pos (lt_min (by linarith [ht.1]) (by linarith [ht.2])) (by norm_num)
  have hsub : Icc (t-d) (t+d) ⊆ Ioo (-r) r := by
    intro x hx
    have h1 : d ≤ (t+r)/2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have h2 : d ≤ (r-t)/2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    constructor <;> linarith [hx.1, hx.2, ht.1, ht.2]
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (s := Icc (t-d) (t+d) ×ˢ (univ : Set A)) hg.continuousOn
  have hf0 : Integrable (f t) μ :=
    (hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg0 : AEStronglyMeasurable (g t) μ :=
    (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (f s) μ := by
    filter_upwards [] with s
    exact (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hb : ∀ᵐ x ∂μ, ∀ s ∈ Icc (t-d) (t+d), ‖g s x‖ ≤ C := by
    filter_upwards [] with x s hs
    exact hC (s, x) ⟨hs, mem_univ _⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Icc_mem_nhds (by linarith) (by linarith)) hm hf0 hg0 hb
    (integrable_const C) (ae_of_all μ (fun x s hs ↦ hd s (hsub hs) x))).2

theorem indexArea_second_integral_local
    {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    [CompactSpace A] [SecondCountableTopology A]
    (μ : Measure A) [IsFiniteMeasure μ]
    (f g h : ℝ → A → ℝ)
    (hf : Continuous (fun p : ℝ × A ↦ f p.1 p.2))
    (hg : Continuous (fun p : ℝ × A ↦ g p.1 p.2))
    (hh : Continuous (fun p : ℝ × A ↦ h p.1 p.2))
    {r : ℝ} (hr : 0 < r)
    (hfg : ∀ t ∈ Ioo (-r) r, ∀ x, HasDerivAt (fun s ↦ f s x) (g t x) t)
    (hgh : ∀ t ∈ Ioo (-r) r, ∀ x, HasDerivAt (fun s ↦ g s x) (h t x) t) :
    deriv (deriv (fun t ↦ ∫ x, f t x ∂μ)) 0 = ∫ x, h 0 x ∂μ := by
  have he : deriv (fun t ↦ ∫ x, f t x ∂μ) =ᶠ[𝓝 (0 : ℝ)]
      (fun t ↦ ∫ x, g t x ∂μ) := by
    filter_upwards [Ioo_mem_nhds (by linarith : -r < 0) hr] with t ht
    exact (indexArea_hasDerivAt_integral_local μ f g hf hg hr hfg ht).deriv
  rw [he.deriv_eq]
  exact (indexArea_hasDerivAt_integral_local μ g h hg hh hr hgh
    (show (0 : ℝ) ∈ Ioo (-r) r from ⟨by linarith, hr⟩)).deriv


end SteklovLean.Costa


