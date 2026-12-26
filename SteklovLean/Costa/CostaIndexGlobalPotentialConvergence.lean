module

public import SteklovLean.Costa.CostaIndexChartMeasure
public import SteklovLean.Costa.CostaIndexGlobalCutoff
public import SteklovLean.Costa.SaddleGraphAreaMeasure

@[expose] public section

/-! # Zeroth-order convergence on the actual Costa carrier

The global smooth index cutoff is eventually one at every regular Costa
point except the saddle. The canonical induced-area measure gives that point
zero area, so dominated convergence applies directly on the actual surface
carrier, without first transferring a test density to the saddle graph.
-/

noncomputable section

namespace SteklovLean.Costa

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Topology

local notation "J" => 𝓘(ℝ, ℂ)

/-- A singleton on the actual regular Costa carrier has zero canonical
induced area. This follows in a genuine manifold chart from the two-dimensional
Haar measure, with the actual Costa Riemannian density retained. -/
theorem costaInducedAreaMeasure_singleton_zero (p : costaRegularTorusOpen) :
    costaInducedAreaMeasure {p} = 0 := by
  have hsub : ({p} : Set costaRegularTorusOpen) ⊆ (chartAt ℂ p).source := by
    intro q hq
    have : q = p := by simpa using hq
    subst q
    exact mem_chart_source ℂ p
  rw [costaInducedAreaMeasure_apply_chart p (measurableSet_singleton p) hsub]
  have himage : extChartAt J p '' ({p} : Set costaRegularTorusOpen) =
      {extChartAt J p p} := by
    ext y
    simp
  rw [himage, saddleGraphBasisHaar_eq_volume]
  have hzero : (volume : Measure ℂ) {extChartAt J p p} = 0 := by simp
  exact setLIntegral_measure_zero _ _ hzero

theorem costaIndexGlobalPotential_ae_ne_saddle :
    ∀ᵐ q : costaRegularTorusOpen ∂costaInducedAreaMeasure,
      q ≠ costaIndexSaddleRegularPoint := by
  have hsingle := costaInducedAreaMeasure_singleton_zero costaIndexSaddleRegularPoint
  rw [ae_iff]
  have hset : {q : costaRegularTorusOpen | ¬ q ≠ costaIndexSaddleRegularPoint} =
      ({costaIndexSaddleRegularPoint} : Set costaRegularTorusOpen) := by
    ext q
    simp
  rw [hset]
  exact hsingle

theorem costaIndexGlobalSmoothLogCutoff_bounds
    (δ : ℝ) (q : costaRegularTorusOpen) :
    0 ≤ costaIndexGlobalSmoothLogCutoff δ q ∧
      costaIndexGlobalSmoothLogCutoff δ q ≤ 1 := by
  unfold costaIndexGlobalSmoothLogCutoff costaIndexSmoothLogCutoffProfile
  split_ifs with h
  · simp
  · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Multiplication by the square of the globally defined smooth Costa cutoff
converges to the identity in L¹ on the actual regular Costa surface, for
every integrable real density. The sole exceptional point is the saddle,
which has zero canonical induced area. -/
theorem tendsto_integral_costaIndexGlobalSmoothLogCutoff_sq_mul_integrable
    (f : costaRegularTorusOpen → ℝ)
    (hf : Integrable f costaInducedAreaMeasure) :
    Tendsto
      (fun δ : ℝ ↦ ∫ q,
        (costaIndexGlobalSmoothLogCutoff δ q) ^ 2 * f q
          ∂costaInducedAreaMeasure)
      (nhdsWithin (0 : ℝ) (Ioi 0))
      (𝓝 (∫ q, f q ∂costaInducedAreaMeasure)) := by
  have hltOne : ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Ioi 0), δ < 1 := by
    have hlt' : ∀ᶠ δ : ℝ in nhds (0 : ℝ), δ < 1 :=
      Iio_mem_nhds (a := (1 : ℝ)) (b := 0) (by norm_num)
    exact hlt'.filter_mono nhdsWithin_le_nhds
  apply tendsto_integral_filter_of_dominated_convergence (fun q ↦ ‖f q‖)
  · filter_upwards [self_mem_nhdsWithin, hltOne] with δ hδ hδone
    have hcut : Continuous (fun q : costaRegularTorusOpen ↦
        costaIndexGlobalSmoothLogCutoff δ q) :=
      (costaIndexGlobalSmoothLogCutoff_contMDiff δ hδ hδone).continuous
    exact (hcut.pow 2).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, hltOne] with δ hδ hδone
    filter_upwards with q
    obtain ⟨hη0, hη1⟩ := costaIndexGlobalSmoothLogCutoff_bounds δ q
    have hηsq : (costaIndexGlobalSmoothLogCutoff δ q) ^ 2 ≤ 1 := by
      nlinarith
    change |(costaIndexGlobalSmoothLogCutoff δ q) ^ 2 * f q| ≤ |f q|
    rw [abs_mul, abs_of_nonneg (sq_nonneg (costaIndexGlobalSmoothLogCutoff δ q))]
    exact mul_le_of_le_one_left (abs_nonneg (f q)) hηsq
  · exact hf.norm
  · filter_upwards [costaIndexGlobalPotential_ae_ne_saddle] with q hq
    have hqbase : q.val ≠ costaTorusProjection omega := by
      intro heq
      apply hq
      apply Subtype.ext
      exact heq
    have hscale : 0 < costaInvariantTorusSaddleScale q.val :=
      costaInvariantTorusSaddleScale_pos q.val hqbase
    have hδscale : ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Ioi 0),
        δ < costaInvariantTorusSaddleScale q.val := by
      have hδ' : ∀ᶠ δ : ℝ in nhds (0 : ℝ),
          δ < costaInvariantTorusSaddleScale q.val := Iio_mem_nhds hscale
      exact hδ'.filter_mono nhdsWithin_le_nhds
    have hcut : (fun δ : ℝ ↦ (costaIndexGlobalSmoothLogCutoff δ q) ^ 2 * f q) =ᶠ[
        nhdsWithin (0 : ℝ) (Ioi 0)] fun _ ↦ f q := by
      filter_upwards [self_mem_nhdsWithin, hltOne, hδscale]
        with δ hδ hδone hscaleδ
      rw [costaIndexGlobalSmoothLogCutoff_one_of_outer δ hδ hδone q hscaleδ.le]
      ring
    exact (tendsto_const_nhds :
      Tendsto (fun _ : ℝ ↦ f q)
        (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 (f q))).congr' hcut.symm


end SteklovLean.Costa


