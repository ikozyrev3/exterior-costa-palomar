module

public import SteklovLean.Costa.CostaIndexSourceChartEnergyIntegral
public import SteklovLean.Costa.SaddleGraphAnnularEnergy
public import SteklovLean.Costa.SaddleGraphRadialAnnulusIntegral

@[expose] public section

/-! # Vanishing source-chart energy of the Costa cutoff

The actual full-carrier cutoff energy has already been transported to its
preferred source chart. This module integrates the uniform inverse-distance
bound on the genuine transition annulus and obtains the logarithmic energy
decay needed for the Costa zero-capacity argument.
-/

noncomputable section
namespace SteklovLean.Costa

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

local notation "J" => 𝓘(ℝ, ℂ)

local instance costaIndexSourceEnergyDecayRiemannianBundle :
    RiemannianBundle (fun q : costaRegularTorusOpen => TangentSpace J q) :=
  costaIntrinsicRiemannianBundle

local instance costaIndexSourceEnergyDecayContinuousRiemannianBundle :
    IsContinuousRiemannianBundle ℂ
      (fun q : costaRegularTorusOpen => TangentSpace J q) := by
  exact costaIntrinsicContinuousRiemannianBundle

theorem costaIndex_inv_norm_sq_planar_annulus_integral_centered
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (c : ℂ) :
    (∫ z : ℂ, if a < ‖z - c‖ ∧ ‖z - c‖ < b then
        (‖z - c‖ ^ 2)⁻¹ else 0) =
      2 * Real.pi * Real.log (b / a) := by
  let t : Homeomorph ℂ ℂ := Homeomorph.addRight c
  have hmp : MeasurePreserving (t : ℂ → ℂ) volume volume := by
    refine ⟨t.measurable, ?_⟩
    simpa [t] using (map_add_right_eq_self (volume : Measure ℂ) c)
  calc
    (∫ z : ℂ, if a < ‖z - c‖ ∧ ‖z - c‖ < b then
        (‖z - c‖ ^ 2)⁻¹ else 0) =
      ∫ z : ℂ, (fun w : ℂ =>
        if a < ‖w - c‖ ∧ ‖w - c‖ < b then (‖w - c‖ ^ 2)⁻¹ else 0) z := rfl
    _ = ∫ z : ℂ, (fun w : ℂ =>
        if a < ‖w - c‖ ∧ ‖w - c‖ < b then (‖w - c‖ ^ 2)⁻¹ else 0) (t z) := by
          rw [← hmp.integral_comp t.measurableEmbedding _]
    _ = ∫ z : ℂ, if a < ‖z‖ ∧ ‖z‖ < b then
          (‖z‖ ^ 2)⁻¹ else 0 := by
            congr 1
            funext z
            simp [t]
    _ = 2 * Real.pi * Real.log (b / a) :=
      costaIndex_inv_norm_sq_planar_annulus_integral a b ha hab

theorem costaIndex_inv_norm_sq_integrableOn_centered_annulus
    (a b : ℝ) (ha : 0 < a) (c : ℂ) :
    IntegrableOn (fun z : ℂ => (‖z - c‖ ^ 2)⁻¹)
      {z | a < ‖z - c‖ ∧ ‖z - c‖ < b} (volume : Measure ℂ) := by
  let t : Homeomorph ℂ ℂ := Homeomorph.addRight c
  let A : Set ℂ := {z | a < ‖z‖ ∧ ‖z‖ < b}
  let Ac : Set ℂ := {z | a < ‖z - c‖ ∧ ‖z - c‖ < b}
  have hmp : MeasurePreserving (t : ℂ → ℂ) volume volume := by
    refine ⟨t.measurable, ?_⟩
    simpa [t] using (map_add_right_eq_self (volume : Measure ℂ) c)
  have hzero := costaIndex_inv_norm_sq_integrableOn_annulus a b ha
  have hcomp : IntegrableOn
      ((fun z : ℂ => (‖z - c‖ ^ 2)⁻¹) ∘ (t : ℂ → ℂ))
      ((t : ℂ → ℂ) ⁻¹' Ac) (volume : Measure ℂ) := by
    convert hzero using 1
    · funext z
      simp [t]
    · ext z
      simp [t, Ac]
  exact (hmp.integrableOn_comp_preimage t.measurableEmbedding).mp hcomp

/-- For sufficiently small scales, the full actual Costa-carrier gradient
energy is bounded by a constant divided by `log (1 / δ)`. The source annulus,
preferred chart target, actual induced area, and Euclidean coordinate volume
are all retained in the statement and proof. -/
theorem exists_small_costaIndexGlobalSmoothLogCutoff_lintegral_energy_bound :
    ∃ K ε : ℝ, 0 ≤ K ∧ 0 < ε ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 → δ ≤ ε →
        (∫⁻ q : costaRegularTorusOpen,
          ENNReal.ofReal
            (‖SteklovLean.ContGrad.grad J
              (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2)
          ∂costaInducedAreaMeasure) ≤
        ENNReal.ofReal (K / Real.log (1 / δ)) := by
  obtain ⟨C, ε₀, R, hrest⟩ :=
    exists_small_costaIndexGlobalSmoothLogCutoff_sourceChart_global_annulus_bound
  have hC : 0 ≤ C := hrest.1
  have hε₀ : 0 < ε₀ := hrest.2.1
  have _hR : 0 < R := hrest.2.2.1
  have hglobal := hrest.2.2.2
  obtain ⟨εI, hεI, htransport⟩ :=
    exists_small_costaIndexGlobalSmoothLogCutoff_lintegral_eq_sourceChart
  let ε := min εI (min ε₀ (1 / 3))
  let K := 64 * Real.pi * C ^ 2
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  refine ⟨K, ε, hK, hε, ?_⟩
  intro δ hδ hδone hδε
  have hδεI : δ ≤ εI := le_trans hδε (min_le_left _ _)
  have hδε₀ : δ ≤ ε₀ :=
    le_trans hδε (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδεthird : δ ≤ 1 / 3 :=
    le_trans hδε (le_trans (min_le_right _ _) (min_le_right _ _))
  have hglobalδ := hglobal δ hδ hδone hδε₀
  rcases hglobalδ with ⟨_hgradSupport, _hballTarget, hpointwise⟩
  have htransportδ := htransport δ hδ hδone hδεI
  let p := costaIndexSaddleRegularPoint
  let χ := chartAt ℂ p
  let e := extChartAt J p
  let z₀ := χ p
  let F : ℂ → ℝ := fun z =>
    costaIndexGlobalSmoothLogCutoff δ (χ.symm z)
  let a := (2 / (3 * Real.pi)) * δ ^ 2
  let rOuter := (2 / Real.pi) * δ
  let L := Real.log (1 / δ)
  let A : Set ℂ := {z | a < ‖z - z₀‖ ∧ ‖z - z₀‖ < rOuter}
  let M : ℂ → ℝ := fun z =>
    (16 * C ^ 2 / L ^ 2) * (‖z - z₀‖ ^ 2)⁻¹
  have hL : 0 < L := by
    dsimp [L]
    exact Real.log_pos ((one_lt_div hδ).2 hδone)
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have harOuter : a < rOuter := by
    dsimp [a, rOuter]
    have hδsq : δ ^ 2 < δ := by nlinarith
    calc
      (2 / (3 * Real.pi)) * δ ^ 2 <
          (2 / (3 * Real.pi)) * δ :=
        mul_lt_mul_of_pos_left hδsq (by positivity)
      _ < (2 / Real.pi) * δ := by
        apply mul_lt_mul_of_pos_right _ hδ
        field_simp [ne_of_gt Real.pi_pos]
        norm_num
  have hA : MeasurableSet A := by
    dsimp [A]
    measurability
  have hkernel : IntegrableOn
      (fun z : ℂ => (‖z - z₀‖ ^ 2)⁻¹) A (volume : Measure ℂ) :=
    costaIndex_inv_norm_sq_integrableOn_centered_annulus a rOuter ha z₀
  have hmajorantIntegrable : Integrable (A.indicator M) (volume : Measure ℂ) := by
    have hM : IntegrableOn M A (volume : Measure ℂ) := by
      exact hkernel.const_mul (16 * C ^ 2 / L ^ 2)
    exact hM.integrable_indicator hA
  have hmajorantNonneg : 0 ≤ᵐ[volume] A.indicator M := by
    filter_upwards with z
    by_cases hzA : z ∈ A
    · simp only [Set.indicator_of_mem hzA, M]
      positivity
    · simp [Set.indicator, hzA]
  have hmajorantValue :
      (∫ z, A.indicator M z ∂(volume : Measure ℂ)) =
        (16 * C ^ 2 / L ^ 2) *
          (2 * Real.pi * Real.log (rOuter / a)) := by
    calc
      (∫ z, A.indicator M z ∂(volume : Measure ℂ)) =
          ∫ z in A, M z ∂(volume : Measure ℂ) := by
            rw [integral_indicator hA]
      _ = (16 * C ^ 2 / L ^ 2) *
          ∫ z in A, (‖z - z₀‖ ^ 2)⁻¹ ∂(volume : Measure ℂ) := by
            rw [integral_const_mul]
      _ = (16 * C ^ 2 / L ^ 2) *
          (2 * Real.pi * Real.log (rOuter / a)) := by
            congr 1
            rw [← integral_indicator hA]
            simpa [A, Set.indicator] using
              costaIndex_inv_norm_sq_planar_annulus_integral_centered
                a rOuter ha harOuter z₀
  have hlogRatio : Real.log (rOuter / a) ≤ 2 * L := by
    have hratio : rOuter / a = 3 / δ := by
      dsimp [rOuter, a]
      field_simp [ne_of_gt hδ, ne_of_gt Real.pi_pos]
    rw [hratio]
    have hlogId : Real.log (3 / δ) = Real.log 3 + L := by
      dsimp [L]
      rw [Real.log_div (by norm_num : (3 : ℝ) ≠ 0) hδ.ne',
        Real.log_div (by norm_num : (1 : ℝ) ≠ 0) hδ.ne', Real.log_one]
      ring
    rw [hlogId]
    have hlog3 : Real.log 3 ≤ L := by
      have hInv : (3 : ℝ) ≤ 1 / δ := by
        rw [le_div_iff₀ hδ]
        nlinarith [hδεthird]
      dsimp [L]
      exact Real.log_le_log (by norm_num) hInv
    linarith
  have hmajorantBound :
      (∫ z, A.indicator M z ∂(volume : Measure ℂ)) ≤
        64 * Real.pi * C ^ 2 / L := by
    rw [hmajorantValue]
    have hcoef : 0 ≤ 16 * C ^ 2 / L ^ 2 := by positivity
    calc
      (16 * C ^ 2 / L ^ 2) *
          (2 * Real.pi * Real.log (rOuter / a)) ≤
        (16 * C ^ 2 / L ^ 2) * (2 * Real.pi * (2 * L)) := by
          gcongr
      _ = 64 * Real.pi * C ^ 2 / L := by
        field_simp [ne_of_gt hL]
        ring
  have hcoordBound :
      (∫⁻ z in e.target, ENNReal.ofReal (‖fderiv ℝ F z‖ ^ 2)
        ∂(volume : Measure ℂ)) ≤
        ENNReal.ofReal (64 * Real.pi * C ^ 2 / L) := by
    have hD : MeasurableSet e.target :=
      SteklovLean.measurableSet_extChartAt_target (I := J) p
    rw [← lintegral_indicator hD]
    calc
      (∫⁻ z, e.target.indicator
          (fun w : ℂ => ENNReal.ofReal (‖fderiv ℝ F w‖ ^ 2)) z
          ∂(volume : Measure ℂ)) ≤
        ∫⁻ z, ENNReal.ofReal (A.indicator M z) ∂(volume : Measure ℂ) := by
          apply lintegral_mono
          intro z
          by_cases hzTarget : z ∈ e.target
          · have hzχ : z ∈ χ.target := by
              simpa [χ, e] using hzTarget
            rcases hpointwise z hzχ with hzero | ⟨hannulus, hbound⟩
            · have hzeroF : fderiv ℝ F z = 0 := by
                simpa [F, χ, p] using hzero
              by_cases hzA : z ∈ A
              · rw [Set.indicator_of_mem hzTarget]
                change ENNReal.ofReal (‖fderiv ℝ F z‖ ^ 2) ≤
                  ENNReal.ofReal ((A.indicator M) z)
                rw [Set.indicator_of_mem hzA]
                simp [hzeroF]
              · rw [Set.indicator_of_mem hzTarget]
                change ENNReal.ofReal (‖fderiv ℝ F z‖ ^ 2) ≤
                  ENNReal.ofReal ((A.indicator M) z)
                rw [Set.indicator_of_notMem hzA]
                simp [hzeroF]
            · have hzA : z ∈ A := by
                exact ⟨by simpa [A, a, z₀, χ, p] using hannulus.1,
                  by simpa [A, rOuter, z₀, χ, p] using hannulus.2⟩
              have hr : 0 < ‖z - z₀‖ := lt_trans ha hannulus.1
              have hbound' : ‖fderiv ℝ F z‖ ≤
                  (4 * C) / (‖z - z₀‖ * L) := by
                simpa [F, χ, p, L] using hbound
              have hy : 0 ≤ (4 * C) / (‖z - z₀‖ * L) := by positivity
              have hsq :=
                (sq_le_sq₀ (norm_nonneg _) hy).2 hbound'
              have hsqFactor :
                  ((4 * C) / (‖z - z₀‖ * L)) ^ 2 = M z := by
                dsimp [M]
                field_simp [ne_of_gt hr, ne_of_gt hL]
                ring
              rw [Set.indicator_of_mem hzTarget]
              change ENNReal.ofReal (‖fderiv ℝ F z‖ ^ 2) ≤
                ENNReal.ofReal ((A.indicator M) z)
              rw [Set.indicator_of_mem hzA]
              exact ENNReal.ofReal_le_ofReal (by rw [← hsqFactor]; exact hsq)
          · simp only [Set.indicator_of_notMem hzTarget]
            positivity
      _ = ENNReal.ofReal
          (∫ z, A.indicator M z ∂(volume : Measure ℂ)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hmajorantIntegrable
              hmajorantNonneg]
      _ ≤ ENNReal.ofReal (64 * Real.pi * C ^ 2 / L) := by
            exact ENNReal.ofReal_le_ofReal hmajorantBound
  calc
    (∫⁻ q : costaRegularTorusOpen,
      ENNReal.ofReal
        (‖SteklovLean.ContGrad.grad J
          (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2)
      ∂costaInducedAreaMeasure) =
        ∫⁻ z in e.target, ENNReal.ofReal (‖fderiv ℝ F z‖ ^ 2)
          ∂(volume : Measure ℂ) := by
            simpa [F, χ, p, e, L, K] using htransportδ
    _ ≤ ENNReal.ofReal (64 * Real.pi * C ^ 2 / L) := hcoordBound
    _ = ENNReal.ofReal (K / Real.log (1 / δ)) := by
      simp [K, L]


end SteklovLean.Costa
