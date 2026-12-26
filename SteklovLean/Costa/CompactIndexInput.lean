module

public import SteklovLean.Costa.CompactIndexCutoff
public import SteklovLean.Costa.CompactIndexForm

@[expose] public section

/-!
# From the index on the compactified torus to compactly supported functions

If the flat form `∫ (|∇u|² - V u²)` of the compactified torus is negative
definite on an `n`-dimensional space of smooth functions, then the second
variation of the Costa surface is negative definite on an `n`-dimensional
space of smooth functions with compact support on the surface.
-/

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set Filter Topology Manifold Metric
open scoped ContDiff Manifold ENNReal NNReal
local notation "T" => CostaParameterTorus
local notation "π₀" => costaTorusProjection
local notation "ν" => costaTorusHaarProbability
set_option maxHeartbeats 1000000

theorem costaCompactDensity_continuous {u : T → ℝ} (hu : ContDiff ℝ 1 (u ∘ π₀)) :
    Continuous (costaCompactDensity u) := by
  have h := costaTorus_fderiv_continuous hu
  exact (((h.clm_apply continuous_const).pow 2).add ((h.clm_apply continuous_const).pow 2)).sub
    (continuous_costaCompactifiedPotential.mul ((costaTorus_continuous_of_cover hu.continuous).pow 2))

/-- **A cut-off function of small energy raises the form by little**, with a
bound which depends only on bounds of the function and its gradient. -/
theorem costaCompactForm_cutoff {K : ℝ} (hK : ∀ q, |costaCompactifiedPotential q| ≤ K)
    {P : Set T} {κ : ℝ} (a : CostaSmallCutoff P κ) {u : T → ℝ} (hu : ContDiff ℝ 1 (u ∘ π₀))
    {B : ℝ} (h0 : ∀ q, |u q| ≤ B) (h1 : ∀ q : T, ‖fderiv ℝ (u ∘ π₀) (Quotient.out q)‖ ≤ B) :
    costaCompactForm (fun q => a.η q * u q) ≤ costaCompactForm u + (8*B^2 + K*B^2) * κ := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h0 0)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hv : ContDiff ℝ 1 ((fun q => a.η q * u q) ∘ π₀) := (a.smooth.of_le (by simp)).mul hu
  let N : T → ℝ := fun q => ‖fderiv ℝ (a.η ∘ π₀) (Quotient.out q)‖^2
  let m := 4*B^2 + K*B^2
  have hpt (q : T) : costaCompactDensity (fun q => a.η q * u q) q - costaCompactDensity u q ≤
      a.S.indicator (fun _ => m) q + 4*B^2 * N q := by
    let z := Quotient.out q
    have hz : π₀ z = q := Quotient.out_eq q
    have hd : fderiv ℝ ((fun q => a.η q * u q) ∘ π₀) z =
        a.η q • fderiv ℝ (u ∘ π₀) z + u q • fderiv ℝ (a.η ∘ π₀) z := by
      have h : fderiv ℝ ((fun q => a.η q * u q) ∘ π₀) z =
          (a.η ∘ π₀) z • fderiv ℝ (u ∘ π₀) z + (u ∘ π₀) z • fderiv ℝ (a.η ∘ π₀) z :=
        fderiv_fun_mul (a.smooth.differentiable (by simp) z) (hu.differentiable (by simp) z)
      simpa only [Function.comp_apply, hz] using h
    have hsq (L : ℂ →L[ℝ] ℝ) (w : ℂ) (hw : ‖w‖ = 1) : (L w)^2 ≤ ‖L‖^2 := by
      have h := L.le_opNorm w
      rw [hw, mul_one, Real.norm_eq_abs] at h
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have hu2 : (u q)^2 ≤ B^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h0 q) 2
    have hD2 : ‖fderiv ℝ (u ∘ π₀) z‖^2 ≤ B^2 := pow_le_pow_left₀ (norm_nonneg _) (h1 q) 2
    have hη2 : (a.η q)^2 ≤ 1 := pow_le_one₀ (a.range q).1 (a.range q).2
    have hN : 0 ≤ N q := sq_nonneg _
    have hw (w : ℂ) (hw : ‖w‖ = 1) :
        ((a.η q • fderiv ℝ (u ∘ π₀) z + u q • fderiv ℝ (a.η ∘ π₀) z) w)^2 ≤
          2*B^2 + 2*B^2 * N q := by
      have e1 := hsq (fderiv ℝ (u ∘ π₀) z) w hw
      have e2 := hsq (fderiv ℝ (a.η ∘ π₀) z) w hw
      have e3 : (a.η q * fderiv ℝ (u ∘ π₀) z w)^2 ≤ B^2 := by
        rw [mul_pow]
        calc _ ≤ 1 * B^2 := mul_le_mul hη2 (e1.trans hD2) (sq_nonneg _) zero_le_one
          _ = _ := one_mul _
      have e4 : (u q * fderiv ℝ (a.η ∘ π₀) z w)^2 ≤ B^2 * N q := by
        rw [mul_pow]; exact mul_le_mul hu2 e2 (sq_nonneg _) (sq_nonneg _)
      change (a.η q * fderiv ℝ (u ∘ π₀) z w + u q * fderiv ℝ (a.η ∘ π₀) z w)^2 ≤ _
      nlinarith [sq_nonneg (a.η q * fderiv ℝ (u ∘ π₀) z w - u q * fderiv ℝ (a.η ∘ π₀) z w)]
    by_cases hq : q ∈ a.S
    · rw [indicator_of_mem hq]
      have hV := abs_le.mp (hK q)
      have e5 : costaCompactifiedPotential q * (u q)^2 -
          costaCompactifiedPotential q * (a.η q * u q)^2 ≤ K * B^2 := by
        have e6 : 0 ≤ (1 - (a.η q)^2) * (u q)^2 := mul_nonneg (by linarith) (sq_nonneg _)
        have e7 : (1 - (a.η q)^2) * (u q)^2 ≤ B^2 := by nlinarith [sq_nonneg (a.η q * u q)]
        calc _ = costaCompactifiedPotential q * ((1 - (a.η q)^2) * (u q)^2) := by ring
          _ ≤ K * ((1 - (a.η q)^2) * (u q)^2) := mul_le_mul_of_nonneg_right hV.2 e6
          _ ≤ _ := mul_le_mul_of_nonneg_left e7 hK0
      have e8 := hw 1 (by simp)
      have e9 := hw Complex.I (by simp)
      change (fderiv ℝ ((fun q => a.η q * u q) ∘ π₀) z 1)^2 +
        (fderiv ℝ ((fun q => a.η q * u q) ∘ π₀) z Complex.I)^2 - _ -
        ((fderiv ℝ (u ∘ π₀) z 1)^2 + (fderiv ℝ (u ∘ π₀) z Complex.I)^2 - _) ≤ 4*B^2 + K*B^2 + _
      rw [hd]
      nlinarith [sq_nonneg (fderiv ℝ (u ∘ π₀) z 1), sq_nonneg (fderiv ℝ (u ∘ π₀) z Complex.I)]
    · rw [indicator_of_notMem hq]
      have hg : (fun q => a.η q * u q) ∘ π₀ =ᶠ[𝓝 z] u ∘ π₀ := by
        have hz' : π₀ z ∈ a.Sᶜ := by rw [hz]; exact hq
        filter_upwards [isCoveringMap_costaTorusProjection.continuous.continuousAt.eventually_mem
          (a.closed.isOpen_compl.mem_nhds hz')] with y hy
        simp only [Function.comp_apply, a.one _ hy, one_mul]
      have e : costaCompactDensity (fun q => a.η q * u q) q = costaCompactDensity u q := by
        simp only [costaCompactDensity]
        rw [show fderiv ℝ ((fun q => a.η q * u q) ∘ π₀) (Quotient.out q) = _ from hg.fderiv_eq,
          a.one q hq, one_mul]
      rw [e, sub_self]
      positivity
  have hi1 := (costaCompactDensity_continuous hv).integrable_of_hasCompactSupport
    (μ := ν) (HasCompactSupport.of_compactSpace _)
  have hi2 := (costaCompactDensity_continuous hu).integrable_of_hasCompactSupport
    (μ := ν) (HasCompactSupport.of_compactSpace _)
  have hi3 : Integrable (a.S.indicator fun _ : T => m) ν :=
    (integrable_const m).indicator a.closed.measurableSet
  have hi4 : Integrable (fun q => 4*B^2 * N q) ν := a.integrable.const_mul _
  have h2 := integral_mono (hi1.sub hi2) (hi3.add hi4) hpt
  have h3 : ∫ q, (costaCompactDensity (fun q => a.η q * u q) q - costaCompactDensity u q) ∂ν =
    costaCompactForm (fun q => a.η q * u q) - costaCompactForm u := integral_sub hi1 hi2
  have h4 : ∫ q, (a.S.indicator (fun _ => m) q + 4*B^2 * N q) ∂ν =
      Measure.real ν a.S * m + 4*B^2 * ∫ q, N q ∂ν := by
    have e1 := integral_add hi3 hi4
    rw [integral_indicator_const m a.closed.measurableSet, integral_const_mul, smul_eq_mul] at e1
    exact e1
  have h5 : costaCompactForm (fun q => a.η q * u q) - costaCompactForm u ≤
      Measure.real ν a.S * m + 4*B^2 * ∫ q, N q ∂ν := by rw [← h3, ← h4]; exact h2
  have h6 : Measure.real ν a.S * m ≤ κ * m := mul_le_mul_of_nonneg_right a.area (by positivity)
  have h7 : 4*B^2 * ∫ q, N q ∂ν ≤ 4*B^2 * κ := mul_le_mul_of_nonneg_left a.energy (by positivity)
  have h8 : κ * m + 4*B^2*κ = (8*B^2 + K*B^2) * κ := by simp only [m]; ring
  linarith

theorem costaCompactForm_smul (c : ℝ) {u : T → ℝ} (hu : ContDiff ℝ 1 (u ∘ π₀)) :
    costaCompactForm (fun q => c * u q) = c^2 * costaCompactForm u := by
  unfold costaCompactForm
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  have h : fderiv ℝ ((fun q => c * u q) ∘ π₀) (Quotient.out q) =
      c • fderiv ℝ (u ∘ π₀) (Quotient.out q) :=
    fderiv_const_mul (hu.differentiable (by simp) _) c
  simp only [costaCompactDensity, h, smul_apply, smul_eq_mul]
  ring

/-- Compactly supported test functions from smooth functions on the torus. -/
theorem costaCompact_negative_tests {n : ℕ} (w : Fin n → T → ℝ)
    (hw : ∀ i, ContDiff ℝ ∞ (w i ∘ π₀))
    (hneg : ∀ b : Fin n → ℝ, b ≠ 0 → costaCompactForm (fun q => ∑ i, b i * w i q) < 0) :
    ∃ η : T → ℝ, ContDiff ℝ ∞ (η ∘ π₀) ∧ tsupport η ⊆ (costaRegularTorusOpen : Set T) ∧
      ∀ b : Fin n → ℝ, b ≠ 0 →
        costaCompactForm (fun q => η q * ∑ i, b i * w i q) < 0 := by
  have hw1 (i) : ContDiff ℝ 1 (w i ∘ π₀) := (hw i).of_le (by simp)
  let f (b : Fin n → ℝ) : T → ℝ := fun q => ∑ i, b i * w i q
  have hf (b) : ContDiff ℝ 1 (f b ∘ π₀) :=
    ContDiff.sum fun i _ => contDiff_const.mul (hw1 i)
  have hdf (b) (q : T) : fderiv ℝ (f b ∘ π₀) (Quotient.out q) =
      ∑ i, b i • fderiv ℝ (w i ∘ π₀) (Quotient.out q) := by
    have h : HasFDerivAt (fun z => ∑ i, b i * (w i ∘ π₀) z)
        (∑ i, b i • fderiv ℝ (w i ∘ π₀) (Quotient.out q)) (Quotient.out q) :=
      HasFDerivAt.fun_sum fun i _ =>
        ((hw1 i).differentiable (by simp) _).hasFDerivAt.const_mul (b i)
    exact h.fderiv
  have hwc (i) : Continuous (w i) := costaTorus_continuous_of_cover (hw1 i).continuous
  have hwd (i) := costaTorus_fderiv_continuous (hw1 i)
  -- continuity in the coefficients
  have hcont : Continuous fun b => costaCompactForm (f b) := by
    have h : Continuous (Function.uncurry fun (b : Fin n → ℝ) (q : T) => costaCompactDensity (f b) q) := by
      have e : (Function.uncurry fun (b : Fin n → ℝ) (q : T) => costaCompactDensity (f b) q) =
          fun p => (∑ i, p.1 i * fderiv ℝ (w i ∘ π₀) (Quotient.out p.2) 1)^2 +
            (∑ i, p.1 i * fderiv ℝ (w i ∘ π₀) (Quotient.out p.2) Complex.I)^2 -
            costaCompactifiedPotential p.2 * (∑ i, p.1 i * w i p.2)^2 := by
        funext p
        simp only [Function.uncurry, costaCompactDensity, hdf, sum_apply,
          smul_apply, smul_eq_mul, f]
      rw [e]
      have c0 (i : Fin n) : Continuous fun p : (Fin n → ℝ) × T => p.1 i :=
        (continuous_apply i).comp continuous_fst
      have c1 (v : ℂ) : Continuous fun p : (Fin n → ℝ) × T =>
          ∑ i, p.1 i * fderiv ℝ (w i ∘ π₀) (Quotient.out p.2) v :=
        continuous_finsetSum _ fun i _ => (c0 i).mul
          (((hwd i).comp continuous_snd).clm_apply continuous_const)
      have c2 : Continuous fun p : (Fin n → ℝ) × T => ∑ i, p.1 i * w i p.2 :=
        continuous_finsetSum _ fun i _ => (c0 i).mul ((hwc i).comp continuous_snd)
      exact (((c1 1).pow 2).add ((c1 Complex.I).pow 2)).sub
        ((continuous_costaCompactifiedPotential.comp continuous_snd).mul (c2.pow 2))
    refine (continuous_parametric_integral_of_continuous (μ := ν) h isCompact_univ).congr fun b => ?_
    rw [Measure.restrict_univ]; rfl
  -- the gap on the unit sphere
  obtain ⟨γ, hγ, hgap⟩ : ∃ γ > 0, ∀ b ∈ sphere (0 : Fin n → ℝ) 1, costaCompactForm (f b) ≤ -γ := by
    rcases (sphere (0 : Fin n → ℝ) 1).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨b, hb, hmax⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMaxOn hne
        hcont.continuousOn
      have hb0 : b ≠ 0 := by rintro rfl; simp at hb
      exact ⟨-costaCompactForm (f b), neg_pos.mpr (hneg b hb0), fun c hc => by
        rw [neg_neg]; exact hmax hc⟩
  -- uniform bounds
  have hb1 (i) : ∃ C, ∀ q, |w i q| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_univ (X := T)).exists_bound_of_continuousOn (hwc i).continuousOn
    exact ⟨C, fun q => hC q (mem_univ q)⟩
  have hb2 (i) : ∃ C, ∀ q : T, ‖fderiv ℝ (w i ∘ π₀) (Quotient.out q)‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_univ (X := T)).exists_bound_of_continuousOn (hwd i).continuousOn
    exact ⟨C, fun q => hC q (mem_univ q)⟩
  choose C₁ hC₁ using hb1
  choose C₂ hC₂ using hb2
  let B := ∑ i, (C₁ i + C₂ i)
  have p1 (i) : 0 ≤ C₁ i := (abs_nonneg _).trans (hC₁ i 0)
  have p2 (i) : 0 ≤ C₂ i := (norm_nonneg _).trans (hC₂ i 0)
  obtain ⟨K, hK⟩ := (isCompact_univ (X := T)).exists_bound_of_continuousOn
    continuous_costaCompactifiedPotential.continuousOn
  have hK' (q : T) : |costaCompactifiedPotential q| ≤ K := hK q (mem_univ q)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK' 0)
  let M := 8*B^2 + K*B^2
  have hM : 0 ≤ M := by positivity
  obtain ⟨P, hP, ⟨a⟩⟩ := exists_costaSmallCutoff (show 0 < γ / (2*(M+1)) by positivity)
  refine ⟨a.η, a.smooth, ?_, fun b hb => ?_⟩
  · intro q hq
    by_contra hn
    exact (notMem_tsupport_iff_eventuallyEq.mpr (a.zero q (hP hn))) hq
  · have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb
    let c := ‖b‖⁻¹ • b
    have hc : c ∈ sphere (0 : Fin n → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnb.ne']
    have hci (i) : |c i| ≤ 1 := by
      have := norm_le_pi_norm c i
      rwa [mem_sphere_zero_iff_norm.mp hc, Real.norm_eq_abs] at this
    have h1 := costaCompactForm_cutoff hK' a (hf c) (B := B) (fun q => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      nlinarith [hC₁ i q, hci i, abs_nonneg (w i q), abs_nonneg (c i), p2 i]) (fun q => by
      rw [hdf]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [hC₂ i q, hci i, norm_nonneg (fderiv ℝ (w i ∘ π₀) (Quotient.out q)),
        abs_nonneg (c i), p1 i])
    have h2 := hgap c hc
    have h3 : M * (γ / (2*(M+1))) < γ := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith
    have h4 : costaCompactForm (fun q => a.η q * f c q) < 0 := by
      change _ ≤ _ + M * _ at h1
      linarith
    have h5 : (fun q => a.η q * ∑ i, b i * w i q) = fun q => ‖b‖ * (a.η q * f c q) := by
      funext q
      simp only [f, c, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    have h6 : ContDiff ℝ 1 ((fun q => a.η q * f c q) ∘ π₀) :=
      (a.smooth.of_le (by simp)).mul (hf c)
    rw [h5, costaCompactForm_smul _ h6]
    exact mul_neg_of_pos_of_neg (by positivity) h4


end SteklovLean.Costa
