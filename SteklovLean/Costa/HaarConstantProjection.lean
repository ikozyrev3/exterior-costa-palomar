module

public import SteklovLean.Costa.HolderPoissonFourier

@[expose] public section

/-! The actual constant-mode projection and Haar mean, for the Poisson inverse. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory
open scoped ENNReal RealInnerProductSpace

lemma costaHaarFourierSine_zero : costaHaarFourierSine 0 = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [costaHaarFourierSine_ae 0] with q hq
  change costaHaarFourierSine 0 q = 0
  simpa only [costaComplexFourierCharacter_zero, Complex.one_im] using hq

lemma costaRealHaarFourierCoefficients_zero_im (f : CostaTorusHaarL2) :
    (costaRealHaarFourierCoefficients f 0).im = 0 := by
  rw [costaRealHaarFourierCoefficients_im, costaHaarFourierSine_zero]
  simp

lemma costaHaarL2Complexification_fourierCosine_zero :
    costaHaarL2Complexification (costaHaarFourierCosine 0) = costaHaarComplexFourierBasis 0 := by
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (costaHaarFourierCosine 0),
    costaHaarFourierCosine_ae 0, costaHaarComplexFourierBasis_ae 0] with q hC hR hB
  change costaHaarL2Complexification (costaHaarFourierCosine 0) q =
    ((costaHaarFourierCosine 0) q : ℂ) at hC
  simp only [hC, hR, hB, costaComplexFourierCharacter_zero, Complex.one_re, Complex.ofReal_one]

def costaHaarMean : CostaTorusHaarL2 →L[ℝ] ℝ :=
  Complex.reCLM.comp ((lp.evalCLM ℝ (fun _ : Fin 2 → ℤ ↦ ℂ) 2 0).comp costaRealHaarFourierCoefficients)

lemma costaHaarMean_apply (f : CostaTorusHaarL2) :
    costaHaarMean f = (costaRealHaarFourierCoefficients f 0).re := rfl

def costaHaarConstantProjection : CostaTorusHaarL2 →L[ℝ] CostaTorusHaarL2 :=
  costaHaarMean.smulRight (costaHaarFourierCosine 0)

lemma costaHaarConstantProjection_apply (f : CostaTorusHaarL2) :
    costaHaarConstantProjection f = costaHaarMean f • costaHaarFourierCosine 0 := rfl

lemma costaHaarConstantProjection_complexification (f : CostaTorusHaarL2) :
    costaHaarL2Complexification (costaHaarConstantProjection f) =
      costaRealHaarFourierCoefficients f 0 • costaHaarComplexFourierBasis 0 := by
  rw [costaHaarConstantProjection_apply, map_smul, costaHaarL2Complexification_fourierCosine_zero]
  have hc : ((costaRealHaarFourierCoefficients f 0).re : ℂ) = costaRealHaarFourierCoefficients f 0 := by
    apply Complex.ext
    · rfl
    · simp only [Complex.ofReal_im, costaRealHaarFourierCoefficients_zero_im]
  change (costaHaarMean f : ℂ) • costaHaarComplexFourierBasis 0 = _
  rw [costaHaarMean_apply, hc]

lemma costaHaarConstantProjection_fourier (f : CostaTorusHaarL2) (n : Fin 2 → ℤ) :
    costaRealHaarFourierCoefficients (costaHaarConstantProjection f) n =
      if n = 0 then costaRealHaarFourierCoefficients f 0 else 0 := by
  classical
  change costaHaarComplexFourierBasis.repr (costaHaarL2Complexification (costaHaarConstantProjection f)) n = _
  rw [costaHaarConstantProjection_complexification, map_smul, HilbertBasis.repr_self]
  simp [lp.single_apply, Pi.single_apply]

lemma costaHaarConstantProjection_idempotent (f : CostaTorusHaarL2) :
    costaHaarConstantProjection (costaHaarConstantProjection f) = costaHaarConstantProjection f := by
  rw [costaHaarConstantProjection_apply, costaHaarConstantProjection_apply f]
  congr 1
  change (costaRealHaarFourierCoefficients (costaHaarConstantProjection f) 0).re = _
  rw [costaHaarConstantProjection_fourier, if_pos rfl]
  rfl

lemma costaHaarMean_continuous_integral (f : C(CostaParameterTorus, ℝ)) :
    costaHaarMean (costaContinuousToHaarL2 f) = ∫ q, f q ∂costaTorusHaarProbability := by
  have he := (costaContinuousFourierIntegral_actual 0 f).symm.trans
    (costaContinuousFourierIntegral_zero f)
  have hint : Integrable (fun q ↦ (f q : ℂ)) costaTorusHaarProbability := by
    simpa only [costaComplexFourierCharacter_zero, map_one, one_mul, zero_add] using
      costaFourierShiftIntegrand_integrable 0 f 0
  have hr := congrArg Complex.re he
  have ht : (∫ q, (f q : ℂ) ∂costaTorusHaarProbability).re =
      ∫ q, f q ∂costaTorusHaarProbability := by
    change Complex.reCLM (∫ q, (f q : ℂ) ∂costaTorusHaarProbability) = _
    rw [← Complex.reCLM.integral_comp_comm hint]
    rfl
  exact hr.trans ht


lemma costaClosedLaplacian_kernel_iff_constant_projection (u : CostaTorusHaarL2) :
    (u, 0) ∈ costaHaarLaplacianClosedRealization.graph ↔ u = costaHaarConstantProjection u := by
  constructor
  · intro h
    apply costaRealHaarFourierCoefficients_injective
    apply lp.ext
    funext n
    rw [costaHaarConstantProjection_fourier]
    split_ifs with hn
    · subst n
      rfl
    · have hp := costaFourierLaplacianEigenvalue_pos n hn
      have he := costaClosedPoisson_fourier_norm h n
      have hz : ‖costaRealHaarFourierCoefficients u n‖ = 0 := by
        have he0 : ‖costaRealHaarFourierCoefficients (0 : CostaTorusHaarL2) n‖ = 0 := by simp
        rw [he0] at he
        nlinarith [norm_nonneg (costaRealHaarFourierCoefficients u n)]
      exact norm_eq_zero.mp hz
  · intro h
    apply (costaHaarLaplacianClosed_mem_graph_iff_fourier u 0).mpr
    intro n
    have hc := congrArg (fun f ↦ costaRealHaarFourierCoefficients f n) h
    rw [costaHaarConstantProjection_fourier] at hc
    have hz : costaRealHaarFourierCoefficients (0 : CostaTorusHaarL2) n = 0 := by simp
    rw [hz, hc]
    split_ifs with hn
    · subst n
      simp [costaFourierLaplacianEigenvalue]
    · simp

lemma costaClosedLaplacian_zero_mean_kernel_zero (u : CostaTorusHaarL2)
    (h : (u, 0) ∈ costaHaarLaplacianClosedRealization.graph) (hu : costaHaarMean u = 0) : u = 0 := by
  rw [(costaClosedLaplacian_kernel_iff_constant_projection u).mp h,
    costaHaarConstantProjection_apply, hu, zero_smul]

lemma costaClosedLaplacian_zero_mean_solution_unique {u v f : CostaTorusHaarL2}
    (hu : (u, f) ∈ costaHaarLaplacianClosedRealization.graph)
    (hv : (v, f) ∈ costaHaarLaplacianClosedRealization.graph)
    (hmu : costaHaarMean u = 0) (hmv : costaHaarMean v = 0) : u = v := by
  have h := costaHaarLaplacianClosedRealization.graph.sub_mem hu hv
  change (u - v, f - f) ∈ costaHaarLaplacianClosedRealization.graph at h
  rw [sub_self] at h
  apply sub_eq_zero.mp
  apply costaClosedLaplacian_zero_mean_kernel_zero _ h
  rw [map_sub, hmu, hmv, sub_self]


def costaHaarMeanZeroProjection : CostaTorusHaarL2 →L[ℝ] CostaTorusHaarL2 :=
  ContinuousLinearMap.id ℝ _ - costaHaarConstantProjection

lemma costaHaarMeanZeroProjection_fourier (f : CostaTorusHaarL2) (n : Fin 2 → ℤ) :
    costaRealHaarFourierCoefficients (costaHaarMeanZeroProjection f) n =
      if n = 0 then 0 else costaRealHaarFourierCoefficients f n := by
  change costaRealHaarFourierCoefficients (f - costaHaarConstantProjection f) n = _
  rw [map_sub]
  change costaRealHaarFourierCoefficients f n -
    costaRealHaarFourierCoefficients (costaHaarConstantProjection f) n = _
  rw [costaHaarConstantProjection_fourier]
  split_ifs with hn
  · subst n; simp
  · simp


end SteklovLean.Costa
