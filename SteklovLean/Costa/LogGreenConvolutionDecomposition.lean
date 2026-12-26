module

public import SteklovLean.Costa.LogGreenFourierIdentification
public import SteklovLean.Costa.PeriodicLogCorrectionC2
public import SteklovLean.Costa.PoissonGreenConvolution

@[expose] public section

/-! Exact local logarithmic and smooth remainder decomposition of the actual Poisson convolution. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter
open scoped Convolution

lemma costaTorusNormalizedLogGreen_eq_local_add_regular (q : CostaParameterTorus) :
    costaTorusNormalizedLogGreen q = costaTorusLocalLogPotential q + costaLogGreenRegularPart.val q := by
  change costaTorusLocalLogPotential q + costaTorusLogCorrectionContinuous q - _ =
    costaTorusLocalLogPotential q + (costaTorusLogCorrectionContinuous q - _)
  ring


lemma costaRealGreenConvolution_log_integral (f : C(CostaParameterTorus, ℝ)) (q : CostaParameterTorus) :
    costaRealGreenConvolution f q =
      ∫ t, costaTorusNormalizedLogGreen t * f (q-t) ∂costaTorusHaarProbability := by
  change (∫ t, costaComplexPoissonGreenKernel t *
    costaComplexifyContinuous f (q-t) ∂costaTorusHaarProbability).re = _
  have he : (∫ t, costaComplexPoissonGreenKernel t *
      costaComplexifyContinuous f (q-t) ∂costaTorusHaarProbability) =
      ∫ t, ((costaTorusNormalizedLogGreen t * f (q-t) : ℝ) : ℂ) ∂costaTorusHaarProbability := by
    apply integral_congr_ae
    filter_upwards [costaComplexPoissonGreenKernel_log_representative_ae] with t ht
    rw [ht]
    simp [costaComplexifyContinuous]
  rw [he, integral_complex_ofReal]
  rfl

def costaLocalLogConvolution (f : C(CostaParameterTorus, ℝ)) : C(CostaParameterTorus, ℝ) :=
  ⟨costaTorusLocalLogPotential ⋆[ContinuousLinearMap.mul ℝ ℝ, costaTorusHaarProbability] f,
    (HasCompactSupport.of_compactSpace f).continuous_convolution_right
      (ContinuousLinearMap.mul ℝ ℝ) costaTorusLocalLogPotential_integrable.locallyIntegrable f.continuous⟩

def costaRegularLogConvolution (f : C(CostaParameterTorus, ℝ)) : C(CostaParameterTorus, ℝ) :=
  ⟨costaLogGreenRegularPart.val ⋆[ContinuousLinearMap.mul ℝ ℝ, costaTorusHaarProbability] f,
    (HasCompactSupport.of_compactSpace f).continuous_convolution_right
      (ContinuousLinearMap.mul ℝ ℝ)
      (costaLogGreenRegularPart.property.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).locallyIntegrable f.continuous⟩

lemma costaLocalLogConvolution_integrand_integrable (f : C(CostaParameterTorus, ℝ))
    (q : CostaParameterTorus) :
    Integrable (fun t ↦ costaTorusLocalLogPotential t * f (q-t)) costaTorusHaarProbability :=
  costaTorusHaar_integrable_mul_continuous _ costaTorusLocalLogPotential_integrable
    ⟨fun t ↦ f (q-t), f.continuous.comp (continuous_const.sub continuous_id)⟩

lemma costaRegularLogConvolution_integrand_integrable (f : C(CostaParameterTorus, ℝ))
    (q : CostaParameterTorus) :
    Integrable (fun t ↦ costaLogGreenRegularPart.val t * f (q-t)) costaTorusHaarProbability := by
  exact (costaLogGreenRegularPart.property.continuous.mul
    (f.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

lemma costaRealGreenConvolution_local_regular (f : C(CostaParameterTorus, ℝ)) :
    costaRealGreenConvolution f = costaLocalLogConvolution f + costaRegularLogConvolution f := by
  ext q
  rw [costaRealGreenConvolution_log_integral]
  change (∫ t, costaTorusNormalizedLogGreen t * f (q-t) ∂costaTorusHaarProbability) =
    (∫ t, costaTorusLocalLogPotential t * f (q-t) ∂costaTorusHaarProbability) +
      ∫ t, costaLogGreenRegularPart.val t * f (q-t) ∂costaTorusHaarProbability
  rw [← integral_add (costaLocalLogConvolution_integrand_integrable f q)
    (costaRegularLogConvolution_integrand_integrable f q)]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [costaTorusNormalizedLogGreen_eq_local_add_regular, add_mul]

lemma costaLocalLogConvolution_plane_integral (f : C(CostaParameterTorus, ℝ)) (q : CostaParameterTorus) :
    costaLocalLogConvolution f q =
      ∫ z : ℂ, costaPlaneLocalizedLogPotential z * f (q-costaTorusProjection z) :=
  costaTorusPeriodization_integral_pair_small_support costaPlaneLocalizedLogPotential
    (fun z hz ↦ costaPlaneLocalizedLogPotential_zero_outside z hz.le) (fun t ↦ f (q-t))

lemma costaLocalLogConvolution_plane_integrand_integrable
    (f : C(CostaParameterTorus, ℝ)) (q : CostaParameterTorus) :
    Integrable (fun z : ℂ ↦ costaPlaneLocalizedLogPotential z * f (q-costaTorusProjection z)) volume :=
  costaPlaneLocalizedLogPotential_mul_continuous_integrable _
    (f.continuous.comp (continuous_const.sub
      (QuotientAddGroup.continuous_mk : Continuous costaTorusProjection)))


end SteklovLean.Costa
