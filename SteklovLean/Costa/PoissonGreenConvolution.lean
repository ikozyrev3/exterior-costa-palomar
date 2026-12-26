module

public import SteklovLean.Costa.PoissonGreenKernel

@[expose] public section

/-! Physical convolution with the actual complex Haar Green kernel. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory
open scoped Convolution ComplexConjugate

def costaComplexContinuousFourierIntegral (n : Fin 2 → ℤ)
    (f : C(CostaParameterTorus, ℂ)) : ℂ :=
  ∫ q, conj (costaComplexFourierCharacter n q) * f q ∂costaTorusHaarProbability

lemma costaComplexContinuous_integrable (f : C(CostaParameterTorus, ℂ)) :
    Integrable f costaTorusHaarProbability :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def costaComplexGreenConvolution (f : C(CostaParameterTorus, ℂ)) : C(CostaParameterTorus, ℂ) :=
  ⟨costaComplexPoissonGreenKernel ⋆[ContinuousLinearMap.mul ℝ ℂ, costaTorusHaarProbability] f,
    (HasCompactSupport.of_compactSpace f).continuous_convolution_right
      (ContinuousLinearMap.mul ℝ ℂ) costaComplexPoissonGreenKernel_integrable.locallyIntegrable f.continuous⟩


lemma costaComplexContinuousFourierIntegral_sub_shift (n : Fin 2 → ℤ)
    (f : C(CostaParameterTorus, ℂ)) (t : CostaParameterTorus) :
    (∫ q, conj (costaComplexFourierCharacter n q) * f (q - t) ∂costaTorusHaarProbability) =
      conj (costaComplexFourierCharacter n t) * costaComplexContinuousFourierIntegral n f := by
  rw [costaComplexContinuousFourierIntegral, ← integral_const_mul,
    ← integral_add_left_eq_self
      (fun q ↦ conj (costaComplexFourierCharacter n q) * f (q - t)) t]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun q ↦ by
    dsimp only
    rw [show t + q - t = q by abel, costaComplexFourierCharacter_add, map_mul, mul_assoc])

lemma costaComplexGreenConvolution_weighted_integrable (n : Fin 2 → ℤ)
    (f : C(CostaParameterTorus, ℂ)) :
    Integrable (fun p : CostaParameterTorus × CostaParameterTorus ↦
      conj (costaComplexFourierCharacter n p.1) * (costaComplexPoissonGreenKernel p.2 * f (p.1 - p.2)))
        (costaTorusHaarProbability.prod costaTorusHaarProbability) := by
  have hi := costaComplexPoissonGreenKernel_integrable.convolution_integrand
    (ContinuousLinearMap.mul ℝ ℂ) (costaComplexContinuous_integrable f)
  apply hi.bdd_mul
  · exact ((costaComplexFourierCharacter n).continuous.comp continuous_fst).star.aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun p ↦ by
      rw [Complex.norm_conj, costaComplexFourierCharacter_norm])

lemma costaComplexGreenConvolution_fourier (n : Fin 2 → ℤ) (f : C(CostaParameterTorus, ℂ)) :
    costaComplexContinuousFourierIntegral n (costaComplexGreenConvolution f) =
      costaHaarComplexFourierBasis.repr costaComplexPoissonGreenKernel n *
        costaComplexContinuousFourierIntegral n f := by
  change (∫ q, conj (costaComplexFourierCharacter n q) *
    (∫ t, costaComplexPoissonGreenKernel t * f (q - t) ∂costaTorusHaarProbability)
      ∂costaTorusHaarProbability) = _
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (costaComplexGreenConvolution_weighted_integrable n f)]
  calc
    _ = ∫ t, costaComplexPoissonGreenKernel t *
        (∫ q, conj (costaComplexFourierCharacter n q) * f (q - t) ∂costaTorusHaarProbability)
          ∂costaTorusHaarProbability := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun t ↦ by
        dsimp only
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun q ↦ by ring))
    _ = (∫ t, conj (costaComplexFourierCharacter n t) * costaComplexPoissonGreenKernel t
        ∂costaTorusHaarProbability) * costaComplexContinuousFourierIntegral n f := by
      simp_rw [costaComplexContinuousFourierIntegral_sub_shift]
      rw [← integral_mul_const]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun t ↦ by ring)
    _ = _ := by rw [← costaHaarComplexFourierBasis_repr_integral]


lemma costaComplexContinuousFourierIntegral_actual (n : Fin 2 → ℤ)
    (f : C(CostaParameterTorus, ℂ)) :
    costaComplexContinuousFourierIntegral n f =
      costaHaarComplexFourierBasis.repr (ContinuousMap.toLp 2 costaTorusHaarProbability ℂ f) n := by
  rw [costaHaarComplexFourierBasis_repr_integral]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) costaTorusHaarProbability f] with q hq
  rw [hq]

def costaComplexifyContinuous (f : C(CostaParameterTorus, ℝ)) : C(CostaParameterTorus, ℂ) :=
  ⟨fun q ↦ (f q : ℂ), Complex.continuous_ofReal.comp f.continuous⟩

lemma costaComplexGreenConvolution_toHaarL2 (f : C(CostaParameterTorus, ℝ)) :
    ContinuousMap.toLp 2 costaTorusHaarProbability ℂ
      (costaComplexGreenConvolution (costaComplexifyContinuous f)) =
        costaHaarL2Complexification (costaMeanZeroPoissonInverse (costaContinuousToHaarL2 f)) := by
  apply costaHaarComplexFourierBasis.repr.injective
  apply lp.ext
  funext n
  change costaHaarComplexFourierBasis.repr
    (ContinuousMap.toLp 2 costaTorusHaarProbability ℂ
      (costaComplexGreenConvolution (costaComplexifyContinuous f))) n =
        costaRealHaarFourierCoefficients (costaMeanZeroPoissonInverse (costaContinuousToHaarL2 f)) n
  calc
    _ = costaComplexContinuousFourierIntegral n (costaComplexGreenConvolution (costaComplexifyContinuous f)) :=
      (costaComplexContinuousFourierIntegral_actual _ _).symm
    _ = costaHaarComplexFourierBasis.repr costaComplexPoissonGreenKernel n *
        costaComplexContinuousFourierIntegral n (costaComplexifyContinuous f) :=
      costaComplexGreenConvolution_fourier _ _
    _ = costaHaarComplexFourierBasis.repr costaComplexPoissonGreenKernel n *
        costaRealHaarFourierCoefficients (costaContinuousToHaarL2 f) n :=
      congrArg (fun z ↦ costaHaarComplexFourierBasis.repr costaComplexPoissonGreenKernel n * z)
        (costaContinuousFourierIntegral_actual n f)
    _ = _ := (costaMeanZeroPoissonInverse_green_kernel_reading _ n).symm

def costaRealGreenConvolution (f : C(CostaParameterTorus, ℝ)) : C(CostaParameterTorus, ℝ) :=
  ⟨fun q ↦ (costaComplexGreenConvolution (costaComplexifyContinuous f) q).re,
    Complex.continuous_re.comp (costaComplexGreenConvolution (costaComplexifyContinuous f)).continuous⟩

lemma costaRealGreenConvolution_toHaarL2 (f : C(CostaParameterTorus, ℝ)) :
    costaContinuousToHaarL2 (costaRealGreenConvolution f) =
      costaMeanZeroPoissonInverse (costaContinuousToHaarL2 f) := by
  have he : costaContinuousToHaarL2 (costaRealGreenConvolution f) =
      costaComplexHaarL2RealPart (ContinuousMap.toLp 2 costaTorusHaarProbability ℂ
        (costaComplexGreenConvolution (costaComplexifyContinuous f))) := by
    apply Lp.ext
    filter_upwards [costaContinuousToHaarL2_coeFn (costaRealGreenConvolution f),
      Complex.reCLM.coeFn_compLpL (ContinuousMap.toLp 2 costaTorusHaarProbability ℂ
        (costaComplexGreenConvolution (costaComplexifyContinuous f))),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) costaTorusHaarProbability
        (costaComplexGreenConvolution (costaComplexifyContinuous f))] with q hR hC hF
    change costaComplexHaarL2RealPart (ContinuousMap.toLp 2 costaTorusHaarProbability ℂ
      (costaComplexGreenConvolution (costaComplexifyContinuous f))) q =
        ((ContinuousMap.toLp 2 costaTorusHaarProbability ℂ
          (costaComplexGreenConvolution (costaComplexifyContinuous f))) q).re at hC
    rw [hR, hC, hF]
    rfl
  exact he.trans ((congrArg costaComplexHaarL2RealPart (costaComplexGreenConvolution_toHaarL2 f)).trans
    (costaComplexHaarL2RealPart_complexification _))

lemma costaRealGreenConvolution_mean_zero (f : C(CostaParameterTorus, ℝ)) :
    ∫ q, costaRealGreenConvolution f q ∂costaTorusHaarProbability = 0 := by
  rw [← costaHaarMean_continuous_integral, costaRealGreenConvolution_toHaarL2]
  exact costaMeanZeroPoissonInverse_mean _


end SteklovLean.Costa
